/-
  LeanMultisig.Program.Accounts
  Zero-copy `AccountView` layouts & Borsh offsets matching `Squads-Protocol/v4`:
  - `Multisig`
  - `Proposal`
  - `ConfigTransaction`
  - `VaultTransaction`
-/
import LeanSVM
import Geppetto
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh

namespace LeanMultisig.Geppetto.Accounts

open LeanSVM
open LeanMultisig.Wire

/-! ### 1. `Multisig` Account Layout
  Borsh layout:
    [0..8]   discriminator (`accMultisig`)
    [8..40]  create_key: Pubkey
    [40..72] config_authority: Pubkey
    [72..74] threshold: u16
    [74..78] time_lock: u32
    [78..86] transaction_index: u64
    [86..94] stale_transaction_index: u64
    [94]     rent_collector tag: u8 (0 = None, 1 = Some)
    if tag == 0:
      [95]     bump: u8
      [96..100] members.len: u32
      [100..]  members: [Member; len]  (each Member = 32B key + 1B mask = 33B)
    if tag == 1:
      [95..127] rent_collector: Pubkey
      [127]     bump: u8
      [128..132] members.len: u32
      [132..]   members: [Member; len]
-/
namespace MultisigAcc

account_struct MultisigHeader (@disc Discriminators.accMultisig) where
  create_key              : pubkey
  config_authority        : pubkey
  threshold               : u16
  time_lock               : u32
  transaction_index       : u64
  stale_transaction_index : u64
  rent_collector_tag      : u8

abbrev offDisc             : UInt64 := MultisigHeader.off_disc
abbrev offCreateKey        : UInt64 := MultisigHeader.off_create_key
abbrev offConfigAuthority  : UInt64 := MultisigHeader.off_config_authority
abbrev offThreshold        : UInt64 := MultisigHeader.off_threshold
abbrev offTimeLock         : UInt64 := MultisigHeader.off_time_lock
abbrev offTxIndex          : UInt64 := MultisigHeader.off_transaction_index
abbrev offStaleTxIndex     : UInt64 := MultisigHeader.off_stale_transaction_index
abbrev offRentCollectorTag : UInt64 := MultisigHeader.off_rent_collector_tag
abbrev memberSize          : UInt64 := 33

/-- Validate owner, discriminator, and minimum size of a `Multisig` account, returning the offset of `bump`. -/
@[noinline] def validateAndBumpOff (acc : AccountView) (progId : Ptr) : SolanaM UInt64 := do
  Geppetto.AccountView.requireOwner acc progId Errors.illegalAccountOwner
  let dlen ← AccountView.dataLen acc
  SolanaM.require (dlen ≥ 100) Err.invalidAccountData
  let disc ← AccountView.readDataU64 acc offDisc
  SolanaM.require (disc == Discriminators.accMultisig) Err.invalidAccountData
  let tag ← AccountView.readDataU8 acc offRentCollectorTag
  let bumpOff : UInt64 ←
    if tag == 0 then
      pure 95
    else
      SolanaM.require (tag == 1 && dlen ≥ 132) Err.invalidAccountData
      pure 127
  let dPtr := AccountView.dataPtr acc
  let memCount ← rawLoadU32 (dPtr + bumpOff + 1)
  let memOff := bumpOff + 5
  SolanaM.require (memCount.toUInt64 ≤ (dlen - memOff) / memberSize) Err.invalidAccountData
  let bump ← rawLoadU8 (dPtr + bumpOff)
  Seeds.verifyMultisigPda (AccountView.keyPtr acc) (dPtr + offCreateKey) progId bump
  return bumpOff

/-- Offset of `members.len` (`u32`) given `bumpOff`. -/
@[inline] def membersLenOff (bumpOff : UInt64) : UInt64 := bumpOff + 1

/-- Offset of `members[0]` given `bumpOff`. -/
@[inline] def membersDataOff (bumpOff : UInt64) : UInt64 := bumpOff + 5

private def findMemberLoop
    (base memberKeyPtr : Ptr) (lo hi : UInt32) (fuel : UInt32) : SolanaM (Bool × UInt32 × UInt8) := do
  if h : fuel == 0 || lo ≥ hi then return (false, lo, 0)
  else
    let mid := lo + ((hi - lo) >>> 1)
    let mPtr := base + mid.toUInt64 * memberSize
    let cmp ← Borsh.pubkeyCmp mPtr memberKeyPtr
    if cmp == 0 then
      let mask ← rawLoadU8 (mPtr + 32)
      return (true, mid, mask)
    else if cmp == 1 then
      findMemberLoop base memberKeyPtr (mid + 1) hi (fuel - 1)
    else
      findMemberLoop base memberKeyPtr lo mid (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    have hne : fuel ≠ 0 := by intro h0; simp [h0] at h
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hpos : 0 < fuel.toNat := by
      have hnz : fuel.toNat ≠ 0 := fun hz => hne (UInt32.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (fuel - 1).toNat < fuel.toNat
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
    omega

/-- Binary-search `members` for `memberKeyPtr` in-place. Returns `(found, idx, mask)`. -/
@[noinline] def findMember
    (acc : AccountView) (bumpOff : UInt64) (memberKeyPtr : Ptr) : SolanaM (Bool × UInt32 × UInt8) := do
  let dPtr := AccountView.dataPtr acc
  let count ← rawLoadU32 (dPtr + membersLenOff bumpOff)
  let base := dPtr + membersDataOff bumpOff
  findMemberLoop base memberKeyPtr 0 count 32

private def countWithPermLoop
    (base : Ptr) (permBit : UInt8) (i count n : UInt32) : SolanaM UInt32 := do
  if h : i < count then
    let mask ← rawLoadU8 (base + i.toUInt64 * memberSize + 32)
    let n' := if (mask &&& permBit) != 0 then n + 1 else n
    countWithPermLoop base permBit (i + 1) count n'
  else
    return n
termination_by count.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < count.toNat := UInt32.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hsz : count.toNat < UInt32.size := count.toBitVec.isLt
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by change i.toNat + 1 < UInt32.size; omega)]
  omega

/-- Count members with `permBit` (`1 = Initiate`, `2 = Vote`, `4 = Execute`). -/
@[noinline] def countWithPermission
    (acc : AccountView) (bumpOff : UInt64) (permBit : UInt8) : SolanaM UInt32 := do
  let dPtr := AccountView.dataPtr acc
  let count ← rawLoadU32 (dPtr + membersLenOff bumpOff)
  let base := dPtr + membersDataOff bumpOff
  countWithPermLoop base permBit 0 count 0

end MultisigAcc

/-! ### 2. `Proposal` Account Layout
  Borsh layout:
    [0..8]   discriminator (`accProposal`)
    [8..40]  multisig: Pubkey
    [40..48] transaction_index: u64
    [48]     status tag: u8 (0=Draft, 1=Active, 2=Rejected, 3=Approved, 4=Executing, 5=Executed, 6=Cancelled)
    if tag == 4 (Executing): no timestamp (0 bytes)
    else: [49..57] timestamp: i64 (8 bytes)
    followed by:
      bump: u8
      approved: Vec<Pubkey> (4B len + 32B * len)
      rejected: Vec<Pubkey> (4B len + 32B * len)
      cancelled: Vec<Pubkey> (4B len + 32B * len)
-/
namespace ProposalAcc

abbrev offDisc     : UInt64 := 0
abbrev offMultisig : UInt64 := 8
abbrev offTxIndex  : UInt64 := 40
abbrev offStatus   : UInt64 := 48
abbrev offTs       : UInt64 := 49

abbrev statusDraft     : UInt8 := 0
abbrev statusActive    : UInt8 := 1
abbrev statusRejected  : UInt8 := 2
abbrev statusApproved  : UInt8 := 3
abbrev statusExecuting : UInt8 := 4
abbrev statusExecuted  : UInt8 := 5
abbrev statusCancelled : UInt8 := 6

/-- Validate owner, discriminator, and `multisig` match for a `Proposal` account, returning `bumpOff`. -/
@[noinline] def validateAndBumpOff
    (acc : AccountView) (multisigKeyPtr progId : Ptr) : SolanaM UInt64 := do
  Geppetto.AccountView.requireOwner acc progId Errors.illegalAccountOwner
  let dlen ← AccountView.dataLen acc
  SolanaM.require (dlen ≥ 62) Err.invalidAccountData
  let disc ← AccountView.readDataU64 acc offDisc
  SolanaM.require (disc == Discriminators.accProposal) Err.invalidAccountData
  let dPtr := AccountView.dataPtr acc
  let msEq ← pubkeyEq (dPtr + offMultisig) multisigKeyPtr
  SolanaM.require msEq Errors.proposalForAnotherMultisig
  let st ← rawLoadU8 (dPtr + offStatus)
  SolanaM.require (st ≤ statusCancelled) Err.invalidAccountData
  let bumpOff : UInt64 := if st == statusExecuting then 49 else 57
  let appOff := bumpOff + 1
  SolanaM.require (appOff + 4 ≤ dlen) Err.invalidAccountData
  let lenA ← rawLoadU32 (dPtr + appOff)
  SolanaM.require (lenA.toUInt64 ≤ (dlen - (appOff + 4)) / 32) Err.invalidAccountData
  let rejOff := appOff + 4 + lenA.toUInt64 * 32
  SolanaM.require (rejOff + 4 ≤ dlen) Err.invalidAccountData
  let lenR ← rawLoadU32 (dPtr + rejOff)
  SolanaM.require (lenR.toUInt64 ≤ (dlen - (rejOff + 4)) / 32) Err.invalidAccountData
  let canOff := rejOff + 4 + lenR.toUInt64 * 32
  SolanaM.require (canOff + 4 ≤ dlen) Err.invalidAccountData
  let lenC ← rawLoadU32 (dPtr + canOff)
  SolanaM.require (lenC.toUInt64 ≤ (dlen - (canOff + 4)) / 32) Err.invalidAccountData
  let bump ← rawLoadU8 (dPtr + bumpOff)
  let txIdx ← rawLoadU64 (dPtr + offTxIndex)
  Seeds.verifyProposalPda (AccountView.keyPtr acc) multisigKeyPtr progId txIdx bump
  return bumpOff

@[inline] private def packVecRes (found : Bool) (idx len : UInt32) : UInt64 :=
  let fBit : UInt64 := if found then 0x8000000000000000 else 0
  fBit ||| (idx.toUInt64 <<< 32) ||| len.toUInt64

private def findKeyInVecLoop
    (base keyPtr : Ptr) (lo hi count : UInt32) (fuel : UInt32) : SolanaM UInt64 := do
  if h : fuel == 0 || lo ≥ hi then return packVecRes false lo count
  else
    let mid := lo + ((hi - lo) >>> 1)
    let cmp ← Borsh.pubkeyCmp (base + mid.toUInt64 * 32) keyPtr
    if cmp == 0 then
      return packVecRes true mid count
    else if cmp == 1 then
      findKeyInVecLoop base keyPtr (mid + 1) hi count (fuel - 1)
    else
      findKeyInVecLoop base keyPtr lo mid count (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    have hne : fuel ≠ 0 := by intro h0; simp [h0] at h
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hpos : 0 < fuel.toNat := by
      have hnz : fuel.toNat ≠ 0 := fun hz => hne (UInt32.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (fuel - 1).toNat < fuel.toNat
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
    omega

/-- Binary-search a `Vec<Pubkey>` at `vecOff` inside `dPtr`.
    Returns packed `UInt64`: `(foundBit << 63) | (idx << 32) | vecLen`. -/
@[noinline] def findKeyInVec
    (dPtr vecOff keyPtr : Ptr) : SolanaM UInt64 := do
  let count ← rawLoadU32 (dPtr + vecOff)
  let base := dPtr + vecOff + 4
  findKeyInVecLoop base keyPtr 0 count count 32

@[inline] def vecFound (packed : UInt64) : Bool := (packed >>> 63) != 0
@[inline] def vecIdx   (packed : UInt64) : UInt32 := ((packed >>> 32) &&& 0x7FFFFFFF).toUInt32
@[inline] def vecLen   (packed : UInt64) : UInt32 := (packed &&& 0xFFFFFFFF).toUInt32

end ProposalAcc

/-! ### 3. `ConfigTransaction` Account Layout
  Borsh layout:
    [0..8]   discriminator (`accConfigTransaction`)
    [8..40]  multisig: Pubkey
    [40..72] creator: Pubkey
    [72..80] index: u64
    [80]     bump: u8
    [81..85] actions.len: u32
    [85..]   actions: [ConfigAction; len]
-/
namespace ConfigTxAcc

abbrev offDisc       : UInt64 := 0
abbrev offMultisig   : UInt64 := 8
abbrev offCreator    : UInt64 := 40
abbrev offIndex      : UInt64 := 72
abbrev offBump       : UInt64 := 80
abbrev offActionsLen : UInt64 := 81
abbrev offActions    : UInt64 := 85

end ConfigTxAcc

/-! ### 4. `VaultTransaction` Account Layout
  Borsh layout:
    [0..8]   discriminator (`accVaultTransaction`)
    [8..40]  multisig: Pubkey
    [40..72] creator: Pubkey
    [72..80] index: u64
    [80]     bump: u8
    [81]     vault_index: u8
    [82]     vault_bump: u8
    [83..87] ephemeral_signer_bumps.len: u32
    [87..]   ephemeral_signer_bumps: [u8; len]
             followed by `VaultTransactionMessage`
-/
namespace VaultTxAcc

abbrev offDisc        : UInt64 := 0
abbrev offMultisig    : UInt64 := 8
abbrev offCreator     : UInt64 := 40
abbrev offIndex       : UInt64 := 72
abbrev offBump        : UInt64 := 80
abbrev offVaultIndex  : UInt64 := 81
abbrev offVaultBump   : UInt64 := 82
abbrev offEphemLen    : UInt64 := 83
abbrev offEphemBumps  : UInt64 := 87

end VaultTxAcc

end LeanMultisig.Geppetto.Accounts
