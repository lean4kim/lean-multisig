/-
  LeanMultisig.Program.ConfigIx
  On-chain sBPF handlers for:
  - `multisig_create_v2`
  - `config_transaction_create`
  - `config_transaction_execute`
-/
import LeanSVM
import Geppetto
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Geppetto.Accounts
import LeanMultisig.Geppetto.Helpers
import LeanMultisig.Program.VaultIx
import LeanMultisig.Program.SpendingLimitIx

namespace LeanMultisig.Geppetto.ConfigIx

open LeanSVM
open LeanMultisig.Wire
open LeanMultisig.Geppetto.Accounts
open LeanMultisig.Geppetto.Helpers
open LeanMultisig.Program.VaultIx
open LeanMultisig.Program.SpendingLimitIx

abbrev MAX_TIME_LOCK_U32 : UInt32 := 3 * 30 * 24 * 60 * 60

@[noinline] private def findMultisigBump (expectedKeyPtr createKeyPtr progIdPtr : Ptr) : SolanaM UInt8 :=
  Seeds.findCanonicalMultisigBump expectedKeyPtr createKeyPtr progIdPtr

/-- Insertion-sort `members` (`33` bytes each) in-place inside `[base .. base + count * 33)`. -/
private def insertMemberInPlace (base tmp : Ptr) (j : UInt32) : SolanaM Unit := do
  if h : j == 0 then return ()
  else
    let cur := base + j.toUInt64 * 33
    let prev := base + (j - 1).toUInt64 * 33
    let cmp ← Borsh.pubkeyCmp cur prev
    if cmp == 1 then
      -- swap 33 bytes using caller-allocated `tmp`
      copyFwd tmp prev 33 0
      copyFwd prev cur 33 0
      copyFwd cur tmp 33 0
      insertMemberInPlace base tmp (j - 1)
termination_by j.toNat
decreasing_by
  have hne : j ≠ 0 := by intro h0; simp [h0] at h
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hpos : 0 < j.toNat := by
    have hnz : j.toNat ≠ 0 := fun hz => hne (UInt32.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (j - 1).toNat < j.toNat
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

private def sortMembersInPlaceLoop (base tmp : Ptr) (i count : UInt32) : SolanaM Unit := do
  if h : i < count then
    insertMemberInPlace base tmp i
    sortMembersInPlaceLoop base tmp (i + 1) count
  else
    return ()
termination_by count.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < count.toNat := UInt32.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hsz : count.toNat < UInt32.size := count.toBitVec.isLt
  have hszVal : UInt32.size = 4294967296 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private def sortMembersInPlace (base tmp : Ptr) (count : UInt32) : SolanaM Unit :=
  sortMembersInPlaceLoop base tmp 1 count

private def checkNoDuplicateMembers (base : Ptr) (i rem : UInt32) : SolanaM Unit := do
  if h : rem == 0 then return ()
  else
    let a := base + i.toUInt64 * 33
    let b := base + (i + 1).toUInt64 * 33
    let eq ← pubkeyEq a b
    SolanaM.require (!eq) Errors.duplicateMember
    checkNoDuplicateMembers base (i + 1) (rem - 1)
termination_by rem.toNat
decreasing_by
  have hne : rem ≠ 0 := by intro h0; simp [h0] at h
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hpos : 0 < rem.toNat := by
    have hnz : rem.toNat ≠ 0 := fun hz => hne (UInt32.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (rem - 1).toNat < rem.toNat
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

private def validateMembersAndThreshold
    (acc : AccountView) (bumpOff : UInt64) (threshold : UInt16) (timeLock : UInt32) (tmp : Ptr) : SolanaM Unit := do
  let dPtr := AccountView.dataPtr acc
  let count ← rawLoadU32 (dPtr + MultisigAcc.membersLenOff bumpOff)
  SolanaM.require (count > 0) Errors.emptyMembers
  SolanaM.require (count ≤ 65535) Errors.tooManyMembers
  let base := dPtr + MultisigAcc.membersDataOff bumpOff
  sortMembersInPlace base tmp count
  checkNoDuplicateMembers base 0 (count - 1)
  -- Check permissions < 8
  let mutValid ← checkPermsLoop base 0 count
  SolanaM.require mutValid Errors.unknownPermission
  let nProp ← MultisigAcc.countWithPermission acc bumpOff 1
  SolanaM.require (nProp > 0) Errors.noProposers
  let nExec ← MultisigAcc.countWithPermission acc bumpOff 4
  SolanaM.require (nExec > 0) Errors.noExecutors
  let nVote ← MultisigAcc.countWithPermission acc bumpOff 2
  SolanaM.require (nVote > 0) Errors.noVoters
  SolanaM.require (threshold > 0 && threshold.toUInt32 ≤ nVote) Errors.invalidThreshold
  SolanaM.require (timeLock ≤ MAX_TIME_LOCK_U32) Errors.timeLockExceedsMaxAllowed
where
  checkPermsLoop (base : Ptr) (i count : UInt32) : SolanaM Bool := do
    if h : i < count then
      let mask ← rawLoadU8 (base + i.toUInt64 * 33 + 32)
      if mask ≥ 8 then return false
      checkPermsLoop base (i + 1) count
    else
      return true
  termination_by count.toNat - i.toNat
  decreasing_by
    have hlt : i.toNat < count.toNat := UInt32.lt_iff_toNat_lt.mp h
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hsz : count.toNat < UInt32.size := count.toBitVec.isLt
    have hszVal : UInt32.size = 4294967296 := rfl
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    omega

private def copyMembersLoop (dst src : Ptr) (i count : UInt32) : SolanaM Unit := do
  if h : i < count then
    let sOff := src + i.toUInt64 * 33
    let dOff := dst + i.toUInt64 * 33
    pubkeyCopy dOff sOff
    let mask ← rawLoadU8 (sOff + 32)
    rawStoreU8 (dOff + 32) mask
    copyMembersLoop dst src (i + 1) count
  else
    return ()
termination_by count.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < count.toNat := UInt32.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hsz : count.toNat < UInt32.size := count.toBitVec.isLt
  have hszVal : UInt32.size = 4294967296 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

@[noinline] private def initMultisigPda
    (sysProg creator multisig createKey : AccountView)
    (progId : Ptr) (space : UInt64) (bump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 96
  let tagBuf ← stackAlloc 16
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU8 (tagBuf + 8) bump
  let signersArr ← writePdaSigner4 sbuf tagBuf 8 tagBuf 8 (AccountView.keyPtr createKey) 32 (tagBuf + 8) 1
  allocateAndAssignPda sysProg creator multisig progId space signersArr

@[noinline] private def initTxPda
    (sysProg rentPayer txAcc multisig : AccountView)
    (progId : Ptr) (newTxIdx space : UInt64) (txBump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 96
  let tagBuf ← stackAlloc 32
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU64 (tagBuf + 8) Seeds.tagTx0
  rawStoreU16 (tagBuf + 16) Seeds.tagTx1
  rawStoreU8  (tagBuf + 18) Seeds.tagTx2
  rawStoreU64 (tagBuf + 19) newTxIdx
  rawStoreU8  (tagBuf + 27) txBump
  let signersArr ← writePdaSigner5 sbuf tagBuf 8 (AccountView.keyPtr multisig) 32 (tagBuf + 8) 11 (tagBuf + 19) 8 (tagBuf + 27) 1
  allocateAndAssignPda sysProg rentPayer txAcc progId space signersArr

/-- `multisig_create_v2`
    Accounts:
      0. `program_config`
      1. `treasury` (writable)
      2. `multisig` (writable PDA)
      3. `create_key` (signer)
      4. `creator` (signer, writable)
      5. `system_program`
    Args (after 8B disc):
      `config_authority: Option<Pubkey>`, `threshold: u16`, `members: Vec<Member>`,
      `time_lock: u32`, `rent_collector: Option<Pubkey>`, `memo: Option<String>`
-/
@[noinline] def multisigCreateV2 (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  -- Fee-free core interface: `ProgramConfig` / `treasury` are not enforced in `Geppetto.CoreEntrypoint`.
  let _programConfig := a0
  let treasury ← AccountView.nextCursor a0
  let multisig ← AccountView.nextCursor treasury
  let createKey ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor createKey
  let sysProg ← AccountView.nextCursor creator
  AccountView.requireNonDup multisig
  AccountView.requireWritable multisig
  AccountView.requireSigner createKey
  AccountView.requireSigner creator
  AccountView.requireWritable creator

  -- Parse args starting at offset 8
  let (hasAuth, authPtr, off1) ← Borsh.readOptionPubkey ixPtr ixLen 8
  let (threshold, off2) ← Borsh.readU16 ixPtr ixLen off1
  let (membersLen, off3) ← Borsh.readU32 ixPtr ixLen off2
  SolanaM.require (membersLen > 0) Errors.emptyMembers
  SolanaM.require (membersLen ≤ 65535) Errors.tooManyMembers
  let membersBytes := membersLen.toUInt64 * 33
  SolanaM.require (off3 + membersBytes ≤ ixLen) Err.borshIoError
  let membersSrcPtr := ixPtr + off3
  let off4 := off3 + membersBytes
  let (timeLock, off5) ← Borsh.readU32 ixPtr ixLen off4
  let (hasRc, rcPtr, off6) ← Borsh.readOptionPubkey ixPtr ixLen off5
  let offEnd ← Borsh.skipOptionString ixPtr ixLen off6
  SolanaM.require (offEnd == ixLen) Err.borshIoError

  let tmp ← stackAlloc 33
  -- Derive canonical bump for `multisig` PDA
  let bump ← findMultisigBump (AccountView.keyPtr multisig) (AccountView.keyPtr createKey) progId
  let space : UInt64 := 8 + 32 + 32 + 2 + 4 + 8 + 8 + 1 + 32 + 1 + 4 + membersBytes

  -- Allocate & assign only if uninitialized (C3: no reinitialization of live multisig)
  let curLen ← AccountView.dataLen multisig
  SolanaM.require (curLen == 0) Err.accountAlreadyInitialized
  let sysOwned ← isZero32 (AccountView.ownerPtr multisig)
  SolanaM.require sysOwned Errors.illegalAccountOwner
  initMultisigPda sysProg creator multisig createKey progId space bump

  -- Write Multisig Borsh state
  let dPtr := AccountView.dataPtr multisig
  rawStoreU64 (dPtr + MultisigAcc.offDisc) Discriminators.accMultisig
  pubkeyCopy (dPtr + MultisigAcc.offCreateKey) (AccountView.keyPtr createKey)
  if hasAuth then
    pubkeyCopy (dPtr + MultisigAcc.offConfigAuthority) authPtr
  else
    zeroBytes (dPtr + MultisigAcc.offConfigAuthority) 32 0
  rawStoreU16 (dPtr + MultisigAcc.offThreshold) threshold
  rawStoreU32 (dPtr + MultisigAcc.offTimeLock) timeLock
  rawStoreU64 (dPtr + MultisigAcc.offTxIndex) 0
  rawStoreU64 (dPtr + MultisigAcc.offStaleTxIndex) 0
  let bumpOff : UInt64 ←
    if hasRc then
      rawStoreU8 (dPtr + MultisigAcc.offRentCollectorTag) 1
      pubkeyCopy (dPtr + 95) rcPtr
      pure 127
    else
      rawStoreU8 (dPtr + MultisigAcc.offRentCollectorTag) 0
      pure 95
  rawStoreU8 (dPtr + bumpOff) bump
  rawStoreU32 (dPtr + MultisigAcc.membersLenOff bumpOff) membersLen
  copyMembersLoop (dPtr + MultisigAcc.membersDataOff bumpOff) membersSrcPtr 0 membersLen

  validateMembersAndThreshold multisig bumpOff threshold timeLock tmp

private def isZero32 (p : Ptr) : SolanaM Bool := do
  let w0 ← rawLoadU64 p
  let w1 ← rawLoadU64 (p + 8)
  let w2 ← rawLoadU64 (p + 16)
  let w3 ← rawLoadU64 (p + 24)
  return w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0

@[noinline] private def scanActionsEnd (base len off rem : UInt64) : SolanaM UInt64 := do
  if h : rem == 0 then return off
  else
    let (tag, off1) ← Borsh.readU8 base len off
    if tag == 0 then -- AddMember (33B)
      SolanaM.require (off1 + 33 ≤ len) Err.borshIoError
      scanActionsEnd base len (off1 + 33) (rem - 1)
    else if tag == 1 then -- RemoveMember (32B)
      SolanaM.require (off1 + 32 ≤ len) Err.borshIoError
      scanActionsEnd base len (off1 + 32) (rem - 1)
    else if tag == 2 then -- ChangeThreshold (2B)
      SolanaM.require (off1 + 2 ≤ len) Err.borshIoError
      scanActionsEnd base len (off1 + 2) (rem - 1)
    else if tag == 3 then -- SetTimeLock (4B)
      let (tl, off2) ← Borsh.readU32 base len off1
      SolanaM.require (tl ≤ MAX_TIME_LOCK_U32) Errors.timeLockExceedsMaxAllowed
      scanActionsEnd base len off2 (rem - 1)
    else if tag == 4 then -- AddSpendingLimit
      SolanaM.require (off1 + 74 ≤ len) Err.borshIoError
      let (memLenU32, off2) ← Borsh.readU32 base len (off1 + 74)
      let memEnd := off2 + memLenU32.toUInt64 * 32
      SolanaM.require (memEnd ≤ len) Err.borshIoError
      let (destLenU32, off3) ← Borsh.readU32 base len memEnd
      let destEnd := off3 + destLenU32.toUInt64 * 32
      SolanaM.require (destEnd ≤ len) Err.borshIoError
      scanActionsEnd base len destEnd (rem - 1)
    else if tag == 5 then -- RemoveSpendingLimit (32B)
      SolanaM.require (off1 + 32 ≤ len) Err.borshIoError
      scanActionsEnd base len (off1 + 32) (rem - 1)
    else if tag == 6 then -- SetRentCollector (Option<Pubkey>)
      let (_, _, off2) ← Borsh.readOptionPubkey base len off1
      scanActionsEnd base len off2 (rem - 1)
    else
      SolanaM.fail Errors.invalidInstructionArgs
termination_by rem.toNat
decreasing_by
  all_goals
    have hne : rem ≠ 0 := by intro h0; simp [h0] at h
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < rem.toNat := by
      have hnz : rem.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (rem - 1).toNat < rem.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
    omega

@[noinline] private def findTxBump (expectedKeyPtr multisigKeyPtr : Ptr) (txIdx : UInt64) (progIdPtr : Ptr) : SolanaM UInt8 :=
  Seeds.findCanonicalTransactionBump expectedKeyPtr multisigKeyPtr progIdPtr txIdx

/-- `config_transaction_create`
    Accounts:
      0. `multisig` (writable)
      1. `transaction` (writable PDA)
      2. `creator` (signer)
      3. `rent_payer` (signer, writable)
      4. `system_program`
-/
@[noinline] def configTransactionCreate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let multisig := a0
  let txAcc ← AccountView.nextCursor multisig
  let creator ← AccountView.nextCursor txAcc
  let rentPayerRaw ← AccountView.nextCursor creator
  let sysProg ← AccountView.nextCursor rentPayerRaw
  let rentPayer ← AccountView.resolveDup rentPayerRaw 2 creator
  AccountView.requireNonDup multisig
  AccountView.requireWritable multisig
  AccountView.requireNonDup txAcc
  AccountView.requireWritable txAcc
  AccountView.requireSigner creator
  AccountView.requireSigner rentPayer
  AccountView.requireWritable rentPayer

  let bumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  -- Must be autonomous (`config_authority == Pubkey::default()`)
  let authZero ← isZero32 (msPtr + MultisigAcc.offConfigAuthority)
  SolanaM.require authZero Errors.notSupportedForControlled

  -- Creator must be a member with Initiate permission
  let (isMem, _, mask) ← MultisigAcc.findMember multisig bumpOff (AccountView.keyPtr creator)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 1) != 0) Errors.unauthorized

  -- Parse `actions: Vec<ConfigAction>` length
  let (actionsLen, _) ← Borsh.readU32 ixPtr ixLen 8
  SolanaM.require (actionsLen > 0) Errors.noActions
  -- Note: `memo` follows `actions` in ix data; we store raw `actions` bytes `[8 .. actionsEnd]`.
  -- For Phase 3 Core, compute `actionsEnd` by scanning actions (or if no memo, `ixLen`).
  let actionsEnd ← scanActionsEnd ixPtr ixLen 12 actionsLen.toUInt64
  let offEnd ← Borsh.skipOptionString ixPtr ixLen actionsEnd
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  let actionsByteLen := actionsEnd - 8 -- includes 4B len + action payloads

  let curTxIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  let newTxIdx := curTxIdx + 1
  rawStoreU64 (msPtr + MultisigAcc.offTxIndex) newTxIdx

  let txBump ← findTxBump (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) newTxIdx progId
  let space : UInt64 := 8 + 32 + 32 + 8 + 1 + actionsByteLen

  let curLen ← AccountView.dataLen txAcc
  SolanaM.require (curLen == 0) Err.accountAlreadyInitialized
  let sysOwned ← isZero32 (AccountView.ownerPtr txAcc)
  SolanaM.require sysOwned Errors.illegalAccountOwner
  initTxPda sysProg rentPayer txAcc multisig progId newTxIdx space txBump

  let txPtr := AccountView.dataPtr txAcc
  rawStoreU64 (txPtr + ConfigTxAcc.offDisc) Discriminators.accConfigTransaction
  pubkeyCopy (txPtr + ConfigTxAcc.offMultisig) (AccountView.keyPtr multisig)
  pubkeyCopy (txPtr + ConfigTxAcc.offCreator) (AccountView.keyPtr creator)
  rawStoreU64 (txPtr + ConfigTxAcc.offIndex) newTxIdx
  rawStoreU8  (txPtr + ConfigTxAcc.offBump) txBump
  copyFwd (txPtr + ConfigTxAcc.offActionsLen) (ixPtr + 8) actionsByteLen 0

@[noinline] private def setRentCollectorInPlace
    (multisig : AccountView) (hasNew : Bool) (newRcPtr : Ptr) : SolanaM Unit := do
  let msPtr := AccountView.dataPtr multisig
  let oldTag ← rawLoadU8 (msPtr + MultisigAcc.offRentCollectorTag)
  let oldBumpOff : UInt64 := if oldTag == 0 then 95 else 127
  let memCount ← rawLoadU32 (msPtr + MultisigAcc.membersLenOff oldBumpOff)
  let tailBytes : UInt64 := 1 + 4 + memCount.toUInt64 * 33
  if oldTag == 0 && hasNew then
    let msDataLen ← AccountView.dataLen multisig
    SolanaM.require (127 + tailBytes ≤ msDataLen) Err.accountDataTooSmall
    copyBwd (msPtr + 127) (msPtr + 95) tailBytes
    rawStoreU8 (msPtr + MultisigAcc.offRentCollectorTag) 1
    pubkeyCopy (msPtr + 95) newRcPtr
  else if oldTag == 1 && !hasNew then
    copyFwd (msPtr + 95) (msPtr + 127) tailBytes 0
    rawStoreU8 (msPtr + MultisigAcc.offRentCollectorTag) 0
  else if oldTag == 1 && hasNew then
    pubkeyCopy (msPtr + 95) newRcPtr

@[noinline] private def findSlAccByCreateKeyLoop
    (remAccsPtr numRem multisigKeyPtr createKeyPtr progIdPtr buf : Ptr) (b : UInt8) : SolanaM (AccountView × UInt8) := do
  rawStoreU8 (buf + 22) b
  let outPtr := buf + 48
  let slices := buf + 80
  let rc ← sha256 slices 7 outPtr
  if rc == 0 then
    let rec scan (i : UInt64) : SolanaM (Option AccountView) := do
      if h : i < numRem then
        let acc ← rawLoadU64 (remAccsPtr + i * 8)
        let eq ← pubkeyEq (AccountView.keyPtr acc) outPtr
        if eq then return some acc
        scan (i + 1)
      else
        return none
    termination_by numRem.toNat - i.toNat
    decreasing_by
      have hlt : i.toNat < numRem.toNat := UInt64.lt_iff_toNat_lt.mp h
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hsz : numRem.toNat < UInt64.size := numRem.toBitVec.isLt
      have hszVal : UInt64.size = 18446744073709551616 := rfl
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      omega
    match ← scan 0 with
    | some acc => return (acc, b)
    | none => pure ()
  if h : b == 0 then SolanaM.fail Errors.missingAccount
  else findSlAccByCreateKeyLoop remAccsPtr numRem multisigKeyPtr createKeyPtr progIdPtr buf (b - 1)
termination_by b.toNat
decreasing_by
  have hne : b ≠ 0 := by intro h0; simp [h0] at h
  have h1 : (1 : UInt8).toNat = 1 := rfl
  have hpos : 0 < b.toNat := by
    have hnz : b.toNat ≠ 0 := fun hz => hne (UInt8.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (b - 1).toNat < b.toNat
  rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

@[noinline] private def findSlAccByCreateKey
    (remAccsPtr numRem multisigKeyPtr createKeyPtr progIdPtr : Ptr) : SolanaM (AccountView × UInt8) := do
  let buf ← stackAlloc 192
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) tagSpendingLimit0
  rawStoreU32 (buf + 16) tagSpendingLimit1
  rawStoreU16 (buf + 20) tagSpendingLimit2
  Geppetto.Pda.writePdaMarker (buf + 23)
  let slices := buf + 80
  Geppetto.Pda.writeShaSlice slices 0 buf 8
  Geppetto.Pda.writeShaSlice slices 1 multisigKeyPtr 32
  Geppetto.Pda.writeShaSlice slices 2 (buf + 8) 14
  Geppetto.Pda.writeShaSlice slices 3 createKeyPtr 32
  Geppetto.Pda.writeShaSlice slices 4 (buf + 22) 1
  Geppetto.Pda.writeShaSlice slices 5 progIdPtr 32
  Geppetto.Pda.writeShaSlice slices 6 (buf + 23) 21
  findSlAccByCreateKeyLoop remAccsPtr numRem multisigKeyPtr createKeyPtr progIdPtr buf 255

private def findAccByKey (remAccsPtr keyPtr : Ptr) (i n : UInt64) : SolanaM AccountView := do
  if h : i < n then
    let acc ← rawLoadU64 (remAccsPtr + i * 8)
    let eq ← pubkeyEq (AccountView.keyPtr acc) keyPtr
    if eq then return acc
    findAccByKey remAccsPtr keyPtr (i + 1) n
  else
    SolanaM.fail Errors.missingAccount
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : n.toNat < UInt64.size := n.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

@[noinline] private def applyAddSpendingLimit
    (multisig : AccountView) (txPtr txLen off1 : Ptr) (totalAccs : UInt64) (allAccsPtr progId : Ptr) (now : UInt64) : SolanaM UInt64 := do
  SolanaM.require (totalAccs ≥ 6) Errors.missingAccount
  let rentPayer ← rawLoadU64 (allAccsPtr + 32)
  let sysProg ← rawLoadU64 (allAccsPtr + 40)
  AccountView.requireSigner rentPayer
  AccountView.requireWritable rentPayer
  let remAccsPtr := allAccsPtr + 48
  let numRem := totalAccs - 6
  let createKeyPtr := txPtr + off1
  let vaultIndex ← rawLoadU8 (txPtr + off1 + 32)
  let mintPtr := txPtr + off1 + 33
  let amount ← rawLoadU64 (txPtr + off1 + 65)
  SolanaM.require (amount > 0) Errors.spendingLimitInvalidAmount
  let period ← rawLoadU8 (txPtr + off1 + 73)
  SolanaM.require (period ≤ 3) Errors.invalidInstructionArgs
  let (memLenU32, off2) ← Borsh.readU32 txPtr txLen (off1 + 74)
  let memLen := memLenU32.toUInt64
  SolanaM.require (memLen > 0) Errors.emptyMembers
  let memBytes := memLen * 32
  let (destLenU32, off3) ← Borsh.readU32 txPtr txLen (off2 + memBytes)
  let destLen := destLenU32.toUInt64
  let destBytes := destLen * 32
  let (slAcc, slBump) ← findSlAccByCreateKey remAccsPtr numRem (AccountView.keyPtr multisig) createKeyPtr progId
  AccountView.requireWritable slAcc
  let space : UInt64 := SpendingAcc.offMembers + memBytes + 4 + destBytes
  let curLen ← AccountView.dataLen slAcc
  if curLen == 0 then
    initSpendingLimitPda sysProg rentPayer slAcc multisig createKeyPtr progId space slBump
  else
    SolanaM.require (curLen ≥ space) Err.accountDataTooSmall
  let slPtr := AccountView.dataPtr slAcc
  rawStoreU64 (slPtr + SpendingAcc.offDisc) Discriminators.accSpendingLimit
  pubkeyCopy (slPtr + SpendingAcc.offMultisig) (AccountView.keyPtr multisig)
  pubkeyCopy (slPtr + SpendingAcc.offCreateKey) createKeyPtr
  rawStoreU8  (slPtr + SpendingAcc.offVaultIdx) vaultIndex
  pubkeyCopy (slPtr + SpendingAcc.offMint) mintPtr
  rawStoreU64 (slPtr + SpendingAcc.offAmount) amount
  rawStoreU8  (slPtr + SpendingAcc.offPeriod) period
  rawStoreU64 (slPtr + SpendingAcc.offRemaining) amount
  rawStoreU64 (slPtr + SpendingAcc.offLastReset) now
  rawStoreU8  (slPtr + SpendingAcc.offBump) slBump
  rawStoreU32 (slPtr + SpendingAcc.offMembersLen) memLenU32
  copyFwd (slPtr + SpendingAcc.offMembers) (txPtr + off2) memBytes 0
  sortKeysLoop (slPtr + SpendingAcc.offMembers) 1 memLen
  checkNoDupSortedKeys (slPtr + SpendingAcc.offMembers) 0 (memLen - 1)
  let destLenOff := SpendingAcc.offMembers + memBytes
  rawStoreU32 (slPtr + destLenOff) destLenU32
  copyFwd (slPtr + destLenOff + 4) (txPtr + off3) destBytes 0
  return off3 + destBytes

/-- Grow `multisig` account data length to `neededLen` if needed, funded by `rentPayer` via `sysProg`. -/
@[noinline] private def ensureMultisigCapacity
    (multisig rentPayer sysProg : AccountView) (neededLen : UInt64) : SolanaM Unit := do
  let curLen ← AccountView.dataLen multisig
  if neededLen > curLen then
    SolanaM.require (neededLen - curLen ≤ 10240) Err.accountDataTooSmall
    AccountView.requireSigner rentPayer
    AccountView.requireWritable rentPayer
    requireSystemProgram sysProg
    let curLamports ← AccountView.lamports multisig
    let minRent := rentExemptMinimum neededLen
    if curLamports < minRent then
      LeanSVM.CPI.systemTransfer sysProg rentPayer multisig (minRent - curLamports)
    rawStoreU64 (multisig + ABI.accDataLenOffset) neededLen

@[noinline] private def applyActionsLoop
    (multisig : AccountView) (txPtr txLen off : Ptr) (rem : UInt32) (tmp : Ptr)
    (totalAccs : UInt64) (allAccsPtr : Ptr) (progId : Ptr) (now : UInt64) : SolanaM Unit := do
  if h : rem == 0 then return ()
  else
    let msPtr := AccountView.dataPtr multisig
    let rcTag ← rawLoadU8 (msPtr + MultisigAcc.offRentCollectorTag)
    let msBumpOff : UInt64 := if rcTag == 0 then 95 else 127
    let (tag, off1) ← Borsh.readU8 txPtr txLen off
    if tag == 0 then -- AddMember
      SolanaM.require (off1 + 33 ≤ txLen) Err.borshIoError
      let memCount ← rawLoadU32 (msPtr + MultisigAcc.membersLenOff msBumpOff)
      let membersBase := msPtr + MultisigAcc.membersDataOff msBumpOff
      let newSlot := membersBase + memCount.toUInt64 * 33
      let msDataLen ← AccountView.dataLen multisig
      let neededLen := MultisigAcc.membersDataOff msBumpOff + (memCount.toUInt64 + 1) * 33
      if neededLen > msDataLen then
        SolanaM.require (totalAccs ≥ 6) Errors.missingAccount
        let rentPayer ← rawLoadU64 (allAccsPtr + 32)
        let sysProg ← rawLoadU64 (allAccsPtr + 40)
        ensureMultisigCapacity multisig rentPayer sysProg neededLen
      pubkeyCopy newSlot (txPtr + off1)
      let newMask ← rawLoadU8 (txPtr + off1 + 32)
      rawStoreU8 (newSlot + 32) newMask
      rawStoreU32 (msPtr + MultisigAcc.membersLenOff msBumpOff) (memCount + 1)
      sortMembersInPlace membersBase tmp (memCount + 1)
      let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
      rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx
      applyActionsLoop multisig txPtr txLen (off1 + 33) (rem - 1) tmp totalAccs allAccsPtr progId now
    else if tag == 1 then -- RemoveMember
      SolanaM.require (off1 + 32 ≤ txLen) Err.borshIoError
      let (found, idx, _) ← MultisigAcc.findMember multisig msBumpOff (txPtr + off1)
      SolanaM.require found Errors.notAMember
      let memCount ← rawLoadU32 (msPtr + MultisigAcc.membersLenOff msBumpOff)
      let membersBase := msPtr + MultisigAcc.membersDataOff msBumpOff
      let tailCount := memCount - 1 - idx
      if tailCount > 0 then
        copyFwd (membersBase + idx.toUInt64 * 33) (membersBase + (idx + 1).toUInt64 * 33) (tailCount.toUInt64 * 33) 0
      rawStoreU32 (msPtr + MultisigAcc.membersLenOff msBumpOff) (memCount - 1)
      let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
      rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx
      applyActionsLoop multisig txPtr txLen (off1 + 32) (rem - 1) tmp totalAccs allAccsPtr progId now
    else if tag == 2 then -- ChangeThreshold
      let (newTh, off2) ← Borsh.readU16 txPtr txLen off1
      rawStoreU16 (msPtr + MultisigAcc.offThreshold) newTh
      let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
      rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx
      applyActionsLoop multisig txPtr txLen off2 (rem - 1) tmp totalAccs allAccsPtr progId now
    else if tag == 3 then -- SetTimeLock
      let (newTl, off2) ← Borsh.readU32 txPtr txLen off1
      rawStoreU32 (msPtr + MultisigAcc.offTimeLock) newTl
      let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
      rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx
      applyActionsLoop multisig txPtr txLen off2 (rem - 1) tmp totalAccs allAccsPtr progId now
    else if tag == 4 then -- AddSpendingLimit
      let nextOff ← applyAddSpendingLimit multisig txPtr txLen off1 totalAccs allAccsPtr progId now
      applyActionsLoop multisig txPtr txLen nextOff (rem - 1) tmp totalAccs allAccsPtr progId now
    else if tag == 5 then -- RemoveSpendingLimit
      SolanaM.require (totalAccs ≥ 5) Errors.missingAccount
      let rentPayer ← rawLoadU64 (allAccsPtr + 32)
      AccountView.requireWritable rentPayer
      let remAccsPtr := if totalAccs ≥ 6 then allAccsPtr + 48 else allAccsPtr + 40
      let numRem := if totalAccs ≥ 6 then totalAccs - 6 else totalAccs - 5
      SolanaM.require (off1 + 32 ≤ txLen) Err.borshIoError
      let slAcc ← findAccByKey remAccsPtr (txPtr + off1) 0 numRem
      AccountView.requireWritable slAcc
      closeAccount slAcc rentPayer
      applyActionsLoop multisig txPtr txLen (off1 + 32) (rem - 1) tmp totalAccs allAccsPtr progId now
    else if tag == 6 then -- SetRentCollector
      let (hasRc, rcPtr, off2) ← Borsh.readOptionPubkey txPtr txLen off1
      setRentCollectorInPlace multisig hasRc rcPtr
      applyActionsLoop multisig txPtr txLen off2 (rem - 1) tmp totalAccs allAccsPtr progId now
    else
      SolanaM.fail Errors.invalidInstructionArgs
termination_by rem.toNat
decreasing_by
  all_goals
    have hne : rem ≠ 0 := by intro h0; simp [h0] at h
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hpos : 0 < rem.toNat := by
      have hnz : rem.toNat ≠ 0 := fun hz => hne (UInt32.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (rem - 1).toNat < rem.toNat
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
    omega

/-- `config_transaction_execute`
    Accounts:
      0. `multisig` (writable)
      1. `member` (signer)
      2. `proposal` (writable)
      3. `transaction` (ConfigTransaction)
-/
@[noinline] def configTransactionExecute (input a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let tmp ← stackAlloc 33
  let allAccsPtr ← stackAlloc 288
  let totalAccs ← Input.numAccounts input
  SolanaM.require (totalAccs ≤ 36) Errors.invalidNumberOfAccounts
  collectAllAccs a0 0 totalAccs allAccsPtr
  let multisig := a0
  let member ← AccountView.nextCursor multisig
  let proposal ← AccountView.nextCursor member
  let txAcc ← AccountView.nextCursor proposal
  AccountView.requireNonDup multisig
  AccountView.requireWritable multisig
  AccountView.requireSigner member
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal
  AccountView.requireNonDup txAcc

  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let propBumpOff ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
  let propPtr := AccountView.dataPtr proposal

  -- Validate ConfigTransaction owner, disc, multisig, and index match
  let txOwned ← pubkeyEq (AccountView.ownerPtr txAcc) progId
  SolanaM.require txOwned Errors.illegalAccountOwner
  let txLen ← AccountView.dataLen txAcc
  SolanaM.require (txLen ≥ ConfigTxAcc.offActions) Err.invalidAccountData
  let txDisc ← AccountView.readDataU64 txAcc ConfigTxAcc.offDisc
  SolanaM.require (txDisc == Discriminators.accConfigTransaction) Err.invalidAccountData
  let txPtr := AccountView.dataPtr txAcc
  let txMsEq ← pubkeyEq (txPtr + ConfigTxAcc.offMultisig) (AccountView.keyPtr multisig)
  SolanaM.require txMsEq Errors.transactionForAnotherMultisig
  let txIdx ← rawLoadU64 (txPtr + ConfigTxAcc.offIndex)
  let txBump ← rawLoadU8 (txPtr + ConfigTxAcc.offBump)
  Seeds.verifyTransactionPda (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) progId txIdx txBump
  let propTxIdx ← rawLoadU64 (propPtr + ProposalAcc.offTxIndex)
  SolanaM.require (txIdx == propTxIdx) Errors.transactionNotMatchingProposal

  -- Member must have Execute permission
  let (isMem, _, mask) ← MultisigAcc.findMember multisig msBumpOff (AccountView.keyPtr member)
  SolanaM.require isMem Errors.notAMember
  SolanaM.require ((mask &&& 4) != 0) Errors.unauthorized

  -- Proposal must be Approved and time_lock released
  let st ← rawLoadU8 (propPtr + ProposalAcc.offStatus)
  SolanaM.require (st == ProposalAcc.statusApproved) Errors.invalidProposalStatus
  let approvedTs ← rawLoadU64 (propPtr + ProposalAcc.offTs)
  let timeLock ← rawLoadU32 (msPtr + MultisigAcc.offTimeLock)
  let now ← getClockTimestamp
  SolanaM.require (i64Ge now approvedTs && now - approvedTs ≥ timeLock.toUInt64) Errors.timeLockNotReleased

  -- Stale config transactions CANNOT be executed
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  SolanaM.require (propTxIdx > staleIdx) Errors.staleProposal

  -- Execute actions
  let actionsLen ← rawLoadU32 (txPtr + ConfigTxAcc.offActionsLen)
  applyActionsLoop multisig txPtr txLen ConfigTxAcc.offActions actionsLen tmp totalAccs allAccsPtr progId now

  -- Re-check Multisig invariant (re-compute bumpOff in case SetRentCollector shifted it)
  let msBumpOff' ← MultisigAcc.validateAndBumpOff multisig progId
  let newThreshold ← rawLoadU16 (msPtr + MultisigAcc.offThreshold)
  let newTimeLock ← rawLoadU32 (msPtr + MultisigAcc.offTimeLock)
  validateMembersAndThreshold multisig msBumpOff' newThreshold newTimeLock tmp

  -- Mark proposal Executed
  rawStoreU8 (propPtr + ProposalAcc.offStatus) ProposalAcc.statusExecuted
  rawStoreU64 (propPtr + ProposalAcc.offTs) now

/-- `config_transaction_accounts_close`
    Accounts:
      0. `multisig`
      1. `proposal` (writable)
      2. `transaction` (writable `ConfigTransaction`)
      3. `rent_collector` (writable)
      4. `system_program`
-/
@[noinline] def configTransactionAccountsClose (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let proposal ← AccountView.nextCursor multisig
  let txAcc ← AccountView.nextCursor proposal
  let rentCollector ← AccountView.nextCursor txAcc
  AccountView.requireNonDup multisig
  AccountView.requireNonDup proposal
  AccountView.requireWritable proposal
  AccountView.requireNonDup txAcc
  AccountView.requireWritable txAcc
  AccountView.requireNonDup rentCollector
  AccountView.requireWritable rentCollector

  let _ ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let rcTag ← rawLoadU8 (msPtr + MultisigAcc.offRentCollectorTag)
  SolanaM.require (rcTag == 1) Errors.rentReclamationDisabled
  let rcEq ← pubkeyEq (AccountView.keyPtr rentCollector) (msPtr + 95)
  SolanaM.require rcEq Errors.invalidRentCollector

  let txOwned ← pubkeyEq (AccountView.ownerPtr txAcc) progId
  SolanaM.require txOwned Errors.illegalAccountOwner
  let txLen ← AccountView.dataLen txAcc
  SolanaM.require (txLen ≥ ConfigTxAcc.offActions) Err.invalidAccountData
  let txDisc ← AccountView.readDataU64 txAcc ConfigTxAcc.offDisc
  SolanaM.require (txDisc == Discriminators.accConfigTransaction) Err.invalidAccountData
  let txPtr := AccountView.dataPtr txAcc
  let txMsEq ← pubkeyEq (txPtr + ConfigTxAcc.offMultisig) (AccountView.keyPtr multisig)
  SolanaM.require txMsEq Errors.transactionForAnotherMultisig
  let txIdx ← rawLoadU64 (txPtr + ConfigTxAcc.offIndex)
  let txBump ← rawLoadU8 (txPtr + ConfigTxAcc.offBump)
  Seeds.verifyTransactionPda (AccountView.keyPtr txAcc) (AccountView.keyPtr multisig) progId txIdx txBump
  let staleIdx ← rawLoadU64 (msPtr + MultisigAcc.offStaleTxIndex)
  let isStale := txIdx ≤ staleIdx

  let _ ← Seeds.findCanonicalProposalBump (AccountView.keyPtr proposal) (AccountView.keyPtr multisig) progId txIdx
  let propLen ← AccountView.dataLen proposal
  if propLen == 0 then
    SolanaM.require isStale Errors.invalidProposalStatus
  else
    let _ ← ProposalAcc.validateAndBumpOff proposal (AccountView.keyPtr multisig) progId
    let propPtr := AccountView.dataPtr proposal
    let propIdx ← rawLoadU64 (propPtr + ProposalAcc.offTxIndex)
    SolanaM.require (propIdx == txIdx) Errors.transactionNotMatchingProposal
    let st ← rawLoadU8 (propPtr + ProposalAcc.offStatus)
    let canClose :=
      if st == ProposalAcc.statusRejected || st == ProposalAcc.statusExecuted || st == ProposalAcc.statusCancelled then
        true
      else if st == ProposalAcc.statusDraft || st == ProposalAcc.statusActive || st == ProposalAcc.statusApproved then
        isStale
      else
        false
    SolanaM.require canClose Errors.invalidProposalStatus
    closeAccount proposal rentCollector

  closeAccount txAcc rentCollector

/-- Shared validation for controlled multisig instructions (`multisig`, `config_authority`). -/
private def validateControlledAuth (a0 : AccountView) (progId : Ptr) : SolanaM (AccountView × UInt64) := do
  let multisig := a0
  let configAuth ← AccountView.nextCursor multisig
  AccountView.requireNonDup multisig
  AccountView.requireWritable multisig
  AccountView.requireSigner configAuth
  let msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let authNonZero ← isZero32 (msPtr + MultisigAcc.offConfigAuthority)
  SolanaM.require (!authNonZero) Errors.unauthorized
  let authEq ← pubkeyEq (AccountView.keyPtr configAuth) (msPtr + MultisigAcc.offConfigAuthority)
  SolanaM.require authEq Errors.unauthorized
  return (multisig, msBumpOff)

@[noinline] def multisigAddMember (input a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let tmp ← stackAlloc 33
  let (multisig, msBumpOff) ← validateControlledAuth a0 progId
  SolanaM.require (8 + 33 ≤ ixLen) Err.borshIoError
  let offEnd ← Borsh.skipOptionString ixPtr ixLen (8 + 33)
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  let msPtr := AccountView.dataPtr multisig
  let memCount ← rawLoadU32 (msPtr + MultisigAcc.membersLenOff msBumpOff)
  let membersBase := msPtr + MultisigAcc.membersDataOff msBumpOff
  let newSlot := membersBase + memCount.toUInt64 * 33
  let msDataLen ← AccountView.dataLen multisig
  let neededLen := MultisigAcc.membersDataOff msBumpOff + (memCount.toUInt64 + 1) * 33
  if neededLen > msDataLen then
    let totalAccs ← Input.numAccounts input
    SolanaM.require (totalAccs ≥ 4) Errors.missingAccount
    let configAuth ← AccountView.nextCursor multisig
    let rentPayer ← AccountView.nextCursor configAuth
    let sysProg ← AccountView.nextCursor rentPayer
    ensureMultisigCapacity multisig rentPayer sysProg neededLen
  pubkeyCopy newSlot (ixPtr + 8)
  let newMask ← rawLoadU8 (ixPtr + 8 + 32)
  rawStoreU8 (newSlot + 32) newMask
  rawStoreU32 (msPtr + MultisigAcc.membersLenOff msBumpOff) (memCount + 1)
  let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx
  let th ← rawLoadU16 (msPtr + MultisigAcc.offThreshold)
  let tl ← rawLoadU32 (msPtr + MultisigAcc.offTimeLock)
  validateMembersAndThreshold multisig msBumpOff th tl tmp

@[noinline] def multisigRemoveMember (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let tmp ← stackAlloc 33
  let (multisig, msBumpOff) ← validateControlledAuth a0 progId
  SolanaM.require (8 + 32 ≤ ixLen) Err.borshIoError
  let offEnd ← Borsh.skipOptionString ixPtr ixLen (8 + 32)
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  let msPtr := AccountView.dataPtr multisig
  let (found, idx, _) ← MultisigAcc.findMember multisig msBumpOff (ixPtr + 8)
  SolanaM.require found Errors.notAMember
  let memCount ← rawLoadU32 (msPtr + MultisigAcc.membersLenOff msBumpOff)
  let membersBase := msPtr + MultisigAcc.membersDataOff msBumpOff
  let tailCount := memCount - 1 - idx
  if tailCount > 0 then
    copyFwd (membersBase + idx.toUInt64 * 33) (membersBase + (idx + 1).toUInt64 * 33) (tailCount.toUInt64 * 33) 0
  rawStoreU32 (msPtr + MultisigAcc.membersLenOff msBumpOff) (memCount - 1)
  let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx
  let th ← rawLoadU16 (msPtr + MultisigAcc.offThreshold)
  let tl ← rawLoadU32 (msPtr + MultisigAcc.offTimeLock)
  validateMembersAndThreshold multisig msBumpOff th tl tmp

@[noinline] def multisigChangeThreshold (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let tmp ← stackAlloc 33
  let (multisig, msBumpOff) ← validateControlledAuth a0 progId
  let (newTh, off1) ← Borsh.readU16 ixPtr ixLen 8
  let offEnd ← Borsh.skipOptionString ixPtr ixLen off1
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  let msPtr := AccountView.dataPtr multisig
  rawStoreU16 (msPtr + MultisigAcc.offThreshold) newTh
  let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx
  let tl ← rawLoadU32 (msPtr + MultisigAcc.offTimeLock)
  validateMembersAndThreshold multisig msBumpOff newTh tl tmp

@[noinline] def multisigSetTimeLock (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let tmp ← stackAlloc 33
  let (multisig, msBumpOff) ← validateControlledAuth a0 progId
  let (newTl, off1) ← Borsh.readU32 ixPtr ixLen 8
  let offEnd ← Borsh.skipOptionString ixPtr ixLen off1
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  let msPtr := AccountView.dataPtr multisig
  rawStoreU32 (msPtr + MultisigAcc.offTimeLock) newTl
  let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx
  let th ← rawLoadU16 (msPtr + MultisigAcc.offThreshold)
  validateMembersAndThreshold multisig msBumpOff th newTl tmp

@[noinline] def multisigSetConfigAuthority (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let (multisig, _) ← validateControlledAuth a0 progId
  SolanaM.require (8 + 32 ≤ ixLen) Err.borshIoError
  let offEnd ← Borsh.skipOptionString ixPtr ixLen (8 + 32)
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  let msPtr := AccountView.dataPtr multisig
  pubkeyCopy (msPtr + MultisigAcc.offConfigAuthority) (ixPtr + 8)
  let curIdx ← rawLoadU64 (msPtr + MultisigAcc.offTxIndex)
  rawStoreU64 (msPtr + MultisigAcc.offStaleTxIndex) curIdx

@[noinline] def multisigSetRentCollector (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let (multisig, _) ← validateControlledAuth a0 progId
  let (hasRc, rcPtr, off1) ← Borsh.readOptionPubkey ixPtr ixLen 8
  let offEnd ← Borsh.skipOptionString ixPtr ixLen off1
  SolanaM.require (offEnd == ixLen) Err.borshIoError
  setRentCollectorInPlace multisig hasRc rcPtr

end LeanMultisig.Geppetto.ConfigIx
