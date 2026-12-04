/-
  LeanMultisig.Program.SpendingLimitIx
  Extension handlers for Squads v4 Spending Limits:
  - `multisig_add_spending_limit`
  - `multisig_remove_spending_limit`
  - `spending_limit_use` (SOL and SPL Token / Token-2022 `TransferChecked`)
-/
import LeanSVM
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.Accounts
import LeanMultisig.Program.Helpers
import LeanMultisig.Effects.Init
import LeanMultisig.Effects.Close
import LeanMultisig.Effects.SpendingLimit

namespace LeanMultisig.Program.SpendingLimitIx

open LeanSVM
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers
open LeanMultisig.Effects.Init
open LeanMultisig.Effects.Close
open LeanMultisig.Effects.SpendingLimit

@[noinline] def initSpendingLimitPda
    (sysProg rentPayer slAcc multisig : AccountView)
    (createKeyPtr progId : Ptr) (space : UInt64) (slBump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 112
  let tagBuf ← stackAlloc 24
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU64 (tagBuf + 8) tagSpendingLimit0
  rawStoreU32 (tagBuf + 16) tagSpendingLimit1
  rawStoreU16 (tagBuf + 20) tagSpendingLimit2
  rawStoreU8  (tagBuf + 22) slBump
  let signersArr ← writePdaSigner5 sbuf tagBuf 8 (AccountView.keyPtr multisig) 32 (tagBuf + 8) 14 createKeyPtr 32 (tagBuf + 22) 1
  allocateAndAssignPda sysProg rentPayer slAcc progId space signersArr

private def insertionSortKeysStep (base : Ptr) (j : UInt64) : SolanaM Unit := do
  if h : j > 0 then
    let cur := base + j * 32
    let prev := base + (j - 1) * 32
    let cmp ← Borsh.pubkeyCmp prev cur
    if cmp == 1 then
      -- swap 32 bytes
      let w0 ← rawLoadU64 prev; let w1 ← rawLoadU64 (prev + 8); let w2 ← rawLoadU64 (prev + 16); let w3 ← rawLoadU64 (prev + 24)
      pubkeyCopy prev cur
      rawStoreU64 cur w0; rawStoreU64 (cur + 8) w1; rawStoreU64 (cur + 16) w2; rawStoreU64 (cur + 24) w3
      insertionSortKeysStep base (j - 1)
    else
      return ()
  else
    return ()
termination_by j.toNat
decreasing_by
  have hpos : 0 < j.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (j - 1).toNat < j.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

def sortKeysLoop (base : Ptr) (i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    insertionSortKeysStep base i
    sortKeysLoop base (i + 1) n
  else
    return ()
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : n.toNat < UInt64.size := n.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

def checkNoDupSortedKeys (base : Ptr) (i limit : UInt64) : SolanaM Unit := do
  if h : i < limit then
    let eq ← pubkeyEq (base + i * 32) (base + (i + 1) * 32)
    SolanaM.require (!eq) Errors.duplicateMember
    checkNoDupSortedKeys base (i + 1) limit
  else
    return ()
termination_by limit.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < limit.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : limit.toNat < UInt64.size := limit.toBitVec.isLt
  have hszVal : UInt64.size = 18446744073709551616 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `multisig_add_spending_limit` (Controlled Multisig)
    Accounts: `multisig`, `config_authority` (signer), `spending_limit` (mut PDA), `rent_payer` (signer, mut), `system_program`
    Args: `create_key: Pubkey`, `vault_index: u8`, `mint: Pubkey`, `amount: u64`, `period: u8`, `members: Vec<Pubkey>`, `destinations: Vec<Pubkey>`, `memo: Option<String>`
-/
@[noinline] def multisigAddSpendingLimit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let multisig := a0
  let configAuth ← AccountView.nextCursor multisig
  let slAcc ← AccountView.nextCursor configAuth
  let rentPayerRaw ← AccountView.nextCursor slAcc
  let sysProg ← AccountView.nextCursor rentPayerRaw
  let rentPayer ← AccountView.resolveDup rentPayerRaw 1 configAuth
  AccountView.requireNonDup multisig
  AccountView.requireSigner configAuth
  AccountView.requireNonDup slAcc
  AccountView.requireWritable slAcc
  AccountView.requireSigner rentPayer
  AccountView.requireWritable rentPayer

  let _msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let authEq ← pubkeyEq (msPtr + MultisigAcc.offConfigAuthority) (AccountView.keyPtr configAuth)
  SolanaM.require authEq Errors.unauthorized

  let (createKeyPtr, off1) ← Borsh.readPubkeyPtr ixPtr ixLen 8
  let (vaultIndex, off2) ← Borsh.readU8 ixPtr ixLen off1
  let (mintPtr, off3) ← Borsh.readPubkeyPtr ixPtr ixLen off2
  let (amount, off4) ← Borsh.readU64 ixPtr ixLen off3
  SolanaM.require (amount > 0) Errors.spendingLimitInvalidAmount
  let (period, off5) ← Borsh.readU8 ixPtr ixLen off4
  SolanaM.require (period ≤ 3) Errors.invalidInstructionArgs

  let (memLenU32, off6) ← Borsh.readU32 ixPtr ixLen off5
  let memLen := memLenU32.toUInt64
  SolanaM.require (memLen > 0) Errors.emptyMembers
  let memBytes := memLen * 32
  SolanaM.require (off6 + memBytes ≤ ixLen) Err.borshIoError
  let (destLenU32, off7) ← Borsh.readU32 ixPtr ixLen (off6 + memBytes)
  let destLen := destLenU32.toUInt64
  let destBytes := destLen * 32
  SolanaM.require (off7 + destBytes ≤ ixLen) Err.borshIoError
  let offEnd ← Borsh.skipOptionString ixPtr ixLen (off7 + destBytes)
  SolanaM.require (offEnd == ixLen) Err.borshIoError

  let space : UInt64 := SpendingAcc.offMembers + memBytes + 4 + destBytes
  let curLen ← AccountView.dataLen slAcc
  let slBump ←
    if curLen == 0 then
      let b ← findSpendingLimitBumpForCreate (AccountView.keyPtr slAcc) (AccountView.keyPtr multisig) createKeyPtr progId
      initSpendingLimitPda sysProg rentPayer slAcc multisig createKeyPtr progId space b
      pure b
    else
      let b ← findSpendingLimitBump (AccountView.keyPtr slAcc) (AccountView.keyPtr multisig) createKeyPtr progId
      SolanaM.require (curLen ≥ space) Err.accountDataTooSmall
      pure b

  let now ← getClockTimestamp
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
  copyFwd (slPtr + SpendingAcc.offMembers) (ixPtr + off6) memBytes 0
  sortKeysLoop (slPtr + SpendingAcc.offMembers) 1 memLen
  checkNoDupSortedKeys (slPtr + SpendingAcc.offMembers) 0 (memLen - 1)
  let destLenOff := SpendingAcc.offMembers + memBytes
  rawStoreU32 (slPtr + destLenOff) destLenU32
  copyFwd (slPtr + destLenOff + 4) (ixPtr + off7) destBytes 0

/-- `multisig_remove_spending_limit` (Controlled Multisig)
    Accounts: `multisig`, `config_authority` (signer), `spending_limit` (mut), `rent_collector` (mut)
-/
@[noinline] def multisigRemoveSpendingLimit (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let multisig := a0
  let configAuth ← AccountView.nextCursor multisig
  let slAcc ← AccountView.nextCursor configAuth
  let rentCollectorRaw ← AccountView.nextCursor slAcc
  let rentCollector ← AccountView.resolveDup rentCollectorRaw 1 configAuth
  AccountView.requireNonDup multisig
  AccountView.requireSigner configAuth
  AccountView.requireNonDup slAcc
  AccountView.requireWritable slAcc
  AccountView.requireWritable rentCollector

  let _msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let msPtr := AccountView.dataPtr multisig
  let authEq ← pubkeyEq (msPtr + MultisigAcc.offConfigAuthority) (AccountView.keyPtr configAuth)
  SolanaM.require authEq Errors.unauthorized

  let sl ← validateSpendingLimitFor slAcc multisig progId
  closeSpendingLimit sl rentCollector

/-- `spending_limit_use`
    Accounts:
      0. `multisig`
      1. `member` (signer)
      2. `spending_limit` (mut)
      3. `vault` (mut)
      4. `destination` (mut)
      5. `system_program` (optional)
      6. `mint` (optional)
      7. `vault_token_account` (optional, mut)
      8. `destination_token_account` (optional, mut)
      9. `token_program` (optional)
    Args: `amount: u64`, `decimals: u8`, `memo: Option<String>`
-/
@[noinline] def spendingLimitUse (input a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let sbuf ← stackAlloc 96
  let tagBuf ← stackAlloc 16
  let cpiBuf ← stackAlloc 384
  let totalAccs ← Input.numAccounts input
  SolanaM.require (totalAccs ≥ 5) Err.notEnoughAccountKeys
  let multisig := a0
  let member ← AccountView.nextCursor multisig
  let slAcc ← AccountView.nextCursor member
  let vault ← AccountView.nextCursor slAcc
  let destination ← AccountView.nextCursor vault
  AccountView.requireNonDup multisig
  AccountView.requireSigner member
  AccountView.requireNonDup slAcc
  AccountView.requireWritable slAcc
  AccountView.requireNonDup vault
  AccountView.requireWritable vault
  AccountView.requireNonDup destination
  AccountView.requireWritable destination

  let _msBumpOff ← MultisigAcc.validateAndBumpOff multisig progId
  let sl ← validateSpendingLimitFor slAcc multisig progId

  let (useAmount, off1) ← Borsh.readU64 ixPtr ixLen 8
  let (decimals, off2) ← Borsh.readU8 ixPtr ixLen off1
  let offEnd ← Borsh.skipOptionString ixPtr ixLen off2
  SolanaM.require (offEnd == ixLen) Err.borshIoError

  executeSpendingLimitUse sl member vault destination totalAccs progId useAmount decimals sbuf tagBuf cpiBuf

end LeanMultisig.Program.SpendingLimitIx
