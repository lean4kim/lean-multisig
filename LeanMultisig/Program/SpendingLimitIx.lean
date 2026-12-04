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
import LeanMultisig.Program.VaultIx

namespace LeanMultisig.Program.SpendingLimitIx

open LeanSVM
open LeanSVM.CPI
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers
open LeanMultisig.Program.VaultIx

/-! `SpendingLimit` account layout. -/
namespace SpendingAcc
abbrev offDisc       : UInt64 := 0
abbrev offMultisig   : UInt64 := 8
abbrev offCreateKey  : UInt64 := 40
abbrev offVaultIdx   : UInt64 := 72
abbrev offMint       : UInt64 := 73
abbrev offAmount     : UInt64 := 105
abbrev offPeriod     : UInt64 := 113
abbrev offRemaining  : UInt64 := 114
abbrev offLastReset  : UInt64 := 122
abbrev offBump       : UInt64 := 130
abbrev offMembersLen : UInt64 := 131
abbrev offMembers    : UInt64 := 135
end SpendingAcc

/-- `"spending_limit"` (14 bytes LE): `8 + 4 + 2`. -/
abbrev tagSpendingLimit0 : UInt64 := 0x676e69646e657073
abbrev tagSpendingLimit1 : UInt32 := 0x6d696c5f
abbrev tagSpendingLimit2 : UInt16 := 0x7469

@[noinline] def findSpendingLimitBump
    (expectedKeyPtr multisigKeyPtr createKeyPtr progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 192
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) tagSpendingLimit0
  rawStoreU32 (buf + 16) tagSpendingLimit1
  rawStoreU16 (buf + 20) tagSpendingLimit2
  Seeds.writePdaMarker (buf + 23)
  let outPtr := buf + 48
  let slices := buf + 80
  Seeds.writeShaSlice slices 0 buf 8
  Seeds.writeShaSlice slices 1 multisigKeyPtr 32
  Seeds.writeShaSlice slices 2 (buf + 8) 14
  Seeds.writeShaSlice slices 3 createKeyPtr 32
  Seeds.writeShaSlice slices 4 (buf + 22) 1
  Seeds.writeShaSlice slices 5 progIdPtr 32
  Seeds.writeShaSlice slices 6 (buf + 23) 21
  let b ← Seeds.findCanonicalBumpLoop slices 7 (buf + 22) outPtr 255
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds
  return b

/-- Derive canonical `SpendingLimit` PDA address into `outKeyPtr`, returning `bump`. -/
@[noinline] def deriveCanonicalSpendingLimitAddress
    (multisigKeyPtr createKeyPtr progIdPtr outKeyPtr : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 160
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) tagSpendingLimit0
  rawStoreU32 (buf + 16) tagSpendingLimit1
  rawStoreU16 (buf + 20) tagSpendingLimit2
  Seeds.writePdaMarker (buf + 23)
  let slices := buf + 48
  Seeds.writeShaSlice slices 0 buf 8
  Seeds.writeShaSlice slices 1 multisigKeyPtr 32
  Seeds.writeShaSlice slices 2 (buf + 8) 14
  Seeds.writeShaSlice slices 3 createKeyPtr 32
  Seeds.writeShaSlice slices 4 (buf + 22) 1
  Seeds.writeShaSlice slices 5 progIdPtr 32
  Seeds.writeShaSlice slices 6 (buf + 23) 21
  Seeds.findCanonicalBumpLoop slices 7 (buf + 22) outKeyPtr 255

/-- Verify `SpendingLimit` PDA against its stored `bump`. -/
@[noinline] def verifySpendingLimitPda
    (expectedKeyPtr multisigKeyPtr createKeyPtr progIdPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 192
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) tagSpendingLimit0
  rawStoreU32 (buf + 16) tagSpendingLimit1
  rawStoreU16 (buf + 20) tagSpendingLimit2
  rawStoreU8 (buf + 22) bump
  Seeds.writePdaMarker (buf + 23)
  let outPtr := buf + 48
  let slices := buf + 80
  Seeds.writeShaSlice slices 0 buf 8
  Seeds.writeShaSlice slices 1 multisigKeyPtr 32
  Seeds.writeShaSlice slices 2 (buf + 8) 14
  Seeds.writeShaSlice slices 3 createKeyPtr 32
  Seeds.writeShaSlice slices 4 (buf + 22) 1
  Seeds.writeShaSlice slices 5 progIdPtr 32
  Seeds.writeShaSlice slices 6 (buf + 23) 21
  let rc ← sha256 slices 7 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds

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

private def containsKeyLinear (base keyPtr : Ptr) (i n : UInt64) : SolanaM Bool := do
  if h : i < n then
    let eq ← pubkeyEq (base + i * 32) keyPtr
    if eq then return true
    containsKeyLinear base keyPtr (i + 1) n
  else
    return false
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hsz : n.toNat < UInt64.size := n.toBitVec.isLt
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

  let slBump ← findSpendingLimitBump (AccountView.keyPtr slAcc) (AccountView.keyPtr multisig) createKeyPtr progId
  let space : UInt64 := SpendingAcc.offMembers + memBytes + 4 + destBytes
  let curLen ← AccountView.dataLen slAcc
  if curLen == 0 then
    initSpendingLimitPda sysProg rentPayer slAcc multisig createKeyPtr progId space slBump
  else
    SolanaM.require (curLen ≥ space) Err.accountDataTooSmall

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

/-- Shared `SpendingLimit` validator: owner, min size, discriminator, `multisig` link, and PDA. -/
@[noinline] def requireSpendingLimitFor
    (slAcc multisig : AccountView) (progId : Ptr) : SolanaM Unit := do
  let slOwned ← pubkeyEq (AccountView.ownerPtr slAcc) progId
  SolanaM.require slOwned Errors.illegalAccountOwner
  let slLen ← AccountView.dataLen slAcc
  SolanaM.require (slLen ≥ SpendingAcc.offMembers + 4) Err.invalidAccountData
  let slDisc ← AccountView.readDataU64 slAcc SpendingAcc.offDisc
  SolanaM.require (slDisc == Discriminators.accSpendingLimit) Err.invalidAccountData
  let slPtr := AccountView.dataPtr slAcc
  let msEq ← pubkeyEq (slPtr + SpendingAcc.offMultisig) (AccountView.keyPtr multisig)
  SolanaM.require msEq Errors.invalidAccount
  let slBump ← rawLoadU8 (slPtr + SpendingAcc.offBump)
  verifySpendingLimitPda (AccountView.keyPtr slAcc) (AccountView.keyPtr multisig) (slPtr + SpendingAcc.offCreateKey) progId slBump

/-- Check whether `tokProg` is executable SPL Token or Token-2022. -/
@[inline] private def requireTokenProgram (tokProg : AccountView) : SolanaM Unit := do
  let isExec ← AccountView.isExecutable tokProg
  SolanaM.require isExec Errors.invalidAccount
  let p := AccountView.keyPtr tokProg
  let w0 ← rawLoadU64 p
  let w1 ← rawLoadU64 (p + 8)
  let w2 ← rawLoadU64 (p + 16)
  let w3 ← rawLoadU64 (p + 24)
  let isSpl := w0 == 0x93a165d7e1f6dd06 && w1 == 0x0ac79ebce46e1cbd9 && w2 == 0x91375b5fed85b41c && w3 == 0xa900ff7e85f58c3a
  let is2022 := w0 == 0xde8f75eee1f6dd06 && w1 == 0xdacd6ce4bc5d4218 && w2 == 0x270db9834dfc1ab6 && w3 == 0xfc8ba1d828f9bdfe
  SolanaM.require (isSpl || is2022) Errors.invalidAccount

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

  requireSpendingLimitFor slAcc multisig progId
  let aliased ← pubkeyEq (AccountView.keyPtr slAcc) (AccountView.keyPtr rentCollector)
  SolanaM.require (!aliased) Errors.invalidAccount

  closeAccount slAcc rentCollector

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
  requireSpendingLimitFor slAcc multisig progId
  let slPtr := AccountView.dataPtr slAcc
  let slLen ← AccountView.dataLen slAcc

  let memLenU32 ← rawLoadU32 (slPtr + SpendingAcc.offMembersLen)
  let memLen := memLenU32.toUInt64
  let destLenOff := SpendingAcc.offMembers + memLen * 32
  SolanaM.require (destLenOff + 4 ≤ slLen) Err.invalidAccountData
  let isSlMem ← containsKeyLinear (slPtr + SpendingAcc.offMembers) (AccountView.keyPtr member) 0 memLen
  SolanaM.require isSlMem Errors.unauthorized

  let destLenU32 ← rawLoadU32 (slPtr + destLenOff)
  let destLen := destLenU32.toUInt64
  if destLen > 0 then
    SolanaM.require (destLenOff + 4 + destLen * 32 ≤ slLen) Err.invalidAccountData
    let okDest ← containsKeyLinear (slPtr + destLenOff + 4) (AccountView.keyPtr destination) 0 destLen
    SolanaM.require okDest Errors.invalidDestination

  let (useAmount, off1) ← Borsh.readU64 ixPtr ixLen 8
  let (decimals, off2) ← Borsh.readU8 ixPtr ixLen off1
  let offEnd ← Borsh.skipOptionString ixPtr ixLen off2
  SolanaM.require (offEnd == ixLen) Err.borshIoError

  let now ← getClockTimestamp
  let period ← rawLoadU8 (slPtr + SpendingAcc.offPeriod)
  let periodSec : UInt64 :=
    if period == 1 then 86400
    else if period == 2 then 604800
    else if period == 3 then 2592000
    else 0
  if periodSec > 0 then
    let lastReset ← rawLoadU64 (slPtr + SpendingAcc.offLastReset)
    if i64Gt now lastReset then
      let passed := now - lastReset
      if passed > periodSec then
        let fullAmt ← rawLoadU64 (slPtr + SpendingAcc.offAmount)
        rawStoreU64 (slPtr + SpendingAcc.offRemaining) fullAmt
        let periods := passed / periodSec
        rawStoreU64 (slPtr + SpendingAcc.offLastReset) (lastReset + periods * periodSec)

  let remAmt ← rawLoadU64 (slPtr + SpendingAcc.offRemaining)
  SolanaM.require (remAmt ≥ useAmount) Errors.spendingLimitExceeded
  rawStoreU64 (slPtr + SpendingAcc.offRemaining) (remAmt - useAmount)

  let vaultIndex ← rawLoadU8 (slPtr + SpendingAcc.offVaultIdx)
  let exactVaultBump ← Seeds.findCanonicalVaultBump (AccountView.keyPtr vault) (AccountView.keyPtr multisig) progId vaultIndex

  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU32 (tagBuf + 8) Seeds.tagVault0
  rawStoreU8  (tagBuf + 12) Seeds.tagVault1
  rawStoreU8  (tagBuf + 13) vaultIndex
  rawStoreU8  (tagBuf + 14) exactVaultBump
  let signersArrPtr ← writePdaSigner5 sbuf tagBuf 8 (AccountView.keyPtr multisig) 32 (tagBuf + 8) 5 (tagBuf + 13) 1 (tagBuf + 14) 1

  let isSol ← isZero32 (slPtr + SpendingAcc.offMint)
  if isSol then
    SolanaM.require (totalAccs ≥ 6) Errors.missingAccount
    let sysProg ← AccountView.nextCursor destination
    requireSystemProgram sysProg
    let aliased ← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr destination)
    SolanaM.require (!aliased) Errors.invalidDestination
    SolanaM.require (decimals == 9) Errors.decimalsMismatch

    let metas := cpiBuf + 40
    let infos := cpiBuf + 104
    let dataPtr := cpiBuf + 328
    writeMeta metas vault 1 1
    writeMeta (metas + 16) destination 1 0
    writeAccountInfo infos vault
    writeAccountInfo (infos + 56) destination
    rawStoreU32 dataPtr 2
    rawStoreU64 (dataPtr + 4) useAmount
    writeInstruction cpiBuf (AccountView.keyPtr sysProg) metas 2 dataPtr 12
    let rc ← sysInvokeSignedC cpiBuf infos 2 signersArrPtr 1
    SolanaM.require (rc == 0) rc
  else
    SolanaM.require (totalAccs ≥ 10) Errors.missingAccount
    let sysProg ← AccountView.nextCursor destination
    let mint ← AccountView.nextCursor sysProg
    let vaultAta ← AccountView.nextCursor mint
    let destAta ← AccountView.nextCursor vaultAta
    let tokProg ← AccountView.nextCursor destAta
    requireTokenProgram tokProg
    let mintEq ← pubkeyEq (AccountView.keyPtr mint) (slPtr + SpendingAcc.offMint)
    SolanaM.require mintEq Errors.invalidMint
    let mintOwned ← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)
    SolanaM.require mintOwned Errors.illegalAccountOwner
    AccountView.requireWritable vaultAta
    AccountView.requireWritable destAta
    let vaultAtaOwned ← pubkeyEq (AccountView.ownerPtr vaultAta) (AccountView.keyPtr tokProg)
    SolanaM.require vaultAtaOwned Errors.illegalAccountOwner
    let destAtaOwned ← pubkeyEq (AccountView.ownerPtr destAta) (AccountView.keyPtr tokProg)
    SolanaM.require destAtaOwned Errors.illegalAccountOwner
    let ataAlias ← pubkeyEq (AccountView.keyPtr vaultAta) (AccountView.keyPtr destAta)
    SolanaM.require (!ataAlias) Errors.invalidDestination
    let vaultAtaLen ← AccountView.dataLen vaultAta
    SolanaM.require (vaultAtaLen ≥ 165) Err.invalidAccountData
    let destAtaLen ← AccountView.dataLen destAta
    SolanaM.require (destAtaLen ≥ 165) Err.invalidAccountData
    let vaultAtaPtr := AccountView.dataPtr vaultAta
    let destAtaPtr := AccountView.dataPtr destAta
    let vMintEq ← pubkeyEq vaultAtaPtr (AccountView.keyPtr mint)
    SolanaM.require vMintEq Errors.invalidMint
    let vOwnerEq ← pubkeyEq (vaultAtaPtr + 32) (AccountView.keyPtr vault)
    SolanaM.require vOwnerEq Errors.invalidAccount
    let dMintEq ← pubkeyEq destAtaPtr (AccountView.keyPtr mint)
    SolanaM.require dMintEq Errors.invalidMint
    let dOwnerEq ← pubkeyEq (destAtaPtr + 32) (AccountView.keyPtr destination)
    SolanaM.require dOwnerEq Errors.invalidDestination

    -- SPL Token / Token-2022 `TransferChecked` (opcode = 12, amount: u64, decimals: u8)
    let metas := cpiBuf + 40
    let infos := cpiBuf + 104
    let dataPtr := cpiBuf + 328
    writeMeta metas vaultAta 1 0
    writeMeta (metas + 16) mint 0 0
    writeMeta (metas + 32) destAta 1 0
    writeMeta (metas + 48) vault 0 1
    writeAccountInfo infos vaultAta
    writeAccountInfo (infos + 56) mint
    writeAccountInfo (infos + 112) destAta
    writeAccountInfo (infos + 168) vault
    rawStoreU8  dataPtr 12
    rawStoreU64 (dataPtr + 1) useAmount
    rawStoreU8  (dataPtr + 9) decimals
    writeInstruction cpiBuf (AccountView.keyPtr tokProg) metas 4 dataPtr 10
    let rc ← sysInvokeSignedC cpiBuf infos 4 signersArrPtr 1
    SolanaM.require (rc == 0) rc

end LeanMultisig.Program.SpendingLimitIx
