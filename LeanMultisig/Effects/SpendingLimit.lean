/-
  LeanMultisig.Effects.SpendingLimit
  Capability-gated SpendingLimit validation, closing, and SOL / SPL transfer execution.

  Security boundary:
  - `SpendingLimitFor.mk` and `ValidatedLimitTransfer.mk` are `private` to this module.
  - Vault PDA signer-seed construction and `sysInvokeSignedC` for spending limits are
    `private` to this module and reachable only through `ValidatedLimitTransfer`.
  - `closeSpendingLimit` requires a `SpendingLimitFor` capability and delegates to
    `Effects.Close.closeAccount`.
-/
import LeanSVM
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.Accounts
import LeanMultisig.Program.Helpers
import LeanMultisig.Effects.Close

namespace LeanMultisig.Effects.SpendingLimit

open LeanSVM
open LeanSVM.CPI
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers
open LeanMultisig.Effects.Close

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

@[noinline] def findSpendingLimitBumpForCreate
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
  Seeds.findCanonicalBumpForSignedCreateLoop slices 7 (buf + 22) outPtr expectedKeyPtr 255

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

/-- Capability token proving `slAcc` is owned by `progId`, has `SpendingLimit` layout
    and discriminator, is linked to `multisig`, and matches its canonical PDA. -/
structure SpendingLimitFor where
  private mk ::
  slAcc    : AccountView
  multisig : AccountView

/-- Validate `slAcc` for `multisig` and return a `SpendingLimitFor` capability. -/
@[noinline] def validateSpendingLimitFor
    (slAcc multisig : AccountView) (progId : Ptr) : SolanaM SpendingLimitFor := do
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
  return ⟨slAcc, multisig⟩

/-- Close a validated `SpendingLimitFor` account to `dest`, rejecting aliasing. -/
@[noinline] def closeSpendingLimit (sl : SpendingLimitFor) (dest : AccountView) : SolanaM Unit := do
  AccountView.requireWritable sl.slAcc
  AccountView.requireWritable dest
  Effects.Close.closeAccount sl.slAcc dest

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

/-- Capability token proving that a spending-limit transfer's delegate, destination,
    period/amount debit, vault PDA, mint, token accounts, and executable transfer program
    have all been validated. Private constructor prevents bypassing validation. -/
structure ValidatedLimitTransfer where
  private mk ::
  isSol          : Bool
  multisig       : AccountView
  vault          : AccountView
  destination    : AccountView
  progAcc        : AccountView
  mint           : AccountView
  vaultAta       : AccountView
  destAta        : AccountView
  useAmount      : UInt64
  decimals       : UInt8
  vaultIndex     : UInt8
  exactVaultBump : UInt8

@[inline] private def validateLimitTransfer
    (sl : SpendingLimitFor) (member vault destination : AccountView)
    (totalAccs : UInt64) (progId : Ptr) (useAmount : UInt64) (decimals : UInt8) :
    SolanaM ValidatedLimitTransfer := do
  let slAcc := sl.slAcc
  let multisig := sl.multisig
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

  let isSol ← isZero32 (slPtr + SpendingAcc.offMint)
  if isSol then
    SolanaM.require (totalAccs ≥ 6) Errors.missingAccount
    let sysProg ← AccountView.nextCursor destination
    requireSystemProgram sysProg
    let aliased ← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr destination)
    SolanaM.require (!aliased) Errors.invalidDestination
    SolanaM.require (decimals == 9) Errors.decimalsMismatch
    return ⟨true, multisig, vault, destination, sysProg, 0, 0, 0, useAmount, decimals, vaultIndex, exactVaultBump⟩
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
    return ⟨false, multisig, vault, destination, tokProg, mint, vaultAta, destAta, useAmount, decimals, vaultIndex, exactVaultBump⟩

@[inline] private def executeLimitTransfer
    (tx : ValidatedLimitTransfer) (sbuf tagBuf cpiBuf : Ptr) : SolanaM Unit := do
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU32 (tagBuf + 8) Seeds.tagVault0
  rawStoreU8  (tagBuf + 12) Seeds.tagVault1
  rawStoreU8  (tagBuf + 13) tx.vaultIndex
  rawStoreU8  (tagBuf + 14) tx.exactVaultBump
  let signersArrPtr ← writePdaSigner5 sbuf tagBuf 8 (AccountView.keyPtr tx.multisig) 32 (tagBuf + 8) 5 (tagBuf + 13) 1 (tagBuf + 14) 1

  let metas := cpiBuf + 40
  let infos := cpiBuf + 104
  let dataPtr := cpiBuf + 328
  if tx.isSol then
    writeMeta metas tx.vault 1 1
    writeMeta (metas + 16) tx.destination 1 0
    writeAccountInfo infos tx.vault
    writeAccountInfo (infos + 56) tx.destination
    rawStoreU32 dataPtr 2
    rawStoreU64 (dataPtr + 4) tx.useAmount
    writeInstruction cpiBuf (AccountView.keyPtr tx.progAcc) metas 2 dataPtr 12
    let rc ← sysInvokeSignedC cpiBuf infos 2 signersArrPtr 1
    SolanaM.require (rc == 0) rc
  else
    writeMeta metas tx.vaultAta 1 0
    writeMeta (metas + 16) tx.mint 0 0
    writeMeta (metas + 32) tx.destAta 1 0
    writeMeta (metas + 48) tx.vault 0 1
    writeAccountInfo infos tx.vaultAta
    writeAccountInfo (infos + 56) tx.mint
    writeAccountInfo (infos + 112) tx.destAta
    writeAccountInfo (infos + 168) tx.vault
    rawStoreU8  dataPtr 12
    rawStoreU64 (dataPtr + 1) tx.useAmount
    rawStoreU8  (dataPtr + 9) tx.decimals
    writeInstruction cpiBuf (AccountView.keyPtr tx.progAcc) metas 4 dataPtr 10
    let rc ← sysInvokeSignedC cpiBuf infos 4 signersArrPtr 1
    SolanaM.require (rc == 0) rc

/-- Shared spending-limit transfer effect: validates into `ValidatedLimitTransfer` and
    executes the signed SOL or SPL Token / Token-2022 transfer. -/
@[noinline] def executeSpendingLimitUse
    (sl : SpendingLimitFor) (member vault destination : AccountView)
    (totalAccs : UInt64) (progId : Ptr) (useAmount : UInt64) (decimals : UInt8)
    (sbuf tagBuf cpiBuf : Ptr) : SolanaM Unit := do
  let tx ← validateLimitTransfer sl member vault destination totalAccs progId useAmount decimals
  executeLimitTransfer tx sbuf tagBuf cpiBuf

end LeanMultisig.Effects.SpendingLimit
