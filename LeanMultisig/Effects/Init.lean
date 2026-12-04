/-
  LeanMultisig.Effects.Init
  Capability-gated PDA allocation and assignment (`Transfer + Allocate + Assign`).

  `FreshPda.mk` is `private` to this module: callers must pass `validateFreshPda`
  (requiring executable System Program, `dataLen == 0`, and System Program ownership)
  before `allocateAndAssignFreshPda` will invoke the System Program with PDA signer seeds.
-/
import LeanSVM
import LeanMultisig.Wire.Errors
import LeanMultisig.Program.Helpers

namespace LeanMultisig.Effects.Init

open LeanSVM
open LeanSVM.CPI
open LeanMultisig.Wire
open LeanMultisig.Program.Helpers

/-- Capability token proving `pdaAcc` is uninitialized (`dataLen == 0`, System-owned)
    and `sysProg` is the executable System Program. Constructor is `private`. -/
structure FreshPda where
  private mk ::
  sysProg : AccountView
  pdaAcc  : AccountView

/-- Validate that `sysProg` is the executable System Program and `pdaAcc` is fresh
    (`dataLen == 0` and System-owned), returning a `FreshPda` capability. -/
@[inline] def validateFreshPda (sysProg pdaAcc : AccountView) : SolanaM FreshPda := do
  requireSystemProgram sysProg
  let initLen ← AccountView.dataLen pdaAcc
  SolanaM.require (initLen == 0) Err.accountAlreadyInitialized
  let initSysOwned ← isZero32 (AccountView.ownerPtr pdaAcc)
  SolanaM.require initSysOwned Errors.illegalAccountOwner
  return ⟨sysProg, pdaAcc⟩

/-- Allocate + Assign a validated `FreshPda` via `SystemProgram::Allocate` (opcode 8) and
    `SystemProgram::Assign` (opcode 1), plus `SystemProgram::Transfer` (opcode 2) for rent,
    and verify resulting ownership (`progId`) and `dataLen == space` after CPI. -/
@[inline] def allocateAndAssignFreshPda
    (fresh : FreshPda) (payer : AccountView)
    (progId : Ptr) (space : UInt64) (signersArrPtr : Ptr) : SolanaM Unit := do
  let sysProg := fresh.sysProg
  let pdaAcc := fresh.pdaAcc
  let curLamports ← AccountView.lamports pdaAcc
  let minRent := rentExemptMinimum space
  if curLamports < minRent then
    let needed := minRent - curLamports
    systemTransfer sysProg payer pdaAcc needed
  -- Allocate `space` bytes (opcode 8): 40B ix + 16B meta + 56B info + 16B data = 128 bytes
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pdaAcc 1 1
  writeAccountInfo infos pdaAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc1 ← sysInvokeSignedC buf infos 1 signersArrPtr 1
  SolanaM.require (rc1 == 0) rc1
  -- Assign owner to `progId` (opcode 1): data is 36 bytes [1u32, progId(32B)]
  let buf2 ← stackAlloc 152
  let metas2 := buf2 + 40
  let infos2 := buf2 + 56
  let data2  := buf2 + 112
  storeU32 data2 0 1
  pubkeyCopy (data2 + 4) progId
  writeMeta metas2 pdaAcc 1 1
  writeAccountInfo infos2 pdaAcc
  writeInstruction buf2 (AccountView.keyPtr sysProg) metas2 1 data2 36
  let rc2 ← sysInvokeSignedC buf2 infos2 1 signersArrPtr 1
  SolanaM.require (rc2 == 0) rc2
  let postOwned ← pubkeyEq (AccountView.ownerPtr pdaAcc) progId
  SolanaM.require postOwned Errors.illegalAccountOwner
  let postLen ← AccountView.dataLen pdaAcc
  SolanaM.require (postLen == space) Err.invalidAccountData

/-- Combined validate + allocate + assign entry point for PDA initialization. -/
@[noinline] def allocateAndAssignPda
    (sysProg payer pdaAcc : AccountView)
    (progId : Ptr) (space : UInt64)
    (signersArrPtr : Ptr) : SolanaM Unit := do
  let fresh ← validateFreshPda sysProg pdaAcc
  allocateAndAssignFreshPda fresh payer progId space signersArrPtr

/-- Validated System Program SOL transfer: enforces `sysProg` identity, `fromAcc` signer+writable, and `toAcc` writable. -/
@[noinline] def transferSol
    (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) : SolanaM Unit := do
  requireSystemProgram sysProg
  AccountView.requireSigner fromAcc
  AccountView.requireWritable fromAcc
  AccountView.requireWritable toAcc
  LeanSVM.CPI.systemTransfer sysProg fromAcc toAcc lamports

/-- Grow `acc` data length to `neededLen` (at most +10240 bytes per instruction), topping up rent from `rentPayer`. -/
@[noinline] def growAccountCapacity
    (acc rentPayer sysProg : AccountView) (neededLen : UInt64) : SolanaM Unit := do
  let curLen ← AccountView.dataLen acc
  if neededLen > curLen then
    SolanaM.require (neededLen - curLen ≤ 10240) Err.accountDataTooSmall
    AccountView.requireWritable acc
    AccountView.requireSigner rentPayer
    AccountView.requireWritable rentPayer
    requireSystemProgram sysProg
    let curLamports ← AccountView.lamports acc
    let minRent := rentExemptMinimum neededLen
    if curLamports < minRent then
      LeanSVM.CPI.systemTransfer sysProg rentPayer acc (minRent - curLamports)
    rawStoreU64 (acc + ABI.accDataLenOffset) neededLen

end LeanMultisig.Effects.Init
