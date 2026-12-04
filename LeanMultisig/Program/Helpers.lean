/-
  LeanMultisig.Program.Helpers
  Zero-heap clock, PDA creation (`Transfer + Allocate + Assign`), and in-place vector helpers.
-/
import LeanSVM
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Borsh

namespace LeanMultisig.Program.Helpers

open LeanSVM
open LeanSVM.CPI
open LeanMultisig.Wire

/-- Read `Clock.unix_timestamp` (`UInt64` at byte offset 32 of `sol_get_clock_sysvar` 40B struct). -/
@[noinline] def getClockTimestamp : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  rawLoadU64 (buf + 32)

/-- Standard Agave rent-exempt minimum lamports for `space` bytes (`(space + 128) * 6960`). -/
@[inline] def rentExemptMinimum (space : UInt64) : UInt64 :=
  (space + 128) * 6960

/-- Copy `n` bytes from `src` to `dst` forward (safe when `dst ≤ src`). -/
@[noinline] def copyFwd (dst src n i : UInt64) : SolanaM Unit := do
  if h : i < n then
    let b ← rawLoadU8 (src + i)
    rawStoreU8 (dst + i) b
    copyFwd dst src n (i + 1)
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

/-- Copy `n` bytes from `src` to `dst` backward (safe when `dst ≥ src`). -/
@[noinline] def copyBwd (dst src i : UInt64) : SolanaM Unit := do
  if h : i == 0 then return ()
  else
    let idx := i - 1
    let b ← rawLoadU8 (src + idx)
    rawStoreU8 (dst + idx) b
    copyBwd dst src idx
termination_by i.toNat
decreasing_by
  have hne : i ≠ 0 := by intro h0; simp [h0] at h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < i.toNat := by
    have hnz : i.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (i - 1).toNat < i.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

/-- Zero `n` bytes at `dst`. -/
@[noinline] def zeroBytes (dst n i : UInt64) : SolanaM Unit := do
  if h : i < n then
    rawStoreU8 (dst + i) 0
    zeroBytes dst n (i + 1)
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

/-- Check if 32 bytes at `p` are all zero. -/
@[inline] def isZero32 (p : Ptr) : SolanaM Bool := do
  let w0 ← rawLoadU64 p
  let w1 ← rawLoadU64 (p + 8)
  let w2 ← rawLoadU64 (p + 16)
  let w3 ← rawLoadU64 (p + 24)
  return (w0 ||| w1 ||| w2 ||| w3) == 0

/-- Validate that `sysProg` is the executable System Program (`11111111111111111111111111111111`). -/
@[inline] def requireSystemProgram (sysProg : AccountView) : SolanaM Unit := do
  let isSysKey ← isZero32 (AccountView.keyPtr sysProg)
  SolanaM.require isSysKey Errors.invalidAccount
  let isExec ← AccountView.isExecutable sysProg
  SolanaM.require isExec Errors.invalidAccount

/-- Allocate + Assign a PDA account via `SystemProgram::Allocate` (opcode 8) and
    `SystemProgram::Assign` (opcode 1), plus `SystemProgram::Transfer` (opcode 2) for rent.
    Validates the executable System Program, requires `pdaAcc` to be initially empty and
    System-owned, and verifies resulting ownership and data length after CPI. -/
@[noinline] def allocateAndAssignPda
    (sysProg payer pdaAcc : AccountView)
    (progId : Ptr) (space : UInt64)
    (signersArrPtr : Ptr) : SolanaM Unit := do
  requireSystemProgram sysProg
  let initLen ← AccountView.dataLen pdaAcc
  SolanaM.require (initLen == 0) Err.accountAlreadyInitialized
  let initSysOwned ← isZero32 (AccountView.ownerPtr pdaAcc)
  SolanaM.require initSysOwned Errors.illegalAccountOwner
  let curLamports ← AccountView.lamports pdaAcc
  let minRent := rentExemptMinimum space
  if curLamports < minRent then
    let needed := minRent - curLamports
    systemTransfer sysProg payer pdaAcc needed
  -- Allocate `space` bytes (opcode 8)
  -- 40B ix + 16B meta + 56B info + 16B data = 128 bytes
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
  -- Assign owner to `progId` (opcode 1)
  -- Reuse `buf`: data is 36 bytes [1u32, progId(32B)]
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

/-- Build a 1-signer `SolSignerSeeds` array for 3 seeds `(s0, s1, bump)` in `sbuf` (64 bytes). -/
@[inline] def writePdaSigner3
    (sbuf p0 : Ptr) (l0 : UInt64) (p1 : Ptr) (l1 : UInt64) (p2 : Ptr) (l2 : UInt64) : SolanaM Ptr := do
  rawStoreU64 sbuf        p0
  rawStoreU64 (sbuf + 8)  l0
  rawStoreU64 (sbuf + 16) p1
  rawStoreU64 (sbuf + 24) l1
  rawStoreU64 (sbuf + 32) p2
  rawStoreU64 (sbuf + 40) l2
  let arr := sbuf + 48
  rawStoreU64 arr sbuf
  rawStoreU64 (arr + 8) 3
  return arr

/-- Build a 1-signer `SolSignerSeeds` array for 4 seeds `(s0, s1, s2, bump)` in `sbuf` (80 bytes). -/
@[inline] def writePdaSigner4
    (sbuf p0 : Ptr) (l0 : UInt64) (p1 : Ptr) (l1 : UInt64)
    (p2 : Ptr) (l2 : UInt64) (p3 : Ptr) (l3 : UInt64) : SolanaM Ptr := do
  -- 4 * 16 = 64 bytes for seeds, 16 bytes for signer entry
  rawStoreU64 sbuf        p0
  rawStoreU64 (sbuf + 8)  l0
  rawStoreU64 (sbuf + 16) p1
  rawStoreU64 (sbuf + 24) l1
  rawStoreU64 (sbuf + 32) p2
  rawStoreU64 (sbuf + 40) l2
  rawStoreU64 (sbuf + 48) p3
  rawStoreU64 (sbuf + 56) l3
  let arr := sbuf + 64
  rawStoreU64 arr sbuf
  rawStoreU64 (arr + 8) 4
  return arr

/-- Build a 1-signer `SolSignerSeeds` array for 5 seeds in `sbuf` (96 bytes). -/
@[inline] def writePdaSigner5
    (sbuf p0 : Ptr) (l0 : UInt64) (p1 : Ptr) (l1 : UInt64)
    (p2 : Ptr) (l2 : UInt64) (p3 : Ptr) (l3 : UInt64)
    (p4 : Ptr) (l4 : UInt64) : SolanaM Ptr := do
  rawStoreU64 sbuf        p0
  rawStoreU64 (sbuf + 8)  l0
  rawStoreU64 (sbuf + 16) p1
  rawStoreU64 (sbuf + 24) l1
  rawStoreU64 (sbuf + 32) p2
  rawStoreU64 (sbuf + 40) l2
  rawStoreU64 (sbuf + 48) p3
  rawStoreU64 (sbuf + 56) l3
  rawStoreU64 (sbuf + 64) p4
  rawStoreU64 (sbuf + 72) l4
  let arr := sbuf + 80
  rawStoreU64 arr sbuf
  rawStoreU64 (arr + 8) 5
  return arr

/-- Build a 1-signer `SolSignerSeeds` array for 6 seeds in `sbuf` (112 bytes). -/
@[inline] def writePdaSigner6
    (sbuf p0 : Ptr) (l0 : UInt64) (p1 : Ptr) (l1 : UInt64)
    (p2 : Ptr) (l2 : UInt64) (p3 : Ptr) (l3 : UInt64)
    (p4 : Ptr) (l4 : UInt64) (p5 : Ptr) (l5 : UInt64) : SolanaM Ptr := do
  rawStoreU64 sbuf        p0
  rawStoreU64 (sbuf + 8)  l0
  rawStoreU64 (sbuf + 16) p1
  rawStoreU64 (sbuf + 24) l1
  rawStoreU64 (sbuf + 32) p2
  rawStoreU64 (sbuf + 40) l2
  rawStoreU64 (sbuf + 48) p3
  rawStoreU64 (sbuf + 56) l3
  rawStoreU64 (sbuf + 64) p4
  rawStoreU64 (sbuf + 72) l4
  rawStoreU64 (sbuf + 80) p5
  rawStoreU64 (sbuf + 88) l5
  let arr := sbuf + 96
  rawStoreU64 arr sbuf
  rawStoreU64 (arr + 8) 6
  return arr

/-- Find canonical bump (from 255 down to 0) for a 3-seed PDA `[s0, s1, s2]` — or verify given bump. -/
def findBump3Loop (s0 l0 s1 l1 s2 l2 progIdPtr outPtr slices buf : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 buf b
  Seeds.writeShaSlice slices 0 s0 l0
  Seeds.writeShaSlice slices 1 s1 l1
  Seeds.writeShaSlice slices 2 s2 l2
  Seeds.writeShaSlice slices 3 buf 1
  Seeds.writeShaSlice slices 4 progIdPtr 32
  Seeds.writeShaSlice slices 5 (buf + 1) 21
  let rc ← sha256 slices 6 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq outPtr (buf + 32)
  if eq then return b
  if h : b == 0 then SolanaM.fail Err.invalidSeeds
  else findBump3Loop s0 l0 s1 l1 s2 l2 progIdPtr outPtr slices buf (b - 1)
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

/-- Signed 64-bit `a ≥ b` via sign-bit flip (two's-complement monotonic order). -/
@[inline] def i64Ge (a b : UInt64) : Bool :=
  (a ^^^ 0x8000000000000000) ≥ (b ^^^ 0x8000000000000000)

/-- Signed 64-bit `a > b` via sign-bit flip (two's-complement monotonic order). -/
@[inline] def i64Gt (a b : UInt64) : Bool :=
  (a ^^^ 0x8000000000000000) > (b ^^^ 0x8000000000000000)

/-- Close a program-owned account: require distinct writable accounts, transfer all lamports
    to `dest`, zero all data bytes, reset data length to 0, and reassign owner to System Program. -/
@[noinline] def closeAccount (acc dest : AccountView) : SolanaM Unit := do
  AccountView.requireWritable acc
  AccountView.requireWritable dest
  let aliased ← pubkeyEq (AccountView.keyPtr acc) (AccountView.keyPtr dest)
  SolanaM.require (!aliased) Errors.invalidAccount
  let accLamports ← AccountView.lamports acc
  let destLamports ← AccountView.lamports dest
  let newDest ← checkedAdd64 destLamports accLamports
  AccountView.setLamports dest newDest
  AccountView.setLamports acc 0
  let dlen ← AccountView.dataLen acc
  if dlen > 0 then
    zeroBytes (AccountView.dataPtr acc) dlen 0
    rawStoreU64 (acc + ABI.accDataLenOffset) 0
  zeroBytes (AccountView.ownerPtr acc) 32 0

end LeanMultisig.Program.Helpers
