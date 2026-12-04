/-
  LeanMultisig.Wire.Borsh
  Zero-heap Borsh cursor helpers over raw `Ptr` + `len` in `SolanaM`.
-/
import LeanSVM

namespace LeanMultisig.Wire.Borsh

open LeanSVM

/-- Bounds-checked read of `UInt8` at `base + off`, returning `(val, off + 1)`. -/
@[inline] def readU8 (base len off : UInt64) (err : UInt64 := Err.borshIoError) :
    SolanaM (UInt8 × UInt64) := do
  SolanaM.require (off < len) err
  let v ← rawLoadU8 (base + off)
  return (v, off + 1)

/-- Bounds-checked read of `UInt16` (LE) at `base + off`, returning `(val, off + 2)`. -/
@[inline] def readU16 (base len off : UInt64) (err : UInt64 := Err.borshIoError) :
    SolanaM (UInt16 × UInt64) := do
  SolanaM.require (off + 2 ≤ len && off ≤ off + 2) err
  let v ← rawLoadU16 (base + off)
  return (v, off + 2)

/-- Bounds-checked read of `UInt32` (LE) at `base + off`, returning `(val, off + 4)`. -/
@[inline] def readU32 (base len off : UInt64) (err : UInt64 := Err.borshIoError) :
    SolanaM (UInt32 × UInt64) := do
  SolanaM.require (off + 4 ≤ len && off ≤ off + 4) err
  let v ← rawLoadU32 (base + off)
  return (v, off + 4)

/-- Bounds-checked read of `UInt64` (LE) at `base + off`, returning `(val, off + 8)`. -/
@[inline] def readU64 (base len off : UInt64) (err : UInt64 := Err.borshIoError) :
    SolanaM (UInt64 × UInt64) := do
  SolanaM.require (off + 8 ≤ len && off ≤ off + 8) err
  let v ← rawLoadU64 (base + off)
  return (v, off + 8)

/-- Bounds-checked 32-byte Pubkey slice pointer at `base + off`, returning `(pkPtr, off + 32)`. -/
@[inline] def readPubkeyPtr (base len off : UInt64) (err : UInt64 := Err.borshIoError) :
    SolanaM (Ptr × UInt64) := do
  SolanaM.require (off + 32 ≤ len && off ≤ off + 32) err
  return (base + off, off + 32)

/-- Bounds-checked write of `UInt8` at `base + off`, returning `off + 1`. -/
@[inline] def writeU8 (base len off : UInt64) (v : UInt8) (err : UInt64 := Err.accountDataTooSmall) :
    SolanaM UInt64 := do
  SolanaM.require (off < len) err
  rawStoreU8 (base + off) v
  return off + 1

/-- Bounds-checked write of `UInt16` (LE) at `base + off`, returning `off + 2`. -/
@[inline] def writeU16 (base len off : UInt64) (v : UInt16) (err : UInt64 := Err.accountDataTooSmall) :
    SolanaM UInt64 := do
  SolanaM.require (off + 2 ≤ len && off ≤ off + 2) err
  rawStoreU16 (base + off) v
  return off + 2

/-- Bounds-checked write of `UInt32` (LE) at `base + off`, returning `off + 4`. -/
@[inline] def writeU32 (base len off : UInt64) (v : UInt32) (err : UInt64 := Err.accountDataTooSmall) :
    SolanaM UInt64 := do
  SolanaM.require (off + 4 ≤ len && off ≤ off + 4) err
  rawStoreU32 (base + off) v
  return off + 4

/-- Bounds-checked write of `UInt64` (LE) at `base + off`, returning `off + 8`. -/
@[inline] def writeU64 (base len off : UInt64) (v : UInt64) (err : UInt64 := Err.accountDataTooSmall) :
    SolanaM UInt64 := do
  SolanaM.require (off + 8 ≤ len && off ≤ off + 8) err
  rawStoreU64 (base + off) v
  return off + 8

/-- Bounds-checked copy of a 32-byte Pubkey to `base + off`, returning `off + 32`. -/
@[inline] def writePubkey (base len off srcPkPtr : UInt64) (err : UInt64 := Err.accountDataTooSmall) :
    SolanaM UInt64 := do
  SolanaM.require (off + 32 ≤ len && off ≤ off + 32) err
  pubkeyCopy (base + off) srcPkPtr
  return off + 32

/-- Read a Borsh `Option<Pubkey>`, returning `(isSome, pkPtr, nextOff)`.
    Note: when `isSome = false`, `pkPtr` is `0` and `nextOff = off + 1`. -/
@[inline] def readOptionPubkey (base len off : UInt64) (err : UInt64 := Err.borshIoError) :
    SolanaM (Bool × Ptr × UInt64) := do
  let (tag, off1) ← readU8 base len off err
  if tag == 0 then
    return (false, 0, off1)
  else
    SolanaM.require (tag == 1) err
    let (pkPtr, off2) ← readPubkeyPtr base len off1 err
    return (true, pkPtr, off2)

/-- Bounds-checked read of a strict Borsh `bool` (`0` or `1` only) at `base + off`,
    returning `(val, off + 1)`. -/
@[inline] def readBool (base len off : UInt64) (err : UInt64 := Err.borshIoError) :
    SolanaM (Bool × UInt64) := do
  let (b, off1) ← readU8 base len off err
  SolanaM.require (b ≤ 1) err
  return (b == 1, off1)

/-- Bounds-checked parse of a Borsh `Option<String>` (such as `memo: Option<String>`),
    requiring tag `0` or `1`, length `≤ maxLen`, and full byte span within `len`. -/
@[inline] def skipOptionString (base len off : UInt64) (maxLen : UInt64 := 1024)
    (err : UInt64 := Err.borshIoError) : SolanaM UInt64 := do
  let (tag, off1) ← readU8 base len off err
  if tag == 0 then
    return off1
  else
    SolanaM.require (tag == 1) err
    let (sLen, off2) ← readU32 base len off1 err
    let sLen64 := sLen.toUInt64
    SolanaM.require (sLen64 ≤ maxLen) err
    let off3 := off2 + sLen64
    SolanaM.require (off3 ≤ len && off2 ≤ off3) err
    return off3

private def pubkeyCmpLoop (a b i : Ptr) : SolanaM UInt8 := do
  if h : i < 32 then
    let ba ← rawLoadU8 (a + i)
    let bb ← rawLoadU8 (b + i)
    if ba < bb then return 1 -- lt
    if ba > bb then return 2 -- gt
    pubkeyCmpLoop a b (i + 1)
  else
    return 0 -- eq
termination_by 32 - i.toNat
decreasing_by
  have hlt : i.toNat < 32 := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Compare two 32-byte Pubkeys lexicographically (`0` if `a == b`, `1` if `a < b`, `2` if `a > b`).
    Matches Rust `[u8; 32]::Ord` so binary search and sorted insertion match Squads v4 bit-for-bit. -/
@[noinline] def pubkeyCmp (a b : Ptr) : SolanaM UInt8 :=
  pubkeyCmpLoop a b 0

end LeanMultisig.Wire.Borsh
