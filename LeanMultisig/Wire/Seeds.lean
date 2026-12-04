/-
  LeanMultisig.Wire.Seeds
  Exact Squads v4 PDA seed constants and zero-heap SHA-256 PDA verification.
-/
import LeanSVM
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Curve25519

namespace LeanMultisig.Wire.Seeds

open LeanSVM

/-- `"multisig"` (8 bytes LE). -/
abbrev tagMultisig : UInt64 := 0x67697369746c756d

/-- `"proposal"` (8 bytes LE). -/
abbrev tagProposal : UInt64 := 0x6c61736f706f7270

/-- `"transact"` (8 bytes LE) + `"io"` (2 bytes LE) + `"n"` (1 byte). -/
abbrev tagTx0 : UInt64 := 0x746361736e617274
abbrev tagTx1 : UInt16 := 0x6f69
abbrev tagTx2 : UInt8  := 0x6e

/-- `"vaul"` (4 bytes LE) + `"t"` (1 byte). -/
abbrev tagVault0 : UInt32 := 0x6c756176
abbrev tagVault1 : UInt8  := 0x74

/-- Write `"ProgramDerivedAddress"` (21 bytes) at `ptr`. -/
@[inline] def writePdaMarker (ptr : Ptr) : SolanaM Unit := do
  rawStoreU64 ptr        0x446d6172676f7250 -- "ProgramD"
  rawStoreU64 (ptr + 8)  0x6441646576697265 -- "erivedAd"
  rawStoreU32 (ptr + 16) 0x73657264         -- "dres"
  rawStoreU8  (ptr + 20) 0x73               -- "s"

/-- Write a `(ptr, len)` `SolBytes` entry at `arrPtr + idx * 16`. -/
@[inline] def writeShaSlice (arrPtr : Ptr) (idx : UInt64) (sPtr sLen : UInt64) : SolanaM Unit := do
  let off := idx * 16
  rawStoreU64 (arrPtr + off) sPtr
  rawStoreU64 (arrPtr + off + 8) sLen

/-- Verify Multisig PDA: `["multisig", "multisig", create_key, bump]`. -/
@[noinline] def verifyMultisigPda
    (expectedKeyPtr createKeyPtr progIdPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 160
  -- [0..8]: "multisig", [8..9]: bump, [9..30]: "ProgramDerivedAddress"
  rawStoreU64 buf tagMultisig
  rawStoreU8 (buf + 8) bump
  writePdaMarker (buf + 9)
  let outPtr := buf + 32
  let slices := buf + 64
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 buf 8
  writeShaSlice slices 2 createKeyPtr 32
  writeShaSlice slices 3 (buf + 8) 1
  writeShaSlice slices 4 progIdPtr 32
  writeShaSlice slices 5 (buf + 9) 21
  let rc ← sha256 slices 6 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds

/-- Verify Proposal PDA: `["multisig", multisig_key, "transaction", tx_index_le, "proposal", bump]`. -/
@[noinline] def verifyProposalPda
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (txIndex : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 224
  -- [0..8]: "multisig", [8..19]: "transaction", [19..27]: "proposal", [27..35]: txIndex, [35..36]: bump, [36..57]: marker
  rawStoreU64 buf tagMultisig
  rawStoreU64 (buf + 8)  tagTx0
  rawStoreU16 (buf + 16) tagTx1
  rawStoreU8  (buf + 18) tagTx2
  rawStoreU64 (buf + 19) tagProposal
  rawStoreU64 (buf + 27) txIndex
  rawStoreU8  (buf + 35) bump
  writePdaMarker (buf + 36)
  let outPtr := buf + 64
  let slices := buf + 96
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 27) 8
  writeShaSlice slices 4 (buf + 19) 8
  writeShaSlice slices 5 (buf + 35) 1
  writeShaSlice slices 6 progIdPtr 32
  writeShaSlice slices 7 (buf + 36) 21
  let rc ← sha256 slices 8 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds

/-- Verify Config/Vault Transaction PDA: `["multisig", multisig_key, "transaction", tx_index_le, bump]`. -/
@[noinline] def verifyTransactionPda
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (txIndex : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 208
  rawStoreU64 buf tagMultisig
  rawStoreU64 (buf + 8)  tagTx0
  rawStoreU16 (buf + 16) tagTx1
  rawStoreU8  (buf + 18) tagTx2
  rawStoreU64 (buf + 19) txIndex
  rawStoreU8  (buf + 27) bump
  writePdaMarker (buf + 28)
  let outPtr := buf + 56
  let slices := buf + 88
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 19) 8
  writeShaSlice slices 4 (buf + 27) 1
  writeShaSlice slices 5 progIdPtr 32
  writeShaSlice slices 6 (buf + 28) 21
  let rc ← sha256 slices 7 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds

/-- Verify Vault PDA: `["multisig", multisig_key, "vault", vault_index_u8, bump]`. -/
@[noinline] def verifyVaultPda
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (vaultIndex bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 184
  rawStoreU64 buf tagMultisig
  rawStoreU32 (buf + 8)  tagVault0
  rawStoreU8  (buf + 12) tagVault1
  rawStoreU8  (buf + 13) vaultIndex
  rawStoreU8  (buf + 14) bump
  writePdaMarker (buf + 15)
  let outPtr := buf + 40
  let slices := buf + 72
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 5
  writeShaSlice slices 3 (buf + 13) 1
  writeShaSlice slices 4 (buf + 14) 1
  writeShaSlice slices 5 progIdPtr 32
  writeShaSlice slices 6 (buf + 15) 21
  let rc ← sha256 slices 7 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds

/-- Shared canonical PDA bump search: loops `b = 255` down to `0`, computes `sha256`,
    and returns the FIRST (largest) bump whose digest is off Curve25519.
    Writes the resulting 32-byte PDA into `outPtr`. -/
@[noinline] def findCanonicalBumpLoop
    (slices : Ptr) (numSlices : UInt64) (bumpPtr outPtr : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 bumpPtr b
  let rc ← sha256 slices numSlices outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let onCurve ← Curve25519.ed25519IsOnCurvePtr outPtr
  if !onCurve then
    return b
  if h : b == 0 then
    SolanaM.fail Err.invalidSeeds
  else
    findCanonicalBumpLoop slices numSlices bumpPtr outPtr (b - 1)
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

/-- Fast PDA verification for already-initialized accounts that don't store their bump:
    loops `b = 255` down to `0` checking `sha256 == expectedKeyPtr` without `isOnCurve`. -/
@[noinline] def findMatchingBumpLoop
    (slices : Ptr) (numSlices : UInt64) (bumpPtr outPtr expectedKeyPtr : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 bumpPtr b
  let rc ← sha256 slices numSlices outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  if eq then
    return b
  if h : b == 0 then
    SolanaM.fail Err.invalidSeeds
  else
    findMatchingBumpLoop slices numSlices bumpPtr outPtr expectedKeyPtr (b - 1)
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

/-- Canonical PDA bump search for PDA creations that immediately verify `b` is off-curve via
    `sysInvokeSignedC` (`allocateAndAssignPda`). Checks `sha256 == expectedKeyPtr` first so the
    matching bump skips sBPF Curve25519 (~135k CUs saved per creation; 0 curve checks at `b = 255`),
    while proving every `b' > b` is on-curve.
    Note: once `lean-svm` exposes `sol_try_find_program_address`, both this loop and
    `findCanonicalBumpLoop` can be replaced by the native syscall. -/
@[noinline] def findCanonicalBumpForSignedCreateLoop
    (slices : Ptr) (numSlices : UInt64) (bumpPtr outPtr expectedKeyPtr : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 bumpPtr b
  let rc ← sha256 slices numSlices outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  if eq then
    return b
  let onCurve ← Curve25519.ed25519IsOnCurvePtr outPtr
  SolanaM.require onCurve Err.invalidSeeds
  if h : b == 0 then
    SolanaM.fail Err.invalidSeeds
  else
    findCanonicalBumpForSignedCreateLoop slices numSlices bumpPtr outPtr expectedKeyPtr (b - 1)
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

/-- Derive canonical Multisig PDA `["multisig", create_key, bump]` for signed PDA creation. -/
@[noinline] def findCanonicalMultisigBump
    (expectedKeyPtr createKeyPtr progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 160
  rawStoreU64 buf tagMultisig
  writePdaMarker (buf + 9)
  let outPtr := buf + 32
  let slices := buf + 64
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 buf 8
  writeShaSlice slices 2 createKeyPtr 32
  writeShaSlice slices 3 (buf + 8) 1
  writeShaSlice slices 4 progIdPtr 32
  writeShaSlice slices 5 (buf + 9) 21
  findCanonicalBumpForSignedCreateLoop slices 6 (buf + 8) outPtr expectedKeyPtr 255

/-- Derive canonical Proposal PDA `["multisig", multisig_key, "transaction", tx_index_le, "proposal", bump]`
    and require `expectedKeyPtr` matches. -/
@[noinline] def findCanonicalProposalBump
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (txIndex : UInt64) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 224
  rawStoreU64 buf tagMultisig
  rawStoreU64 (buf + 8)  tagTx0
  rawStoreU16 (buf + 16) tagTx1
  rawStoreU8  (buf + 18) tagTx2
  rawStoreU64 (buf + 19) tagProposal
  rawStoreU64 (buf + 27) txIndex
  writePdaMarker (buf + 36)
  let outPtr := buf + 64
  let slices := buf + 96
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 27) 8
  writeShaSlice slices 4 (buf + 19) 8
  writeShaSlice slices 5 (buf + 35) 1
  writeShaSlice slices 6 progIdPtr 32
  writeShaSlice slices 7 (buf + 36) 21
  let b ← findCanonicalBumpLoop slices 8 (buf + 35) outPtr 255
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds
  return b

/-- Derive canonical Proposal PDA for signed PDA creation (`proposal_create`). -/
@[noinline] def findCanonicalProposalBumpForCreate
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (txIndex : UInt64) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 224
  rawStoreU64 buf tagMultisig
  rawStoreU64 (buf + 8)  tagTx0
  rawStoreU16 (buf + 16) tagTx1
  rawStoreU8  (buf + 18) tagTx2
  rawStoreU64 (buf + 19) tagProposal
  rawStoreU64 (buf + 27) txIndex
  writePdaMarker (buf + 36)
  let outPtr := buf + 64
  let slices := buf + 96
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 27) 8
  writeShaSlice slices 4 (buf + 19) 8
  writeShaSlice slices 5 (buf + 35) 1
  writeShaSlice slices 6 progIdPtr 32
  writeShaSlice slices 7 (buf + 36) 21
  findCanonicalBumpForSignedCreateLoop slices 8 (buf + 35) outPtr expectedKeyPtr 255

/-- Derive canonical Transaction PDA `["multisig", multisig_key, "transaction", tx_index_le, bump]`
    and require `expectedKeyPtr` matches. -/
@[noinline] def findCanonicalTransactionBump
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (txIndex : UInt64) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 224
  rawStoreU64 buf tagMultisig
  rawStoreU64 (buf + 8)  tagTx0
  rawStoreU16 (buf + 16) tagTx1
  rawStoreU8  (buf + 18) tagTx2
  rawStoreU64 (buf + 19) txIndex
  writePdaMarker (buf + 28)
  let outPtr := buf + 56
  let slices := buf + 88
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 19) 8
  writeShaSlice slices 4 (buf + 27) 1
  writeShaSlice slices 5 progIdPtr 32
  writeShaSlice slices 6 (buf + 28) 21
  findCanonicalBumpForSignedCreateLoop slices 7 (buf + 27) outPtr expectedKeyPtr 255

/-- Derive canonical Vault PDA `["multisig", multisig_key, "vault", vault_index_u8, bump]`
    and require `expectedKeyPtr` matches. -/
@[noinline] def findCanonicalVaultBump
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (vaultIndex : UInt8) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 184
  rawStoreU64 buf tagMultisig
  rawStoreU32 (buf + 8)  tagVault0
  rawStoreU8  (buf + 12) tagVault1
  rawStoreU8  (buf + 13) vaultIndex
  writePdaMarker (buf + 15)
  let outPtr := buf + 40
  let slices := buf + 72
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 5
  writeShaSlice slices 3 (buf + 13) 1
  writeShaSlice slices 4 (buf + 14) 1
  writeShaSlice slices 5 progIdPtr 32
  writeShaSlice slices 6 (buf + 15) 21
  let b ← findCanonicalBumpLoop slices 7 (buf + 14) outPtr 255
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds
  return b

/-- Derive canonical Vault PDA bump (without an expected key, e.g. at `vaultTransactionCreate`). -/
@[noinline] def deriveCanonicalVaultBump
    (multisigKeyPtr progIdPtr : Ptr) (vaultIndex : UInt8) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 184
  rawStoreU64 buf tagMultisig
  rawStoreU32 (buf + 8)  tagVault0
  rawStoreU8  (buf + 12) tagVault1
  rawStoreU8  (buf + 13) vaultIndex
  writePdaMarker (buf + 15)
  let outPtr := buf + 40
  let slices := buf + 72
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 5
  writeShaSlice slices 3 (buf + 13) 1
  writeShaSlice slices 4 (buf + 14) 1
  writeShaSlice slices 5 progIdPtr 32
  writeShaSlice slices 6 (buf + 15) 21
  findCanonicalBumpLoop slices 7 (buf + 14) outPtr 255

/-- Derive canonical Vault PDA and write the 32-byte address into `outKeyPtr`, returning `bump`. -/
@[noinline] def deriveCanonicalVaultAddress
    (multisigKeyPtr progIdPtr outKeyPtr : Ptr) (vaultIndex : UInt8) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 152
  rawStoreU64 buf tagMultisig
  rawStoreU32 (buf + 8)  tagVault0
  rawStoreU8  (buf + 12) tagVault1
  rawStoreU8  (buf + 13) vaultIndex
  writePdaMarker (buf + 15)
  let slices := buf + 40
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 5
  writeShaSlice slices 3 (buf + 13) 1
  writeShaSlice slices 4 (buf + 14) 1
  writeShaSlice slices 5 progIdPtr 32
  writeShaSlice slices 6 (buf + 15) 21
  findCanonicalBumpLoop slices 7 (buf + 14) outKeyPtr 255

end LeanMultisig.Wire.Seeds
