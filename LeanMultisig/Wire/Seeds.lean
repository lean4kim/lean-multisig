/-
  LeanMultisig.Wire.Seeds
  Exact Squads v4 PDA seed constants and zero-heap SHA-256 PDA verification.
-/
import LeanSVM
import LeanMultisig.Wire.Errors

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
  let buf ← rawStackAlloc 208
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
  let buf ← rawStackAlloc 192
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
  let buf ← rawStackAlloc 176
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

end LeanMultisig.Wire.Seeds
