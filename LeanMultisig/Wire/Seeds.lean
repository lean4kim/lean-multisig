/-
  LeanMultisig.Wire.Seeds
  Exact Squads v4 PDA seed constants and zero-heap native PDA verification/derivation
  via `sol_create_program_address` and `sol_try_find_program_address`.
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

/-- Write a `(ptr, len)` `SolBytes` slice entry at `arrPtr + idx * 16`. -/
@[inline] def writeShaSlice (arrPtr : Ptr) (idx : UInt64) (sPtr sLen : UInt64) : SolanaM Unit := do
  let off := idx * 16
  rawStoreU64 (arrPtr + off) sPtr
  rawStoreU64 (arrPtr + off + 8) sLen

/-- Derive canonical PDA into `outPtr` via `sol_try_find_program_address` and return bump. -/
@[inline] def findCanonicalBump
    (slices : Ptr) (numBaseSeeds : UInt64) (progIdPtr outPtr bumpPtr : Ptr) : SolanaM UInt8 := do
  let rc ← tryFindProgramAddress slices numBaseSeeds progIdPtr outPtr bumpPtr
  SolanaM.require (rc == 0) Err.invalidSeeds
  rawLoadU8 bumpPtr

/-- Derive canonical PDA via `sol_try_find_program_address`, check `expectedKeyPtr` matches, and return bump. -/
@[inline] def verifyCanonicalBump
    (slices : Ptr) (numBaseSeeds : UInt64) (progIdPtr outPtr bumpPtr expectedKeyPtr : Ptr) : SolanaM UInt8 := do
  let b ← findCanonicalBump slices numBaseSeeds progIdPtr outPtr bumpPtr
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds
  return b

/-- Verify Multisig PDA: `["multisig", "multisig", create_key, bump]`. -/
@[noinline] def verifyMultisigPda
    (expectedKeyPtr createKeyPtr progIdPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 160
  -- [0..8]: "multisig", [8]: bump, [32..64]: outPtr, [64..128]: 4 seed slices
  rawStoreU64 buf tagMultisig
  rawStoreU8 (buf + 8) bump
  let outPtr := buf + 32
  let slices := buf + 64
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 buf 8
  writeShaSlice slices 2 createKeyPtr 32
  writeShaSlice slices 3 (buf + 8) 1
  let rc ← createProgramAddress slices 4 progIdPtr outPtr
  SolanaM.require (rc == 0) Err.invalidSeeds
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds

/-- Verify Proposal PDA: `["multisig", multisig_key, "transaction", tx_index_le, "proposal", bump]`. -/
@[noinline] def verifyProposalPda
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (txIndex : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← rawStackAlloc 224
  -- [0..8]: "multisig", [8..19]: "transaction", [19..27]: "proposal", [27..35]: txIndex, [35]: bump
  rawStoreU64 buf tagMultisig
  rawStoreU64 (buf + 8)  tagTx0
  rawStoreU16 (buf + 16) tagTx1
  rawStoreU8  (buf + 18) tagTx2
  rawStoreU64 (buf + 19) tagProposal
  rawStoreU64 (buf + 27) txIndex
  rawStoreU8  (buf + 35) bump
  let outPtr := buf + 64
  let slices := buf + 96
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 27) 8
  writeShaSlice slices 4 (buf + 19) 8
  writeShaSlice slices 5 (buf + 35) 1
  let rc ← createProgramAddress slices 6 progIdPtr outPtr
  SolanaM.require (rc == 0) Err.invalidSeeds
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
  let outPtr := buf + 56
  let slices := buf + 88
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 19) 8
  writeShaSlice slices 4 (buf + 27) 1
  let rc ← createProgramAddress slices 5 progIdPtr outPtr
  SolanaM.require (rc == 0) Err.invalidSeeds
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
  let outPtr := buf + 40
  let slices := buf + 72
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 5
  writeShaSlice slices 3 (buf + 13) 1
  writeShaSlice slices 4 (buf + 14) 1
  let rc ← createProgramAddress slices 5 progIdPtr outPtr
  SolanaM.require (rc == 0) Err.invalidSeeds
  let eq ← pubkeyEq expectedKeyPtr outPtr
  SolanaM.require eq Err.invalidSeeds

/-- Derive canonical Multisig PDA `["multisig", "multisig", create_key, bump]` for signed PDA creation. -/
@[noinline] def findCanonicalMultisigBump
    (expectedKeyPtr createKeyPtr progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 160
  rawStoreU64 buf tagMultisig
  let outPtr := buf + 32
  let slices := buf + 64
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 buf 8
  writeShaSlice slices 2 createKeyPtr 32
  verifyCanonicalBump slices 3 progIdPtr outPtr (buf + 8) expectedKeyPtr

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
  let outPtr := buf + 64
  let slices := buf + 96
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 27) 8
  writeShaSlice slices 4 (buf + 19) 8
  verifyCanonicalBump slices 5 progIdPtr outPtr (buf + 35) expectedKeyPtr

/-- Derive canonical Proposal PDA for signed PDA creation (`proposal_create`). -/
@[noinline] def findCanonicalProposalBumpForCreate
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (txIndex : UInt64) : SolanaM UInt8 :=
  findCanonicalProposalBump expectedKeyPtr multisigKeyPtr progIdPtr txIndex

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
  let outPtr := buf + 56
  let slices := buf + 88
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 11
  writeShaSlice slices 3 (buf + 19) 8
  verifyCanonicalBump slices 4 progIdPtr outPtr (buf + 27) expectedKeyPtr

/-- Derive canonical Vault PDA `["multisig", multisig_key, "vault", vault_index_u8, bump]`
    and require `expectedKeyPtr` matches. -/
@[noinline] def findCanonicalVaultBump
    (expectedKeyPtr multisigKeyPtr progIdPtr : Ptr) (vaultIndex : UInt8) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 184
  rawStoreU64 buf tagMultisig
  rawStoreU32 (buf + 8)  tagVault0
  rawStoreU8  (buf + 12) tagVault1
  rawStoreU8  (buf + 13) vaultIndex
  let outPtr := buf + 40
  let slices := buf + 72
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 5
  writeShaSlice slices 3 (buf + 13) 1
  verifyCanonicalBump slices 4 progIdPtr outPtr (buf + 14) expectedKeyPtr

/-- Derive canonical Vault PDA bump (without an expected key, e.g. at `vaultTransactionCreate`). -/
@[noinline] def deriveCanonicalVaultBump
    (multisigKeyPtr progIdPtr : Ptr) (vaultIndex : UInt8) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 184
  rawStoreU64 buf tagMultisig
  rawStoreU32 (buf + 8)  tagVault0
  rawStoreU8  (buf + 12) tagVault1
  rawStoreU8  (buf + 13) vaultIndex
  let outPtr := buf + 40
  let slices := buf + 72
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 5
  writeShaSlice slices 3 (buf + 13) 1
  findCanonicalBump slices 4 progIdPtr outPtr (buf + 14)

/-- Derive canonical Vault PDA and write the 32-byte address into `outKeyPtr`, returning `bump`. -/
@[noinline] def deriveCanonicalVaultAddress
    (multisigKeyPtr progIdPtr outKeyPtr : Ptr) (vaultIndex : UInt8) : SolanaM UInt8 := do
  let buf ← rawStackAlloc 152
  rawStoreU64 buf tagMultisig
  rawStoreU32 (buf + 8)  tagVault0
  rawStoreU8  (buf + 12) tagVault1
  rawStoreU8  (buf + 13) vaultIndex
  let slices := buf + 40
  writeShaSlice slices 0 buf 8
  writeShaSlice slices 1 multisigKeyPtr 32
  writeShaSlice slices 2 (buf + 8) 5
  writeShaSlice slices 3 (buf + 13) 1
  findCanonicalBump slices 4 progIdPtr outKeyPtr (buf + 14)

end LeanMultisig.Wire.Seeds
