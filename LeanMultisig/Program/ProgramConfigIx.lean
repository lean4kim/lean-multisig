/-
  LeanMultisig.Program.ProgramConfigIx
  Extension handlers for Squads v4 `ProgramConfig` management:
  - `program_config_init`
  - `program_config_set_authority`
  - `program_config_set_multisig_creation_fee`
  - `program_config_set_treasury`
-/
import LeanSVM
import LeanMultisig.Wire.Discriminators
import LeanMultisig.Wire.Errors
import LeanMultisig.Wire.Seeds
import LeanMultisig.Wire.Borsh
import LeanMultisig.Program.Accounts
import LeanMultisig.Program.Helpers

namespace LeanMultisig.Program.ProgramConfigIx

open LeanSVM
open LeanMultisig.Wire
open LeanMultisig.Program.Accounts
open LeanMultisig.Program.Helpers

/-- `"program_config"` (14 bytes LE): `8 + 4 + 2`. -/
abbrev tagProgramConfig0 : UInt64 := 0x5f6d6172676f7270
abbrev tagProgramConfig1 : UInt32 := 0x666e6f63
abbrev tagProgramConfig2 : UInt16 := 0x6769

abbrev offAuth     : UInt64 := 8
abbrev offFee      : UInt64 := 40
abbrev offTreasury : UInt64 := 48
abbrev spaceSize   : UInt64 := 144

private def findPcBumpLoop (expectedKeyPtr progIdPtr buf : Ptr) (b : UInt8) : SolanaM UInt8 := do
  rawStoreU8 (buf + 22) b
  let outPtr := buf + 48
  let slices := buf + 80
  let rc ← sha256 slices 5 outPtr
  SolanaM.require (rc == 0) Errors.invalidAccount
  let eq ← pubkeyEq expectedKeyPtr outPtr
  if eq then return b
  if h : b == 0 then SolanaM.fail Err.invalidSeeds
  else findPcBumpLoop expectedKeyPtr progIdPtr buf (b - 1)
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

@[noinline] private def findProgramConfigBump (expectedKeyPtr progIdPtr : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 160
  rawStoreU64 buf Seeds.tagMultisig
  rawStoreU64 (buf + 8) tagProgramConfig0
  rawStoreU32 (buf + 16) tagProgramConfig1
  rawStoreU16 (buf + 20) tagProgramConfig2
  Seeds.writePdaMarker (buf + 23)
  let slices := buf + 80
  Seeds.writeShaSlice slices 0 buf 8
  Seeds.writeShaSlice slices 1 (buf + 8) 14
  Seeds.writeShaSlice slices 2 (buf + 22) 1
  Seeds.writeShaSlice slices 3 progIdPtr 32
  Seeds.writeShaSlice slices 4 (buf + 23) 21
  findPcBumpLoop expectedKeyPtr progIdPtr buf 255

@[noinline] private def initProgramConfigPda
    (sysProg payer pcAcc : AccountView) (progId : Ptr) (pcBump : UInt8) : SolanaM Unit := do
  let sbuf ← stackAlloc 64
  let tagBuf ← stackAlloc 24
  rawStoreU64 tagBuf Seeds.tagMultisig
  rawStoreU64 (tagBuf + 8) tagProgramConfig0
  rawStoreU32 (tagBuf + 16) tagProgramConfig1
  rawStoreU16 (tagBuf + 20) tagProgramConfig2
  rawStoreU8  (tagBuf + 22) pcBump
  let signersArr ← writePdaSigner3 sbuf tagBuf 8 (tagBuf + 8) 14 (tagBuf + 22) 1
  allocateAndAssignPda sysProg payer pcAcc progId spaceSize signersArr

@[noinline] private def requireValidProgramConfig (pcAcc : AccountView) (progId : Ptr) : SolanaM Unit := do
  let owned ← pubkeyEq (AccountView.ownerPtr pcAcc) progId
  SolanaM.require owned Errors.illegalAccountOwner
  let dlen ← AccountView.dataLen pcAcc
  SolanaM.require (dlen ≥ spaceSize) Err.invalidAccountData
  let disc ← AccountView.readDataU64 pcAcc 0
  SolanaM.require (disc == Discriminators.accProgramConfig) Err.invalidAccountData
  let _ ← findProgramConfigBump (AccountView.keyPtr pcAcc) progId

/-- `program_config_init`
    Accounts: `program_config` (writable PDA), `initializer` (signer, writable), `system_program`
    Args: `authority: Pubkey`, `multisig_creation_fee: u64`, `treasury: Pubkey`
-/
@[noinline] def programConfigInit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let pcAcc := a0
  let initializer ← AccountView.nextCursor pcAcc
  let sysProg ← AccountView.nextCursor initializer
  AccountView.requireNonDup pcAcc
  AccountView.requireWritable pcAcc
  AccountView.requireSigner initializer
  AccountView.requireWritable initializer

  let curLen ← AccountView.dataLen pcAcc
  SolanaM.require (curLen == 0) Err.accountAlreadyInitialized

  let (authPtr, off1) ← Borsh.readPubkeyPtr ixPtr ixLen 8
  let (fee, off2) ← Borsh.readU64 ixPtr ixLen off1
  let (treasuryPtr, _) ← Borsh.readPubkeyPtr ixPtr ixLen off2
  let authZero ← isZero32 authPtr
  SolanaM.require (!authZero) Errors.invalidAccount
  let tresZero ← isZero32 treasuryPtr
  SolanaM.require (!tresZero) Errors.invalidAccount

  let pcBump ← findProgramConfigBump (AccountView.keyPtr pcAcc) progId
  initProgramConfigPda sysProg initializer pcAcc progId pcBump

  let pcPtr := AccountView.dataPtr pcAcc
  zeroBytes pcPtr spaceSize 0
  rawStoreU64 pcPtr Discriminators.accProgramConfig
  pubkeyCopy (pcPtr + offAuth) authPtr
  rawStoreU64 (pcPtr + offFee) fee
  pubkeyCopy (pcPtr + offTreasury) treasuryPtr

/-- `program_config_set_authority`
    Accounts: `program_config` (writable), `authority` (signer)
    Args: `new_authority: Pubkey`
-/
@[noinline] def programConfigSetAuthority (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let pcAcc := a0
  let authority ← AccountView.nextCursor pcAcc
  AccountView.requireNonDup pcAcc
  AccountView.requireWritable pcAcc
  AccountView.requireSigner authority
  requireValidProgramConfig pcAcc progId

  let pcPtr := AccountView.dataPtr pcAcc
  let eq ← pubkeyEq (pcPtr + offAuth) (AccountView.keyPtr authority)
  SolanaM.require eq Errors.unauthorized

  let (newAuthPtr, _) ← Borsh.readPubkeyPtr ixPtr ixLen 8
  let isZ ← isZero32 newAuthPtr
  SolanaM.require (!isZ) Errors.invalidAccount
  pubkeyCopy (pcPtr + offAuth) newAuthPtr

/-- `program_config_set_multisig_creation_fee`
    Accounts: `program_config` (writable), `authority` (signer)
    Args: `new_multisig_creation_fee: u64`
-/
@[noinline] def programConfigSetCreationFee (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let pcAcc := a0
  let authority ← AccountView.nextCursor pcAcc
  AccountView.requireNonDup pcAcc
  AccountView.requireWritable pcAcc
  AccountView.requireSigner authority
  requireValidProgramConfig pcAcc progId

  let pcPtr := AccountView.dataPtr pcAcc
  let eq ← pubkeyEq (pcPtr + offAuth) (AccountView.keyPtr authority)
  SolanaM.require eq Errors.unauthorized

  let (newFee, _) ← Borsh.readU64 ixPtr ixLen 8
  rawStoreU64 (pcPtr + offFee) newFee

/-- `program_config_set_treasury`
    Accounts: `program_config` (writable), `authority` (signer)
    Args: `new_treasury: Pubkey`
-/
@[noinline] def programConfigSetTreasury (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let pcAcc := a0
  let authority ← AccountView.nextCursor pcAcc
  AccountView.requireNonDup pcAcc
  AccountView.requireWritable pcAcc
  AccountView.requireSigner authority
  requireValidProgramConfig pcAcc progId

  let pcPtr := AccountView.dataPtr pcAcc
  let eq ← pubkeyEq (pcPtr + offAuth) (AccountView.keyPtr authority)
  SolanaM.require eq Errors.unauthorized

  let (newTresPtr, _) ← Borsh.readPubkeyPtr ixPtr ixLen 8
  let isZ ← isZero32 newTresPtr
  SolanaM.require (!isZ) Errors.invalidAccount
  pubkeyCopy (pcPtr + offTreasury) newTresPtr

end LeanMultisig.Program.ProgramConfigIx
