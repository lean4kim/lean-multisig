/-
  LeanMultisig.Wire.Discriminators
  Exact Anchor 8-byte little-endian discriminators (`sha256(prefix ++ ":" ++ name)[0..8]`)
  matching `Squads-Protocol/v4`.
-/
namespace LeanMultisig.Wire.Discriminators

/-! ### Account Discriminators (`account:<Name>`) -/

abbrev accMultisig          : UInt64 := 0xec4fa144ba7974e0
abbrev accProposal          : UInt64 := 0x21358874bbbd5e1a
abbrev accConfigTransaction : UInt64 := 0x708b8b712304085e
abbrev accVaultTransaction       : UInt64 := 0xcfa20e5164a2faa8
abbrev accProgramConfig          : UInt64 := 0x3f8c9590e75ad2c4
abbrev accBatch                  : UInt64 := 0x2c8958162c46c29c
abbrev accVaultBatchTransaction  : UInt64 := 0x07fc130c242e79c4
abbrev accSpendingLimit          : UInt64 := 0x98dec3daa01bc90a
abbrev accTransactionBuffer      : UInt64 := 0x606ee15ddb23245a

/-! ### Instruction Discriminators (`global:<ix_name>`) -/

abbrev ixMultisigCreateV2               : UInt64 := 0xe98bf5285dc7dd32
abbrev ixProposalCreate                 : UInt64 := 0x9f4f6c1ee0493cdc
abbrev ixProposalActivate               : UInt64 := 0x6a331b9af85c220b
abbrev ixProposalApprove                : UInt64 := 0xf82ad8bc88a42590
abbrev ixProposalReject                 : UInt64 := 0x87f66ae69c863ef3
abbrev ixProposalCancel                 : UInt64 := 0xcb54a326ed7f2a1b
abbrev ixProposalCancelV2               : UInt64 := 0xf7108bdc3dc229cd
abbrev ixConfigTransactionCreate        : UInt64 := 0x27514b89e457ec9b
abbrev ixConfigTransactionExecute       : UInt64 := 0x28248cfcbdf49272
abbrev ixVaultTransactionCreate         : UInt64 := 0xd3dae2d0a84efa30
abbrev ixVaultTransactionExecute        : UInt64 := 0xab19a49957a108c2
abbrev ixConfigTransactionAccountsClose : UInt64 := 0xbabb70973554cb50
abbrev ixVaultTransactionAccountsClose  : UInt64 := 0xa5aa2302b0bb47c4
abbrev ixMultisigAddMember              : UInt64 := 0x08d6e5b86cd7db01
abbrev ixMultisigRemoveMember           : UInt64 := 0x48da91b6d2b175d9
abbrev ixMultisigSetTimeLock            : UInt64 := 0x489bfed44d799a94
abbrev ixMultisigChangeThreshold        : UInt64 := 0xb53e5ca97e0f2a8d
abbrev ixMultisigSetConfigAuthority     : UInt64 := 0xe8c1a95c8fc75d8f
abbrev ixMultisigSetRentCollector       : UInt64 := 0x4a9c46d23941cc30
abbrev ixProgramConfigInit              : UInt64 := 0xd8757ccdc3c6bcb8
abbrev ixProgramConfigSetAuthority      : UInt64 := 0x4bd88f20b524f2ee
abbrev ixProgramConfigSetCreationFee    : UInt64 := 0x0d99d79a3ff9a065
abbrev ixProgramConfigSetTreasury       : UInt64 := 0x6ba2bc9075f32e6f
abbrev ixBatchCreate                    : UInt64 := 0xf814b937118d8ec2
abbrev ixBatchAddTransaction            : UInt64 := 0x4c36464512e06459
abbrev ixBatchExecuteTransaction        : UInt64 := 0xb4ea7f1598b32cac
abbrev ixBatchAccountsClose             : UInt64 := 0xff0b6682af07c4da
abbrev ixVaultBatchTxAccountClose       : UInt64 := 0xf76144816a131286
abbrev ixMultisigAddSpendingLimit       : UInt64 := 0x7359c5562a9ff20b
abbrev ixMultisigRemoveSpendingLimit    : UInt64 := 0x71b2047b6f88c6e4
abbrev ixSpendingLimitUse               : UInt64 := 0x869b14c17f823910
abbrev ixTransactionBufferCreate        : UInt64 := 0x591d3f256c71c9f5
abbrev ixTransactionBufferExtend        : UInt64 := 0x92f5ee0538439de6
abbrev ixTransactionBufferClose         : UInt64 := 0x66b21888e4d0b611
abbrev ixVaultTxCreateFromBuffer        : UInt64 := 0xe730f657449536de

end LeanMultisig.Wire.Discriminators
