/-
  LeanMultisig.Wire.Errors
  Exact Anchor `MultisigError` codes (6000 + enum index) matching `Squads-Protocol/v4/errors.rs`.
-/
import LeanSVM

namespace LeanMultisig.Wire.Errors

open LeanSVM

@[inline] private def anchorErr (idx : UInt32) : UInt64 :=
  Err.custom (6000 + idx)

abbrev duplicateMember              : UInt64 := anchorErr 0   -- 6000
abbrev emptyMembers                 : UInt64 := anchorErr 1   -- 6001
abbrev tooManyMembers               : UInt64 := anchorErr 2   -- 6002
abbrev invalidThreshold             : UInt64 := anchorErr 3   -- 6003
abbrev unauthorized                 : UInt64 := anchorErr 4   -- 6004
abbrev notAMember                   : UInt64 := anchorErr 5   -- 6005
abbrev invalidTransactionMessage    : UInt64 := anchorErr 6   -- 6006
abbrev staleProposal                : UInt64 := anchorErr 7   -- 6007
abbrev invalidProposalStatus        : UInt64 := anchorErr 8   -- 6008
abbrev invalidTransactionIndex      : UInt64 := anchorErr 9   -- 6009
abbrev alreadyApproved              : UInt64 := anchorErr 10  -- 6010
abbrev alreadyRejected              : UInt64 := anchorErr 11  -- 6011
abbrev alreadyCancelled             : UInt64 := anchorErr 12  -- 6012
abbrev invalidNumberOfAccounts      : UInt64 := anchorErr 13  -- 6013
abbrev invalidAccount               : UInt64 := anchorErr 14  -- 6014
abbrev removeLastMember             : UInt64 := anchorErr 15  -- 6015
abbrev noVoters                     : UInt64 := anchorErr 16  -- 6016
abbrev noProposers                  : UInt64 := anchorErr 17  -- 6017
abbrev noExecutors                  : UInt64 := anchorErr 18  -- 6018
abbrev invalidStaleTransactionIndex : UInt64 := anchorErr 19  -- 6019
abbrev notSupportedForControlled    : UInt64 := anchorErr 20  -- 6020
abbrev timeLockNotReleased          : UInt64 := anchorErr 21  -- 6021
abbrev noActions                    : UInt64 := anchorErr 22  -- 6022
abbrev missingAccount               : UInt64 := anchorErr 23  -- 6023
abbrev invalidMint                  : UInt64 := anchorErr 24  -- 6024
abbrev invalidDestination           : UInt64 := anchorErr 25  -- 6025
abbrev spendingLimitExceeded        : UInt64 := anchorErr 26  -- 6026
abbrev decimalsMismatch             : UInt64 := anchorErr 27  -- 6027
abbrev unknownPermission            : UInt64 := anchorErr 28  -- 6028
abbrev protectedAccount             : UInt64 := anchorErr 29  -- 6029
abbrev timeLockExceedsMaxAllowed    : UInt64 := anchorErr 30  -- 6030
abbrev illegalAccountOwner          : UInt64 := anchorErr 31  -- 6031
abbrev rentReclamationDisabled      : UInt64 := anchorErr 32  -- 6032
abbrev invalidRentCollector         : UInt64 := anchorErr 33  -- 6033
abbrev proposalForAnotherMultisig   : UInt64 := anchorErr 34  -- 6034
abbrev transactionForAnotherMultisig: UInt64 := anchorErr 35  -- 6035
abbrev transactionNotMatchingProposal : UInt64 := anchorErr 36 -- 6036
abbrev transactionNotLastInBatch    : UInt64 := anchorErr 37  -- 6037
abbrev batchNotEmpty                : UInt64 := anchorErr 38  -- 6038
abbrev spendingLimitInvalidAmount   : UInt64 := anchorErr 39  -- 6039
abbrev invalidInstructionArgs       : UInt64 := anchorErr 40  -- 6040
abbrev finalBufferHashMismatch      : UInt64 := anchorErr 41  -- 6041
abbrev finalBufferSizeExceeded      : UInt64 := anchorErr 42  -- 6042
abbrev finalBufferSizeMismatch      : UInt64 := anchorErr 43  -- 6043
abbrev multisigCreateDeprecated     : UInt64 := anchorErr 44  -- 6044

end LeanMultisig.Wire.Errors
