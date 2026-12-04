/-
  LeanMultisig.Effects.Close
  Shared account-closing effect:
  - Requires distinct writable source and destination accounts
  - Transfers all lamports safely via checked addition
  - Zeros all account data bytes, resets data length to 0, and reassigns owner to System Program
-/
import LeanSVM
import LeanMultisig.Wire.Errors
import LeanMultisig.Program.Helpers

namespace LeanMultisig.Effects.Close

open LeanSVM
open LeanMultisig.Wire
open LeanMultisig.Program.Helpers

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

end LeanMultisig.Effects.Close
