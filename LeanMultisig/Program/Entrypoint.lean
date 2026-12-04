/-
  LeanMultisig.Program.Entrypoint
  Phase 0 bootstrap entrypoint compiled to Solana sBPF via `lean-svm`.
-/
import LeanSVM

open LeanSVM

namespace LeanMultisig.Program

/-- Minimal Phase 0 entrypoint; dispatches Squads v4 instructions in Phase 3. -/
def entrypoint (_input : Ptr) : SolanaM Unit :=
  pure ()

/-- Phase 0 smoke theorem: bootstrap entrypoint always succeeds and leaves VM state unchanged. -/
theorem entrypoint_succeeds (input : Ptr) (s : SvmState) :
    SolanaM.runEntry (entrypoint input) s = (0, s) := by
  rfl

end LeanMultisig.Program
