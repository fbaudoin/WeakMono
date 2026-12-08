import WeakMono
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean`. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut checked : Nat := 0
  for (decl, _) in env.constants do
    if (`WeakMono).isPrefixOf decl || (`_private.WeakMono).isPrefixOf decl then
      checked := checked + 1
      for axiomName in (← collectAxioms decl) do
        unless allowed.contains axiomName do
          throwError "{decl} depends on the unexpected axiom {axiomName}"
  if checked == 0 then
    throwError "The WeakMono import exposed no declarations"
  logInfo m!"Checked {checked} WeakMono declarations for additional axioms."
