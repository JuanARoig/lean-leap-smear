import Lean
import LeapSmear

open Lean

-- Audit every theorem declared in our library, including generated lemmas.
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `LeapSmear
    | throwError "LeapSmear is missing"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for c in env.header.moduleData[idx.toNat]!.constants do
    if c.isTheorem || c.isAxiom then
      let deps ← collectAxioms c.name
      for ax in deps do
        unless allowed.contains ax do
          throwError "{c.name} depends on forbidden axiom {ax}"
      checked := checked + 1
  if checked == 0 then throwError "No theorems found"
  logInfo m!"Checked the axiom dependencies of {checked} declarations in LeapSmear."

#print axioms LeapSmear.unsmear_smear
#print axioms LeapSmear.smear_rate_bound
#print axioms LeapSmear.strictly_increasing
#print axioms LeapSmear.rate_lower_bound
#print axioms LeapSmear.optimal_unique
#print axioms LeapSmear.sharp_offset
#print axioms LeapSmear.no_tick_inverse
