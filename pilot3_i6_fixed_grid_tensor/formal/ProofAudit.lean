import Spec
import Warmup
import Conjectures
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.PrivateName

/-!
Basanos Lean 4.36.0 Strict Math Referee — Kernel Statement-Faithfulness & Axiom Audit.
Locked pre-proof in `TARGET_LOCK.json`.
-/

-- Exact kernel typecheck against locked `Spec.lean`:
example : AletheiaSpec.TwoBlockBaselineProp :=
  two_block_baseline

example : AletheiaSpec.I7ObstructionProp :=
  i7_obstruction

example : AletheiaSpec.I6GlobalOptimalityProp :=
  i6_global_optimality

example : AletheiaSpec.I6Pow2CorollaryProp :=
  i6_pow2_corollary

example : AletheiaSpec.I6ExactRigidityProp :=
  i6_exact_rigidity

example : AletheiaSpec.NonVacuityControlProp :=
  non_vacuity_control

example : AletheiaSpec.LagrangeEquilateralBalanceProp :=
  lagrange_equilateral_balance

open Lean Elab Command in
run_cmd do
  let required : Array Name := #[
    `two_block_baseline,
    `i7_obstruction,
    `i6_global_optimality,
    `i6_pow2_corollary,
    `i6_exact_rigidity,
    `non_vacuity_control,
    `lagrange_equilateral_balance
  ]
  for name in required do
    let _ ← getConstInfo name
  let headlineTargets : Array Name := #[
    `two_block_baseline,
    `i7_obstruction,
    `i6_global_optimality,
    `i6_pow2_corollary,
    `i6_exact_rigidity,
    `non_vacuity_control
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut thmCount : Nat := 0
  let mut defCount : Nat := 0
  for (name, info) in env.constants.toList do
    let inProject := match env.getModuleIdxFor? name |>.bind (env.header.modules[·]?) with
      | some mod =>
        let modStr := mod.module.toString
        modStr == "Warmup" ||
          modStr == "Conjectures" ||
          modStr.startsWith "Conjectures."
      | none => false
    if inProject then
      match info with
      | .axiomInfo _ =>
        unless allowed.contains name do
          throwError "Unapproved project axiom: {name}"
      | .thmInfo _ =>
        thmCount := thmCount + 1
        for axiomName in ← collectAxioms name do
          unless allowed.contains axiomName do
            throwError "Unapproved axiom {axiomName} in theorem {name}"
      | .defnInfo _ =>
        if !name.isInternal && !isAuxRecursor env name then
          defCount := defCount + 1
          for axiomName in ← collectAxioms name do
            unless allowed.contains axiomName do
              throwError "Unapproved axiom {axiomName} in definition {name}"
      | _ => pure ()
  for name in headlineTargets do
    let axs ← collectAxioms name
    logInfo m!"HEADLINE_AXIOMS {name}: {axs}"
  logInfo m!"PASS: {thmCount} project theorem(s) and {defCount} definition(s) use only propext, Classical.choice, Quot.sound"
