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
example : AletheiaSpec.AllTimeInductionProp :=
  all_time_induction

example : AletheiaSpec.CalibrationControlsProp :=
  calibration_controls

example : AletheiaSpec.HiddenBitAllTimeProp :=
  hidden_bit_11_all_time

example : AletheiaSpec.SeparatingPairAndImpossibilityProp :=
  separating_pair_and_shorter_impossibility

example : AletheiaSpec.NonVacuityControlProp :=
  non_vacuity_control

example : AletheiaSpec.LagrangeEquilateralBalanceProp :=
  lagrange_equilateral_balance

open Lean Elab Command in
run_cmd do
  let required : Array Name := #[
    `all_time_induction,
    `calibration_controls,
    `hidden_bit_11_all_time,
    `separating_pair_and_shorter_impossibility,
    `non_vacuity_control,
    `lagrange_equilateral_balance
  ]
  for name in required do
    let _ ← getConstInfo name
  let zeroAxiomTargets : Array Name := #[
    `all_time_induction,
    `calibration_controls,
    `hidden_bit_11_all_time,
    `separating_pair_and_shorter_impossibility,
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
  for name in zeroAxiomTargets do
    let axs ← collectAxioms name
    logInfo m!"HEADLINE_AXIOMS {name}: {axs}"
  logInfo m!"PASS: {thmCount} project theorem(s) and {defCount} definition(s) use only propext, Classical.choice, Quot.sound"
