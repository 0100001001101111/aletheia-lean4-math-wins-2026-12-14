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
example : AletheiaSpec.CalibrationOld55LowerProp :=
  calibration_old_55_lower

example : AletheiaSpec.SpectralBridge5DProp :=
  spectral_bridge_5d

example : AletheiaSpec.FiveFiveGlobalLowerBoundProp :=
  five_five_global_lower_bound

example : AletheiaSpec.FiveFiveSharperWitnessAndQuarticProp :=
  five_five_sharper_witness_and_quartic

example : AletheiaSpec.SixDRicciBridgeProp :=
  six_d_ricci_bridge

example : AletheiaSpec.SixDFiveExactClosureProp :=
  six_d_five_exact_closure

example : AletheiaSpec.SixDSixExactClosureProp :=
  six_d_six_exact_closure

example : AletheiaSpec.SixDFourExactClosureProp :=
  six_d_four_exact_closure

example : AletheiaSpec.NonVacuityAndImpostorControlProp :=
  non_vacuity_and_impostor_control

example : AletheiaSpec.LagrangeEquilateralBalanceProp :=
  lagrange_equilateral_balance

open Lean Elab Command in
run_cmd do
  let required : Array Name := #[
    `calibration_old_55_lower,
    `spectral_bridge_5d,
    `five_five_global_lower_bound,
    `five_five_sharper_witness_and_quartic,
    `six_d_ricci_bridge,
    `six_d_five_exact_closure,
    `six_d_six_exact_closure,
    `six_d_four_exact_closure,
    `non_vacuity_and_impostor_control,
    `lagrange_equilateral_balance
  ]
  for name in required do
    let _ ← getConstInfo name
  let headlineTargets : Array Name := #[
    `calibration_old_55_lower,
    `spectral_bridge_5d,
    `five_five_global_lower_bound,
    `five_five_sharper_witness_and_quartic,
    `six_d_ricci_bridge,
    `six_d_five_exact_closure,
    `six_d_six_exact_closure,
    `six_d_four_exact_closure,
    `non_vacuity_and_impostor_control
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
