import Spec
import Warmup
import Conjectures
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.PrivateName

/-!
Basanos Lean 4.36.0 Strict Math Referee — Kernel Statement-Faithfulness & Axiom Audit.
Locked pre-proof in `TARGET_LOCK.json` for Pilot 5 (`PILOT5-BORN-CRUCIBLE-LEAN`).
-/

-- Exact kernel typecheck against locked `Spec.lean`:
example : AletheiaSpec.UnrestrictedBornUniquenessProp :=
  unrestricted_born_uniqueness

example : AletheiaSpec.BornFlagConservationIffOrthogonalProp :=
  born_flag_conservation_iff_orthogonal

example : AletheiaSpec.NonmixingK1TotalBlindnessProp :=
  nonmixing_k1_total_blindness

example : AletheiaSpec.FourSquaresMod8Pow2InvariantProp :=
  four_squares_mod8_pow2_invariant

example : AletheiaSpec.FiniteTernaryOrthogonalityClassificationProp :=
  finite_ternary_orthogonality_classification

example : AletheiaSpec.K3BornRuleUniquenessAll8Prop :=
  k3_born_rule_uniqueness_all_8

example : AletheiaSpec.K2AndK4LockingAndMaskedBreakProp :=
  k2_and_k4_locking_and_masked_break

example : AletheiaSpec.NonVacuityAndImpostorControlsProp :=
  non_vacuity_and_impostor_controls

open Lean Elab Command in
run_cmd do
  let required : Array Name := #[
    `warmup_born_smoke,
    `unrestricted_born_uniqueness,
    `born_flag_conservation_iff_orthogonal,
    `nonmixing_k1_total_blindness,
    `four_squares_mod8_pow2_invariant,
    `finite_ternary_orthogonality_classification,
    `k3_born_rule_uniqueness_all_8,
    `k2_and_k4_locking_and_masked_break,
    `non_vacuity_and_impostor_controls
  ]
  for name in required do
    let _ ← getConstInfo name
  let headlineTargets : Array Name := #[
    `unrestricted_born_uniqueness,
    `born_flag_conservation_iff_orthogonal,
    `nonmixing_k1_total_blindness,
    `four_squares_mod8_pow2_invariant,
    `finite_ternary_orthogonality_classification,
    `k3_born_rule_uniqueness_all_8,
    `k2_and_k4_locking_and_masked_break,
    `non_vacuity_and_impostor_controls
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
