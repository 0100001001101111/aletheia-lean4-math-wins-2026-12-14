import Spec

/-! Calibration fixture for Basanos Lean 4.36.0 Strict Math Referee (`Warmup.lean`). -/

theorem lagrange_equilateral_balance : AletheiaSpec.LagrangeEquilateralBalanceProp := by
  intro m1 m2 m3 x1 x2 x3
  grind
