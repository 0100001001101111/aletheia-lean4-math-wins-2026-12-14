/-!
Locked specification for `Pilot3_ArithmeticTensor_I6_Rigidity` (`PILOT3-ARITHMETIC-TENSOR-I6`),
matched 1:1 to `SOURCE.tex`.
Standalone Lean 4.36.0 core only (zero Mathlib, zero custom axioms).
-/

namespace AletheiaSpec

/-- Integer matrix of shape `n × m`. -/
abbrev Mat (n m : Nat) : Type := Fin n → Fin m → Int

/-- Finite integer sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Standard integer matrix multiplication `(A * B)_{i,j} = ∑_k A_{i,k} B_{k,j}`. -/
def matMul {n k m : Nat} (A : Mat n k) (B : Mat k m) : Mat n m :=
  fun i j => sumFin k (fun t => A i t * B t j)

/-- `n × n` integer identity matrix. -/
def matId (n : Nat) : Mat n n :=
  fun i j => if i.val = j.val then 1 else 0

/-- Squared Frobenius norm `∑_i ∑_j A_{i,j}^2`. -/
def frobSq {n m : Nat} (A : Mat n m) : Int :=
  sumFin n (fun i => sumFin m (fun j => A i j * A i j))

/-- Theorem 1: All-`L` (`L ≥ 2`) two-block rank-2 baseline on `I_6` attaining `4 L^2 + 2`. -/
def TwoBlockBaselineProp : Prop :=
  ∀ (L : Int), L ≥ 2 →
    ∃ (U : Mat 6 2) (V : Mat 2 6) (Ptilde e : Mat 6 6),
      (∀ (i j : Fin 6), L * L * matId 6 i j = matMul U V i j + L * L * L * Ptilde i j + e i j) ∧
      (∀ (i j : Fin 6), -L ≤ e i j ∧ e i j ≤ L) ∧
      frobSq e = 4 * L * L + 2

/-- Theorem 2: Exact `I_7` cleared-denominator obstruction for all `L ≥ 11` and any rational rank-≤2 matrix. -/
def I7ObstructionProp : Prop :=
  ∀ (L : Int), L ≥ 11 →
    ∀ (d : Int) (U : Mat 7 2) (V : Mat 2 7) (B Ptilde e : Mat 7 7),
      d ≠ 0 →
      (∀ (i j : Fin 7), d * B i j = matMul U V i j) →
      (∀ (i j : Fin 7), L * L * matId 7 i j = B i j + L * L * L * Ptilde i j + e i j) →
      (∀ (i j : Fin 7), -L ≤ e i j ∧ e i j ≤ L) →
      False

/-- Theorem 3: Global optimality of `4 L^2 + 2` on `I_6` for ALL integers `L ≥ 15`
    and ALL rational rank-≤2 decompositions (even without assuming `|e_{ij}| ≤ L`). -/
def I6GlobalOptimalityProp : Prop :=
  ∀ (L : Int), L ≥ 15 →
    ∀ (d : Int) (U : Mat 6 2) (V : Mat 2 6) (B Ptilde e : Mat 6 6),
      d ≠ 0 →
      (∀ (i j : Fin 6), d * B i j = matMul U V i j) →
      (∀ (i j : Fin 6), L * L * matId 6 i j = B i j + L * L * L * Ptilde i j + e i j) →
      frobSq e ≥ 4 * L * L + 2

/-- Theorem 4: Direct corollary for Codex Arena #4 (`L = 2^s`, `s ≥ 4`, integer factors `U, V`, `|e_{ij}| ≤ L`). -/
def I6Pow2CorollaryProp : Prop :=
  ∀ (s : Nat), s ≥ 4 →
    let L : Int := Int.ofNat (2 ^ s)
    ∀ (U : Mat 6 2) (V : Mat 2 6) (Ptilde e : Mat 6 6),
      (∀ (i j : Fin 6), L * L * matId 6 i j = matMul U V i j + L * L * L * Ptilde i j + e i j) →
      (∀ (i j : Fin 6), -L ≤ e i j ∧ e i j ≤ L) →
      frobSq e ≥ 4 * L * L + 2

/-- Theorem 5: Exact structural rigidity of every equality case (`frobSq e = 4 L^2 + 2`) for all `L ≥ 15`. -/
def I6ExactRigidityProp : Prop :=
  ∀ (L : Int), L ≥ 15 →
    ∀ (d : Int) (U : Mat 6 2) (V : Mat 2 6) (B Ptilde e : Mat 6 6),
      d ≠ 0 →
      (∀ (i j : Fin 6), d * B i j = matMul U V i j) →
      (∀ (i j : Fin 6), L * L * matId 6 i j = B i j + L * L * L * Ptilde i j + e i j) →
      frobSq e = 4 * L * L + 2 →
      ∃ (Z : Mat 6 6),
        frobSq Z = 4 ∧
        frobSq (matMul Z Z) = 2 ∧
        (∀ (i j : Fin 6), e i j = L * Z i j - matMul Z Z i j)

/-- Non-vacuity and exact tightness witness at `L = 16` (`4 * 16^2 + 2 = 1026`). -/
def NonVacuityControlProp : Prop :=
  ∃ (U : Mat 6 2) (V : Mat 2 6) (Ptilde e : Mat 6 6),
    (∀ (i j : Fin 6), 256 * matId 6 i j = matMul U V i j + 4096 * Ptilde i j + e i j) ∧
    (∀ (i j : Fin 6), -16 ≤ e i j ∧ e i j ≤ 16) ∧
    frobSq e = 1026

/-- Calibration fixture retained for referee regression tests (`Warmup.lean`). -/
def LagrangeEquilateralBalanceProp : Prop :=
  ∀ (m1 m2 m3 x1 x2 x3 : Int),
    m2 * (x2 - x1) + m3 * (x3 - x1) =
      (m1 * x1 + m2 * x2 + m3 * x3) - (m1 + m2 + m3) * x1

end AletheiaSpec
