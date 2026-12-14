/-!
Locked specification for `Pilot4_DimR3Minima_5_5_And_6D` (`PILOT4-DIM-R3-MINIMA-5-5`),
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

/-- Skew-symmetry predicate for a `d × d` integer matrix. -/
def isSkew {d : Nat} (B : Mat d d) : Prop :=
  ∀ i j : Fin d, B i j + B j i = 0

/-- Entry `(r, c)` of `A^T B` for `d × d` integer matrices. -/
def matMulATB {d : Nat} (A B : Mat d d) (r c : Fin d) : Int :=
  sumFin d (fun m => A m r * B m c)

/-- Trace of `A^T B`. -/
def trATB {d : Nat} (A B : Mat d d) : Int :=
  sumFin d (fun r => matMulATB A B r r)

/-- Squared Frobenius norm of `A^T B + B^T A = 2 G_{ij}`. -/
def symFrob4 {d : Nat} (A B : Mat d d) : Int :=
  sumFin d (fun r =>
    sumFin d (fun c =>
      let g := matMulATB A B r c + matMulATB A B c r
      g * g))

/-- Cleared-denominator numerator of sphere-averaged frame error `L(A_1, ..., A_k)`
    for weighted integer skew matrices `A_r = sqrt(c_r / D) * B_r` (`c_r ≥ 0`, `D > 0`):
      `L = frameErrorNum / frameErrorDen`
    where `frameErrorDen = 2 * d * (d + 2) * D^2`. -/
def frameErrorNum (d k : Nat) (D : Int) (c : Fin k → Int) (B : Fin k → Mat d d) : Int :=
  let S_int := sumFin k (fun i => c i * trATB (B i) (B i))
  let X4_int := sumFin k (fun i => sumFin k (fun j => c i * c j * symFrob4 (B i) (B j)))
  let W2_int := sumFin k (fun i => sumFin k (fun j =>
    let t := trATB (B i) (B j)
    c i * c j * t * t))
  let dI : Int := Int.ofNat d
  let kI : Int := Int.ofNat k
  2 * kI * dI * (dI + 2) * D * D - 4 * (dI + 2) * D * S_int + (X4_int + 2 * W2_int)

/-- Cleared denominator `2 * d * (d + 2) * D^2` for `frameErrorNum`. -/
def frameErrorDen (d : Nat) (D : Int) : Int :=
  let dI : Int := Int.ofNat d
  2 * dI * (dI + 2) * D * D

/-- Exact quartic polynomial `P_4(L)` (homogenized as `P4Hom num den = den^4 * P_4(num / den)`)
    whose unique real root in `[1.469578, 1.469579]` is `E*(5,5)`. -/
def P4Hom (num den : Int) : Int :=
  38373150875 * num * num * num * num
    - 303479243750 * num * num * num * den
    + 893778658320 * num * num * den * den
    - 1159995217754 * num * den * den * den
    + 558647368565 * den * den * den * den

/-- 9-variable 5D spectral cone helpers for `v = (g0,g1,g2,g3,g4, h0,h1,h2,h3) ≥ 0`.
    `lam_0 ≥ lam_1 ≥ lam_2 ≥ lam_3 ≥ lam_4 ≥ 0` (`lam_5 = 0`),
    `r_0 ≥ r_1 ≥ r_2 ≥ r_3 ≥ 0`, `rho = (0, r_3, r_2, r_1, r_0)`. -/
def coneLam (v : Fin 9 → Int) : Fin 5 → Int
  | ⟨0, _⟩ => v ⟨0, by decide⟩ + v ⟨1, by decide⟩ + v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩
  | ⟨1, _⟩ => v ⟨1, by decide⟩ + v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩
  | ⟨2, _⟩ => v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩
  | ⟨3, _⟩ => v ⟨3, by decide⟩ + v ⟨4, by decide⟩
  | ⟨4, _⟩ => v ⟨4, by decide⟩

def coneR (v : Fin 9 → Int) : Fin 4 → Int
  | ⟨0, _⟩ => v ⟨5, by decide⟩ + v ⟨6, by decide⟩ + v ⟨7, by decide⟩ + v ⟨8, by decide⟩
  | ⟨1, _⟩ => v ⟨6, by decide⟩ + v ⟨7, by decide⟩ + v ⟨8, by decide⟩
  | ⟨2, _⟩ => v ⟨7, by decide⟩ + v ⟨8, by decide⟩
  | ⟨3, _⟩ => v ⟨8, by decide⟩

def coneRho (v : Fin 9 → Int) : Fin 5 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => coneR v ⟨3, by decide⟩
  | ⟨2, _⟩ => coneR v ⟨2, by decide⟩
  | ⟨3, _⟩ => coneR v ⟨1, by decide⟩
  | ⟨4, _⟩ => coneR v ⟨0, by decide⟩

def coneZ (v : Fin 9 → Int) : Int :=
  sumFin 4 (coneR v)

def coneS (v : Fin 9 → Int) : Int :=
  sumFin 5 (coneLam v) + coneZ v

/-- `2 * W_1 = r_0 + r_1 - r_2 - r_3`. -/
def coneTwoW1 (v : Fin 9 → Int) : Int :=
  coneR v ⟨0, by decide⟩ + coneR v ⟨1, by decide⟩ - coneR v ⟨2, by decide⟩ - coneR v ⟨3, by decide⟩

/-- `delta_1 = lam_0`, `delta_2 = lam_1 - lam_4`, `delta_3 = lam_2 - lam_3`. -/
def coneDelta1 (v : Fin 9 → Int) : Int := coneLam v ⟨0, by decide⟩
def coneDelta2 (v : Fin 9 → Int) : Int := coneLam v ⟨1, by decide⟩ - coneLam v ⟨4, by decide⟩
def coneDelta3 (v : Fin 9 → Int) : Int := coneLam v ⟨2, by decide⟩ - coneLam v ⟨3, by decide⟩

/-- Cleared-denominator Case-1 5D quadratic form for `α = 195/28`, `√(α^2+1) = 197/28`:
    `Q_1_scaled(v) = 4 * (195^2 - 28^2) * Q_1(v) = 148964 * Q_1(v)`.
    Note: `28 * (M_lin - W_1) = 197 * δ_1 + 195 * (δ_2 + δ_3) - 14 * (2 W_1)`. -/
def fiveFiveQ1Scaled (v : Fin 9 → Int) : Int :=
  let S := coneS v
  let z := coneZ v
  let base4 := 4 * S * S - 4 * S * z + 5 * z * z
    + 24 * sumFin 5 (fun i => let s := coneLam v i + coneRho v i; s * s)
  let mw28 := 197 * coneDelta1 v + 195 * (coneDelta2 v + coneDelta3 v) - 14 * coneTwoW1 v
  -- `195^2 - 28^2 = 37241`. `4 * 37241 * Q_1 = 37241 * base4 - 4 * mw28^2`.
  37241 * base4 - 4 * mw28 * mw28

/-- Cleared-denominator Case-2 5D quadratic form for `α = 195/28`, `√(α^2+1) = 197/28`,
    where `M_hi2 = M_lin + (1/3) * (28/195 - 28/197) * δ_2 = M_lin + (56 / 115245) * δ_2`:
    `115245 * M_hi2 = 115245 * (197*δ_1 + 195*(δ_2+δ_3)) / 28 + 56 * δ_2`.
    Multiply by `28`: `3226860 * M_hi2 = 115245 * (197*δ_1 + 195*(δ_2+δ_3)) + 1568 * δ_2`
    `= 22703265 * δ_1 + 22474343 * δ_2 + 22472775 * δ_3`.
    And `115245 = 3 * 195 * 197`, so `Q2_scaled(v) = 4 * 37241 * 115245^2 * Q_2(v)`. -/
def fiveFiveQ2Scaled (v : Fin 9 → Int) : Int :=
  let S := coneS v
  let z := coneZ v
  let base4 := 4 * S * S - 4 * S * z + 5 * z * z
    + 24 * sumFin 5 (fun i => let s := coneLam v i + coneRho v i; s * s)
  let mhi := 22703265 * coneDelta1 v + 22474343 * coneDelta2 v + 22472775 * coneDelta3 v
  37241 * 115245 * 115245 * base4 - 4 * mhi * mhi

/-- 6D homogenized (`a ≥ b ≥ c ≥ 0`) universal `λ = 1/2` helpers:
    Multiply all eigenvalues by `6` so every linear eigenvalue is an exact integer!
    - `6 * (2 * avg) = 4 * (a + b + c)`
    - `6 * ((avg + a)/2) = 4*a + b + c`
    - `6 * ((avg + b)/2) = a + 4*b + c`
    - `6 * ((avg + c)/2) = a + b + 4*c`
    - `6 * ((2a - b - c)/3) = 4*a - 2*b - 2*c`
    - `36 * D_eff = 72 * (2*a^2 + 2*b^2 + 2*c^2 + a*b + a*c + b*c)`
    - `36 * tr(M_3(-1)^2) = 24 * (4*a^2 + 4*b^2 + 4*c^2 - a*b - a*c - b*c)`. -/
def sixDDeff36 (a b c : Int) : Int :=
  72 * (2 * a * a + 2 * b * b + 2 * c * c + a * b + a * c + b * c)

def sixDTrM3Sq36 (a b c : Int) : Int :=
  24 * (4 * a * a + 4 * b * b + 4 * c * c - a * b - a * c - b * c)

/-- 6D homogenized `λ = 1/4` helpers (multiply eigenvalues by `12` so all are integers):
    - `12 * (b1 + a) = 10*a + b + c`
    - `12 * (b2 + b) = a + 10*b + c`
    - `12 * E0_hi    = 10*a + 5*b + 5*c`
    - `144 * D_eff_q = 144 * (6*(a^2+b^2+c^2) - (1/2)*((a-b)^2+(b-c)^2+(c-a)^2)/3 * 3/2)`
                     `= 72 * (11*a^2 + 11*b^2 + 11*c^2 + a*b + a*c + b*c)`
    - `144 * tr(M3_q^2) = 24 * (13*a^2 + 13*b^2 + 13*c^2 - a*b - a*c - b*c)`. -/
def sixDDeffQ144 (a b c : Int) : Int :=
  72 * (11 * a * a + 11 * b * b + 11 * c * c + a * b + a * c + b * c)

def sixDTrM3QSq144 (a b c : Int) : Int :=
  24 * (13 * a * a + 13 * b * b + 13 * c * c - a * b - a * c - b * c)

-- ============================================================================
-- LOCKED THEOREM STATEMENTS (matched 1:1 to SOURCE.tex)
-- ============================================================================

/-- Theorem 1 (Calibration): Prior 5D `(m=3,r=2)` scalar bound `q ≥ 46/29` (`L ≥ 169/115`)
    and strict improvement ordering `169/115 < 79216117/53903965 < L_{5,5}^{new} < L_{5,5}^{old}`. -/
def CalibrationOld55LowerProp : Prop :=
  (∀ S z : Int, 29 * (32 * S * S - 48 * S * z + 87 * z * z) ≥ 16 * 46 * S * S) ∧
  (169 * 53903965 < 79216117 * 115) ∧
  (79216117 * 109375000000000000000000000000000 <
     160735169841120263159417121331397 * 53903965) ∧
  (160735169841120263159417121331397 * 346623210999906476971754782720 <
     509390086317207919464031996781 * 109375000000000000000000000000000)

/-- Theorem 2 (5D Exact Spectral Bridge): Universal cleared-denominator inequality
    valid for every rational `a = a_n/a_d > 1`, every `y_n ≥ 0`, every `t, x` with `a|t|+|x| ≤ M`,
    and every `M_hi ≥ M`, `0 ≤ Y_lo ≤ y_n`. -/
def SpectralBridge5DProp : Prop :=
  ∀ (a_n a_d t x y_n M M_hi Y_lo : Int),
    0 < a_d → a_d < a_n → 0 ≤ y_n → 0 ≤ Y_lo → Y_lo ≤ y_n → M ≤ M_hi →
    a_n * Int.natAbs t + a_d * Int.natAbs x ≤ a_d * M →
    (a_n * a_n - a_d * a_d) * ((y_n - x) * (y_n - x) - t * t)
      + a_d * a_d * (M_hi - Y_lo) * (M_hi - Y_lo) ≥ 0

/-- Theorem 3 (Headline 1 — Universal `(5,5)` 9D Cone Lower Bound):
    Proves BOTH Case 1 (`W_1 ≥ c δ_2`) AND Case 2 (`W_1 ≤ c δ_2`) over ALL 9 nonnegative gap
    variables, certifying `q(5,5) ≥ 10780793/6796561` (`E*(5,5) ≥ 79216117/53903965`). -/
def FiveFiveGlobalLowerBoundProp : Prop :=
  (∀ v : Fin 9 → Int, (∀ i : Fin 9, 0 ≤ v i) →
    6796561 * fiveFiveQ1Scaled v ≥ 10780793 * 148964 * coneS v * coneS v) ∧
  (∀ v : Fin 9 → Int, (∀ i : Fin 9, 0 ≤ v i) →
    112 * coneDelta2 v - 38415 * coneTwoW1 v ≥ 0 →
    6796561 * fiveFiveQ2Scaled v ≥
      10780793 * 148964 * 115245 * 115245 * coneS v * coneS v) ∧
  -- Exact conversion `5 - (28/5) / (10780793/6796561) = 79216117/53903965`:
  (5 * 53903965 - 79216117 = 28 * 6796561 ∧ 53903965 = 5 * 10780793)

/-- Theorem 4 (Headline 2 — Sharper `(5,5)` Constructive Witness & Exact Quartic Bracket):
    Explicit 5×5 skew-symmetric integer grid matrices (`den = 10^8`) strictly beating the
    prior upper bound, plus strict sign change of the exact closure quartic `P_4(L)` across
    `[79216117/53903965, L_{5,5}^{new}]`. -/
def FiveFiveSharperWitnessAndQuarticProp : Prop :=
  (∃ (B : Fin 5 → Mat 5 5),
    (∀ r : Fin 5, isSkew (B r)) ∧
    let num := frameErrorNum 5 5 (100000000 * 100000000) (fun _ => 1) B
    let den := frameErrorDen 5 (100000000 * 100000000)
    num * 109375000000000000000000000000000 = 160735169841120263159417121331397 * den ∧
    num * 346623210999906476971754782720 < 509390086317207919464031996781 * den) ∧
  (P4Hom 79216117 53903965 > 0) ∧
  (P4Hom 160735169841120263159417121331397 109375000000000000000000000000000 < 0)

/-- Theorem 5 (6D Coupled 4-Form + 2-Plane Ricci Algebraic Bridge):
    (a) Exact 2-plane trace variance identity;
    (b) Exact Ricci quadratic completion `(D - 12 B2)(D u^2 - 12 (M + ...)^2) + 12 D M^2 ≥ 0`;
    (c) Exact rank-`k` Schur-complement inequality `6 * (k z + u^2) * (D_eff L2 - S_ln^2) ≥ 6 * z * D_eff * L1^2`
        under Cauchy-Schwarz `k * L2 ≥ L1^2` and `z * (k L2 - L1^2) ...` (proved directly via
        `(u^2 + k z)(D_eff L2 - S_ln^2) - z D_eff L1^2`!). -/
def SixDRicciBridgeProp : Prop :=
  (∀ t1 t2 t3 s : Int, t1 + t2 + t3 = 2 * s →
    3 * (t1 * t1 + t2 * t2 + t3 * t3) = 4 * s * s
      + ((t1 - t2) * (t1 - t2) + (t2 - t3) * (t2 - t3) + (t3 - t1) * (t3 - t1))) ∧
  (∀ D B M u bnorm : Int, B = bnorm * bnorm → D > 12 * B →
    (D - 12 * B) * (D * u * u - 12 * (M + bnorm * u) * (M + bnorm * u))
      + 12 * D * M * M ≥ 0) ∧
  (∀ (k : Nat) (lam nu : Fin k → Int) (Deff : Int),
    let u := sumFin k nu
    let z := Deff - sumFin k (fun i => nu i * nu i)
    let L1 := sumFin k lam
    let L2 := sumFin k (fun i => lam i * lam i)
    let Sln := sumFin k (fun i => lam i * nu i)
    z > 0 → Deff > 0 →
    (Int.ofNat k * z + u * u) * (Deff * L2 - Sln * Sln) ≥ z * Deff * L1 * L1)

/-- Theorem 6 (Headline 3 — Exact Zero-Box Closure `E*(6,5) = 20/21`):
    Universal cleared-denominator proof of all eigenvalue subcases (`σ = ±1`, `0 ≤ c ≤ b ≤ a`)
    certifying `q(6,5) ≥ 112/85` (`E*(6,5) ≥ 20/21`) PLUS exact constructive witness attaining `20/21`. -/
def SixDFiveExactClosureProp : Prop :=
  (∀ a b c r6 : Int, 0 ≤ c → c ≤ b → b ≤ a →
    let uA := 14 * a + 14 * b + 8 * c
    let sA := (4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c) + 2*(a+4*b+c)*(a+4*b+c)
    let zA := sixDDeff36 a b c - sA
    let uB := 17 * a + 8 * b + 5 * c
    let sB := (4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c)
                + (a+4*b+c)*(a+4*b+c) + (4*a-2*b-2*c)*(4*a-2*b-2*c)
    let zB := sixDDeff36 a b c - sB
    let uM := 9 * a + 6 * b + 3 * c + r6
    let zM := sixDDeff36 a b c - (2*(4*a+b+c)*(4*a+b+c) + (a+4*b+c)*(a+4*b+c))
                - sixDTrM3Sq36 a b c + r6 * r6
    -- (1) Leading principal minors of `2*avg*I - M3(-1)` are ≥ 0 (proves `e0(-1) ≤ 2*avg`):
    (b + c ≥ 0 ∧ b * c + a * b + a * c ≥ 0 ∧ 4 * a * b * c ≥ 0) ∧
    -- (2) Quadratic upper bound `e1(+1) ≤ (2a - b - c)/3` (value ≥ 0 and right of vertex):
    (b * (a - b) + c * (a - c) + b * c ≥ 0 ∧ 18 * a ≥ 0) ∧
    -- (3) sg=+1 Case A (`350 zA - 83 uA^2 ≥ 0`) and positivity `zA ≥ 0`:
    (zA ≥ 0 ∧ 350 * zA - 83 * uA * uA ≥ 0) ∧
    -- (4) sg=+1 Case B (`350 zB - 83 uB^2 ≥ 0`) and positivity `zB ≥ 0`:
    (zB ≥ 0 ∧ 350 * zB - 83 * uB * uB ≥ 0) ∧
    -- (5) sg=-1 Case B under Rayleigh bound `r6 ≥ 8*a - b - c`:
    (r6 ≥ 8 * a - b - c → 350 * zM - 83 * uM * uM ≥ 0)) ∧
  -- Exact conversion `5 - (16/3)/(112/85) = 20/21` and constructive witness attaining `20/21`:
  (∃ (B : Fin 5 → Mat 6 6) (wt : Fin 5 → Int),
    (∀ r : Fin 5, isSkew (B r)) ∧ (∀ r : Fin 5, 0 ≤ wt r) ∧
    21 * frameErrorNum 6 5 7 wt B = 20 * frameErrorDen 6 7)

/-- Theorem 7 (Headline 4 — Exact Zero-Box Closure `E*(6,6) = 61/41`):
    Universal cleared-denominator proof of all eigenvalue subcases (`σ = ±1`, `0 ≤ c ≤ b ≤ a`)
    certifying `q(6,6) ≥ 656/555` (`E*(6,6) ≥ 61/41`) PLUS exact constructive witness attaining `61/41`. -/
def SixDSixExactClosureProp : Prop :=
  (∀ a b c r6 : Int, 0 ≤ c → c ≤ b → b ≤ a →
    let uA := 15 * a + 15 * b + 12 * c
    let sA := (4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c)
                + 2*(a+4*b+c)*(a+4*b+c) + (a+b+4*c)*(a+b+4*c)
    let zA := sixDDeff36 a b c - sA
    let uB := 18 * a + 12 * b + 6 * c
    let sB := (4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c)
                + 2*(a+4*b+c)*(a+4*b+c) + (4*a-2*b-2*c)*(4*a-2*b-2*c)
    let zB := sixDDeff36 a b c - sB
    let uM := 10 * a + 10 * b + 4 * c + r6
    let zM := sixDDeff36 a b c - (2*(4*a+b+c)*(4*a+b+c) + 2*(a+4*b+c)*(a+4*b+c))
                - sixDTrM3Sq36 a b c + r6 * r6
    (zA ≥ 0 ∧ 807 * zA - 143 * uA * uA ≥ 0) ∧
    (zB ≥ 0 ∧ 807 * zB - 143 * uB * uB ≥ 0) ∧
    (r6 ≥ 8 * a - b - c → 807 * zM - 143 * uM * uM ≥ 0)) ∧
  (∃ (B : Fin 6 → Mat 6 6) (wt : Fin 6 → Int),
    (∀ r : Fin 6, isSkew (B r)) ∧ (∀ r : Fin 6, 0 ≤ wt r) ∧
    41 * frameErrorNum 6 6 41 wt B = 61 * frameErrorDen 6 41)

/-- Theorem 8 (Headline 5 — Exact Zero-Box Closure `E*(6,4) = 127/213`):
    Universal cleared-denominator proof covering Region 1 (`5(b+c) ≥ 2a`, `λ=1/2`) and
    Region 2 (`5(b+c) ≤ 2a`, `λ=1/4`) over all `0 ≤ c ≤ b ≤ a` certifying `q(6,4) ≥ 1136/725`
    (`E*(6,4) ≥ 127/213`) PLUS exact constructive witness attaining `127/213`. -/
def SixDFourExactClosureProp : Prop :=
  (∀ a b c r6 r12 : Int, 0 ≤ c → c ≤ b → b ≤ a →
    -- Region 1 (`5*(b+c) ≥ 2*a`, `λ = 1/2`):
    (5 * (b + c) ≥ 2 * a →
      let u1A := 13 * a + 10 * b + 7 * c
      let s1A := (4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c) + (a+4*b+c)*(a+4*b+c)
      let z1A := sixDDeff36 a b c - s1A
      let u1M := 8 * a + 2 * b + 2 * c + r6
      let z1M := sixDDeff36 a b c - 2*(4*a+b+c)*(4*a+b+c) - sixDTrM3Sq36 a b c + r6 * r6
      -- (1a) `q_fac((avg+b)/2) ≥ 0` rules out `e1(+1) > (avg+b)/2` on `5(b+c) ≥ 2a`:
      (8 * b * c + 8 * a * b - 3 * c * c + 6 * a * c - 3 * a * a ≥ 0) ∧
      -- (1b) `sg = +1` Case A (and `sg = -1` Case A):
      (z1A ≥ 0 ∧ 2609 * z1A - 979 * u1A * u1A ≥ 0) ∧
      -- (1c) `sg = -1` Case B under max of Rayleigh vectors `(0,1,1)` and `(-1,1,1)`:
      (r6 ≥ 8 * a - b - c → r6 ≥ 4 * a + 4 * b + 4 * c → 2609 * z1M - 979 * u1M * u1M ≥ 0)) ∧
    -- Region 2 (`5*(b+c) ≤ 2*a`, `λ = 1/4`):
    (5 * (b + c) ≤ 2 * a →
      let u2A := 31 * a + 17 * b + 8 * c
      let s2A := (10*a+5*b+5*c)*(10*a+5*b+5*c) + 2*(10*a+b+c)*(10*a+b+c) + (a+10*b+c)*(a+10*b+c)
      let z2A := sixDDeffQ144 a b c - s2A
      let u2B := 20 * a + 2 * b + 2 * c + r12
      let z2B := sixDDeffQ144 a b c - 2*(10*a+b+c)*(10*a+b+c) - sixDTrM3QSq144 a b c + r12 * r12
      -- (2a) Leading principal minors of `12*(E0_hi*I - M3_q(±1))` are ≥ 0:
      (6 * a + 7 * b + 7 * c ≥ 0 ∧
       7 * b * b + 56 * b * c + 90 * a * b - 95 * c * c + 126 * a * c + 72 * a * a ≥ 0 ∧
       576 * a * a * (b + c) - 1014 * a * (b * b + c * c) - 1812 * a * b * c
         - 95 * (b * b * b + c * c * c) - 609 * b * c * (b + c) ≥ 0) ∧
      -- (2b) Case 2A (`e1 ≤ b2+b`):
      (z2A ≥ 0 ∧ 2609 * z2A - 979 * u2A * u2A ≥ 0) ∧
      -- (2c) Case 2B (both `e0, e1` in top 4, Rayleigh `r12 ≥ 14*a - b - c`):
      (r12 ≥ 14 * a - b - c → 2609 * z2B - 979 * u2B * u2B ≥ 0))) ∧
  (∃ (B : Fin 4 → Mat 6 6) (wt : Fin 4 → Int),
    (∀ r : Fin 4, isSkew (B r)) ∧ (∀ r : Fin 4, 0 ≤ wt r) ∧
    213 * frameErrorNum 6 4 71 wt B = 127 * frameErrorDen 6 71)

/-- Theorem 9 (Non-Vacuity & Equality-Obstruction Control):
    Zero-slack equality witnesses for `(5,5)` (`α=195/28`), `(6,4)`, `(6,5)`, `(6,6)`,
    plus the prior `(5,5)` equality obstruction `149 ≠ 146`. -/
def NonVacuityAndImpostorControlProp : Prop :=
  -- (5,5) exact zero-slack active point at α = 195/28:
  (∃ v : Fin 9 → Int, (∀ i : Fin 9, 0 ≤ v i) ∧ coneS v = 6796561 ∧
    6796561 * fiveFiveQ1Scaled v = 10780793 * 148964 * coneS v * coneS v) ∧
  -- (6,4) exact zero-slack point `(a,b,c) = (247, 151, 71)`:
  (let a : Int := 247; let b : Int := 151; let c : Int := 71
   let u := 13*a + 10*b + 7*c
   let s := (4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c) + (a+4*b+c)*(a+4*b+c)
   2609 * (sixDDeff36 a b c - s) - 979 * u * u = 0) ∧
  -- (6,5) exact zero-slack point `(a,b,c) = (23, 23, 7)`:
  (let a : Int := 23; let b : Int := 23; let c : Int := 7
   let u := 14*a + 14*b + 8*c
   let s := (4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c) + 2*(a+4*b+c)*(a+4*b+c)
   350 * (sixDDeff36 a b c - s) - 83 * u * u = 0) ∧
  -- (6,6) exact zero-slack point `(a,b,c) = (43, 43, 27)`:
  (let a : Int := 43; let b : Int := 43; let c : Int := 27
   let u := 15*a + 15*b + 12*c
   let s := (4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c) + 2*(a+4*b+c)*(a+4*b+c) + (a+b+4*c)*(a+b+4*c)
   807 * (sixDDeff36 a b c - s) - 143 * u * u = 0) ∧
  -- Old (5,5) equality-condition spectral obstruction: `149/147 ≠ 146/147` while `(149+146+146)/147 = 3`:
  ((149 : Int) + 146 + 146 = 3 * 147 ∧ (149 : Int) ≠ 146)

/-- Calibration fixture retained for referee regression tests (`Warmup.lean`). -/
def LagrangeEquilateralBalanceProp : Prop :=
  ∀ (m1 m2 m3 x1 x2 x3 : Int),
    m2 * (x2 - x1) + m3 * (x3 - x1) =
      (m1 * x1 + m2 * x2 + m3 * x3) - (m1 + m2 + m3) * x1

end AletheiaSpec
