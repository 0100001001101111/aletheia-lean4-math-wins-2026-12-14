import Spec

/-!
Universal algebraic engines and calibration theorems for Pilot 4:
- `calibration_old_55_lower` (Theorem 1)
- `spectral_bridge_5d` (Theorem 2)
- `six_d_ricci_bridge` (Theorem 5)
- `copositive_of_sos_decomp` (reusable certified SOS + nonnegative-cone lemma)
-/

namespace AletheiaPilot4

open AletheiaSpec

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by grind
    omega

theorem sumFin_nonneg : ∀ (n : Nat) (f : Fin n → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, hf => by
    simp only [sumFin]
    have h1 := sumFin_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_mul_left : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, c, f => by
    simp only [sumFin]
    rw [sumFin_mul_left n c (fun i => f i.castSucc)]
    grind

theorem sumFin_mul_right : ∀ (n : Nat) (f : Fin n → Int) (c : Int),
    sumFin n (fun i => f i * c) = sumFin n f * c
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, c => by
    simp only [sumFin]
    rw [sumFin_mul_right n (fun i => f i.castSucc) c]
    grind

theorem nonneg_of_mul_pos {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hge : 0 ≤ x
  · exact hge
  · have hlt : x < 0 := by omega
    have hneg : c * x < 0 := Int.mul_neg_of_pos_of_neg hc hlt
    omega

theorem sumFin_zero : ∀ (n : Nat), sumFin n (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFin, sumFin_zero n]

theorem sumFin_swap : ∀ (n m : Nat) (f : Fin n → Fin m → Int),
    sumFin n (fun i => sumFin m (fun j => f i j)) =
      sumFin m (fun j => sumFin n (fun i => f i j))
  | 0, m, _ => by
    simp only [sumFin]
    exact (sumFin_zero m).symm
  | n + 1, m, f => by
    simp only [sumFin]
    rw [sumFin_swap n m (fun i j => f i.castSucc j)]
    rw [← sumFin_add m]

theorem sumFin_congr : ∀ (n : Nat) (f g : Fin n → Int),
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin]
    rw [sumFin_congr n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)]
    rw [h ⟨n, Nat.lt_succ_self n⟩]

/-- Exact bilinear expansion for ANY signed weights `w` and rank-1 bilinear pairs `(L_k, R_k)`:
    `∑_{i,j} (∑_k w_k * L_k i * R_k j) * v i * v j = ∑_k w_k * (∑_i L_k i * v i) * (∑_j R_k j * v j)`.
    Turns 9-variable quadratic identity proofs into instant `decide` checks on `Fin 9 × Fin 9`! -/
theorem quad_from_bilinear
    (n m : Nat) (M : Fin n → Fin n → Int)
    (w : Fin m → Int) (L R : Fin m → Fin n → Int)
    (hEq : ∀ i j : Fin n, M i j = sumFin m (fun k => w k * L k i * R k j))
    (v : Fin n → Int) :
    sumFin n (fun i => sumFin n (fun j => M i j * v i * v j)) =
      sumFin m (fun k => w k * (sumFin n (fun i => L k i * v i)) * (sumFin n (fun j => R k j * v j))) := by
  have h1 :
      sumFin n (fun i => sumFin n (fun j => M i j * v i * v j)) =
      sumFin n (fun i => sumFin n (fun j => sumFin m (fun k => w k * (L k i * v i) * (R k j * v j)))) := by
    apply sumFin_congr; intro i; apply sumFin_congr; intro j
    rw [hEq i j, ← sumFin_mul_right, ← sumFin_mul_right]
    apply sumFin_congr; intro k; grind
  rw [h1]
  have h2 :
      sumFin n (fun i => sumFin n (fun j => sumFin m (fun k => w k * (L k i * v i) * (R k j * v j)))) =
      sumFin n (fun i => sumFin m (fun k => sumFin n (fun j => w k * (L k i * v i) * (R k j * v j)))) := by
    apply sumFin_congr; intro i
    exact sumFin_swap n m (fun j k => w k * (L k i * v i) * (R k j * v j))
  rw [h2, sumFin_swap n m]
  apply sumFin_congr; intro k
  have h3 :
      sumFin n (fun i => sumFin n (fun j => w k * (L k i * v i) * (R k j * v j))) =
      sumFin n (fun i => (w k * (L k i * v i)) * sumFin n (fun j => R k j * v j)) := by
    apply sumFin_congr; intro i; rw [← sumFin_mul_left]
  rw [h3, sumFin_mul_right, sumFin_mul_left]

/-- Generic exact integer copositivity certificate:
    If `M i j = ∑_k w k * U k i * U k j + N i j` with `w k ≥ 0` and `N i j ≥ 0`,
    then `v^T M v ≥ 0` for every nonnegative vector `v ≥ 0`! -/
theorem copositive_of_sos_decomp
    (n m : Nat)
    (M N : Fin n → Fin n → Int)
    (w : Fin m → Int) (U : Fin m → Fin n → Int)
    (hEq : ∀ i j : Fin n, M i j = sumFin m (fun k => w k * U k i * U k j) + N i j)
    (hw : ∀ k : Fin m, 0 ≤ w k)
    (hN : ∀ i j : Fin n, 0 ≤ N i j)
    (v : Fin n → Int) (hv : ∀ i : Fin n, 0 ≤ v i) :
    0 ≤ sumFin n (fun i => sumFin n (fun j => M i j * v i * v j)) := by
  have hrew :
      sumFin n (fun i => sumFin n (fun j => M i j * v i * v j)) =
        sumFin m (fun k => w k * (sumFin n (fun i => U k i * v i)) * (sumFin n (fun i => U k i * v i)))
        + sumFin n (fun i => sumFin n (fun j => N i j * v i * v j)) := by
    have hstep1 :
        sumFin n (fun i => sumFin n (fun j => M i j * v i * v j)) =
          sumFin n (fun i => sumFin n (fun j =>
            (sumFin m (fun k => w k * U k i * U k j)) * v i * v j + N i j * v i * v j)) := by
      apply sumFin_congr
      intro i
      apply sumFin_congr
      intro j
      rw [hEq i j]
      grind
    rw [hstep1]
    have hstep2 :
        sumFin n (fun i => sumFin n (fun j =>
          (sumFin m (fun k => w k * U k i * U k j)) * v i * v j + N i j * v i * v j)) =
        sumFin n (fun i => sumFin n (fun j => (sumFin m (fun k => w k * U k i * U k j)) * v i * v j))
        + sumFin n (fun i => sumFin n (fun j => N i j * v i * v j)) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro i
      rw [← sumFin_add]
    rw [hstep2]
    congr 1
    have hstep3 :
        sumFin n (fun i => sumFin n (fun j => (sumFin m (fun k => w k * U k i * U k j)) * v i * v j)) =
        sumFin n (fun i => sumFin n (fun j => sumFin m (fun k => w k * (U k i * v i) * (U k j * v j)))) := by
      apply sumFin_congr
      intro i
      apply sumFin_congr
      intro j
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr
      intro k
      grind
    rw [hstep3]
    have hstep4 :
        sumFin n (fun i => sumFin n (fun j => sumFin m (fun k => w k * (U k i * v i) * (U k j * v j)))) =
        sumFin n (fun i => sumFin m (fun k => sumFin n (fun j => w k * (U k i * v i) * (U k j * v j)))) := by
      apply sumFin_congr
      intro i
      exact sumFin_swap n m (fun j k => w k * (U k i * v i) * (U k j * v j))
    rw [hstep4]
    rw [sumFin_swap n m]
    apply sumFin_congr
    intro k
    have hstep5 :
        sumFin n (fun i => sumFin n (fun j => w k * (U k i * v i) * (U k j * v j))) =
        sumFin n (fun i => (w k * (U k i * v i)) * sumFin n (fun j => U k j * v j)) := by
      apply sumFin_congr
      intro i
      rw [← sumFin_mul_left]
    rw [hstep5]
    rw [sumFin_mul_right]
    rw [sumFin_mul_left]
  rw [hrew]
  have h1 : 0 ≤ sumFin m (fun k => w k * (sumFin n (fun i => U k i * v i)) * (sumFin n (fun i => U k i * v i))) := by
    apply sumFin_nonneg
    intro k
    have hs : 0 ≤ (sumFin n (fun i => U k i * v i)) * (sumFin n (fun i => U k i * v i)) :=
      sq_nonneg _
    have hm : 0 ≤ w k * ((sumFin n (fun i => U k i * v i)) * (sumFin n (fun i => U k i * v i))) :=
      Int.mul_nonneg (hw k) hs
    have heq : w k * (sumFin n (fun i => U k i * v i)) * (sumFin n (fun i => U k i * v i)) =
        w k * ((sumFin n (fun i => U k i * v i)) * (sumFin n (fun i => U k i * v i))) := by grind
    omega
  have h2 : 0 ≤ sumFin n (fun i => sumFin n (fun j => N i j * v i * v j)) := by
    apply sumFin_nonneg
    intro i
    apply sumFin_nonneg
    intro j
    exact Int.mul_nonneg (Int.mul_nonneg (hN i j) (hv i)) (hv j)
  omega

/-- Cauchy-Schwarz identity in cleared-denominator integers:
    `sum_i x_i^2 * sum_i y_i^2 - (sum_i x_i y_i)^2 = (1/2) sum_{i,j} (x_i y_j - x_j y_i)^2 ≥ 0`. -/
theorem cauchy_schwarz_int (k : Nat) (x y : Fin k → Int) :
    sumFin k (fun i => x i * x i) * sumFin k (fun i => y i * y i) ≥
      sumFin k (fun i => x i * y i) * sumFin k (fun i => x i * y i) := by
  have h2 :
      2 * (sumFin k (fun i => x i * x i) * sumFin k (fun i => y i * y i)
           - sumFin k (fun i => x i * y i) * sumFin k (fun i => x i * y i)) =
      sumFin k (fun i => sumFin k (fun j => (x i * y j - x j * y i) * (x i * y j - x j * y i))) := by
    have hA :
        sumFin k (fun i => sumFin k (fun j => (x i * y j - x j * y i) * (x i * y j - x j * y i))) =
        sumFin k (fun i => sumFin k (fun j => (x i * x i) * (y j * y j) + (x j * x j) * (y i * y i)
          + (-2) * (x i * y i) * (x j * y j))) := by
      apply sumFin_congr; intro i; apply sumFin_congr; intro j; grind
    rw [hA]
    have hsplit1 :
        sumFin k (fun i => sumFin k (fun j =>
          (x i * x i) * (y j * y j) + (x j * x j) * (y i * y i) + (-2) * (x i * y i) * (x j * y j))) =
        sumFin k (fun i => sumFin k (fun j => (x i * x i) * (y j * y j)))
        + sumFin k (fun i => sumFin k (fun j => (x j * x j) * (y i * y i)))
        + sumFin k (fun i => sumFin k (fun j => (-2) * (x i * y i) * (x j * y j))) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro i
      rw [← sumFin_add, ← sumFin_add]
    rw [hsplit1]
    have hT1 :
        sumFin k (fun i => sumFin k (fun j => (x i * x i) * (y j * y j))) =
        sumFin k (fun i => x i * x i) * sumFin k (fun j => y j * y j) := by
      have : sumFin k (fun i => sumFin k (fun j => (x i * x i) * (y j * y j))) =
             sumFin k (fun i => (x i * x i) * sumFin k (fun j => y j * y j)) := by
        apply sumFin_congr; intro i; rw [sumFin_mul_left]
      rw [this, sumFin_mul_right]
    have hT2 :
        sumFin k (fun i => sumFin k (fun j => (x j * x j) * (y i * y i))) =
        sumFin k (fun j => x j * x j) * sumFin k (fun i => y i * y i) := by
      rw [sumFin_swap]
      have : sumFin k (fun j => sumFin k (fun i => (x j * x j) * (y i * y i))) =
             sumFin k (fun j => (x j * x j) * sumFin k (fun i => y i * y i)) := by
        apply sumFin_congr; intro j; rw [sumFin_mul_left]
      rw [this, sumFin_mul_right]
    have hT3 :
        sumFin k (fun i => sumFin k (fun j => (-2) * (x i * y i) * (x j * y j))) =
        (-2) * (sumFin k (fun i => x i * y i) * sumFin k (fun j => x j * y j)) := by
      have : sumFin k (fun i => sumFin k (fun j => (-2) * (x i * y i) * (x j * y j))) =
             sumFin k (fun i => ((-2) * (x i * y i)) * sumFin k (fun j => x j * y j)) := by
        apply sumFin_congr; intro i; rw [sumFin_mul_left]
      rw [this, sumFin_mul_right, sumFin_mul_left]
      grind
    rw [hT1, hT2, hT3]
    grind
  have hnn : 0 ≤ sumFin k (fun i => sumFin k (fun j => (x i * y j - x j * y i) * (x i * y j - x j * y i))) := by
    apply sumFin_nonneg; intro i; apply sumFin_nonneg; intro j; exact sq_nonneg _
  omega

end AletheiaPilot4

open AletheiaSpec AletheiaPilot4

theorem calibration_old_55_lower : AletheiaSpec.CalibrationOld55LowerProp := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro S z
  have hsq : 0 ≤ (29 * z - 8 * S) * (29 * z - 8 * S) := sq_nonneg _
  have hid : 29 * (32 * S * S - 48 * S * z + 87 * z * z) - 16 * 46 * S * S =
      3 * ((29 * z - 8 * S) * (29 * z - 8 * S)) := by grind
  omega

theorem spectral_bridge_5d : AletheiaSpec.SpectralBridge5DProp := by
  intro a_n a_d t x y_n M M_hi Y_lo ha_d ha_lt hy_n hY_lo hY_le hM_le hbound
  let at_ : Int := Int.ofNat (Int.natAbs t)
  let ax_ : Int := Int.ofNat (Int.natAbs x)
  have hat_nn : 0 ≤ at_ := Int.natCast_nonneg _
  have hax_nn : 0 ≤ ax_ := Int.natCast_nonneg _
  have hat_sq : at_ * at_ = t * t := by
    change (Int.ofNat (Int.natAbs t)) * (Int.ofNat (Int.natAbs t)) = t * t
    cases t <;> grind
  have hax_sq : ax_ * ax_ = x * x := by
    change (Int.ofNat (Int.natAbs x)) * (Int.ofNat (Int.natAbs x)) = x * x
    cases x <;> grind
  have hax_ge : x ≤ ax_ := by
    change x ≤ Int.ofNat (Int.natAbs x)
    cases x with
    | ofNat n =>
      have : Int.natAbs (Int.ofNat n) = n := rfl
      rw [this]; exact Int.le_refl _
    | negSucc n =>
      exact Int.le_trans (Int.negSucc_le_zero n) (Int.natCast_nonneg _)
  have h1 : (y_n - x) * (y_n - x) ≥ (y_n - ax_) * (y_n - ax_) := by
    have hdiff : (y_n - x) * (y_n - x) - (y_n - ax_) * (y_n - ax_) = 2 * y_n * (ax_ - x) := by
      have := hax_sq; grind
    have hnn : 0 ≤ 2 * y_n * (ax_ - x) := Int.mul_nonneg (by omega) (by omega)
    omega
  have ha2_pos : 0 < a_n * a_n - a_d * a_d := by
    have h1' : 0 < a_n - a_d := by omega
    have h2' : 0 < a_n + a_d := by omega
    have hm := Int.mul_pos h1' h2'
    have hid : (a_n - a_d) * (a_n + a_d) = a_n * a_n - a_d * a_d := by grind
    omega
  have h_step1 : (a_n * a_n - a_d * a_d) * ((y_n - x) * (y_n - x) - t * t) ≥
      (a_n * a_n - a_d * a_d) * ((y_n - ax_) * (y_n - ax_) - at_ * at_) := by
    have hm := Int.mul_nonneg (show 0 ≤ a_n * a_n - a_d * a_d by omega) (show 0 ≤ (y_n - x) * (y_n - x) - (y_n - ax_) * (y_n - ax_) by omega)
    have hid : (a_n * a_n - a_d * a_d) * ((y_n - x) * (y_n - x) - t * t) -
        (a_n * a_n - a_d * a_d) * ((y_n - ax_) * (y_n - ax_) - at_ * at_) =
        (a_n * a_n - a_d * a_d) * ((y_n - x) * (y_n - x) - (y_n - ax_) * (y_n - ax_)) := by
      rw [hat_sq]; grind
    omega
  have hbound' : a_n * at_ + a_d * ax_ ≤ a_d * M := hbound
  -- Split on whether `M ≤ y_n` or `M > y_n`!
  by_cases hMy : M ≤ y_n
  · -- Case 1: `M ≤ y_n`: `(y_n - ax_)^2 - at_^2 ≥ 0` directly!
    have hax_le_M : ax_ ≤ M := by
      have ha_n_pos : 0 ≤ a_n := by omega
      have hnt : 0 ≤ a_n * at_ := Int.mul_nonneg ha_n_pos hat_nn
      have hmul : 0 ≤ a_d * (M - ax_) := by grind
      have hsub := nonneg_of_mul_pos ha_d hmul
      omega
    have hat_le : a_d * at_ ≤ a_d * (y_n - ax_) := by
      have h1' : a_d * at_ ≤ a_n * at_ := by
        have := Int.mul_nonneg (show 0 ≤ a_n - a_d by omega) hat_nn; grind
      have h2' : a_n * at_ ≤ a_d * (M - ax_) := by grind
      have h3' : a_d * (M - ax_) ≤ a_d * (y_n - ax_) := by
        have := Int.mul_nonneg (show 0 ≤ a_d by omega) (show 0 ≤ y_n - M by omega); grind
      omega
    have hat_le' : at_ ≤ y_n - ax_ := by
      have hmul : 0 ≤ a_d * ((y_n - ax_) - at_) := by grind
      have hsub := nonneg_of_mul_pos ha_d hmul
      omega
    have hdiff_sq : 0 ≤ (y_n - ax_) * (y_n - ax_) - at_ * at_ := by
      have hid : (y_n - ax_) * (y_n - ax_) - at_ * at_ = (y_n - ax_ - at_) * (y_n - ax_ + at_) := by grind
      have := Int.mul_nonneg (show 0 ≤ y_n - ax_ - at_ by omega) (show 0 ≤ y_n - ax_ + at_ by omega)
      omega
    have hterm1 : 0 ≤ (a_n * a_n - a_d * a_d) * ((y_n - ax_) * (y_n - ax_) - at_ * at_) :=
      Int.mul_nonneg (by omega) hdiff_sq
    have hterm2 : 0 ≤ a_d * a_d * ((M_hi - Y_lo) * (M_hi - Y_lo)) :=
      Int.mul_nonneg (sq_nonneg a_d) (sq_nonneg (M_hi - Y_lo))
    have heq2 : a_d * a_d * (M_hi - Y_lo) * (M_hi - Y_lo) = a_d * a_d * ((M_hi - Y_lo) * (M_hi - Y_lo)) := by grind
    omega
  · -- Case 2: `y_n < M`: use exact perfect-square identity!
    have hM_gt : 0 < M - y_n := by omega
    have hMY_le : M - y_n ≤ M_hi - Y_lo := by omega
    have hMY_sq : (M - y_n) * (M - y_n) ≤ (M_hi - Y_lo) * (M_hi - Y_lo) := by
      have hid : (M_hi - Y_lo) * (M_hi - Y_lo) - (M - y_n) * (M - y_n) =
          (M_hi - Y_lo - (M - y_n)) * (M_hi - Y_lo + (M - y_n)) := by grind
      have := Int.mul_nonneg (show 0 ≤ M_hi - Y_lo - (M - y_n) by omega)
                             (show 0 ≤ M_hi - Y_lo + (M - y_n) by omega)
      omega
    have han_pos : 0 < a_n := by omega
    have hrem1 : 0 ≤ (a_d * (M - ax_)) * (a_d * (M - ax_)) - (a_n * at_) * (a_n * at_) := by
      have hnn1 : 0 ≤ a_d * (M - ax_) - a_n * at_ := by grind
      have hnn2 : 0 ≤ a_d * (M - ax_) + a_n * at_ := by
        have h1' : 0 ≤ a_n * at_ := Int.mul_nonneg (by omega) hat_nn
        omega
      have := Int.mul_nonneg hnn1 hnn2
      have hid : (a_d * (M - ax_)) * (a_d * (M - ax_)) - (a_n * at_) * (a_n * at_) =
          (a_d * (M - ax_) - a_n * at_) * (a_d * (M - ax_) + a_n * at_) := by grind
      omega
    have hsq_term : 0 ≤ ((a_n * a_n - a_d * a_d) * ax_ - (a_n * a_n * y_n - a_d * a_d * M)) *
                        ((a_n * a_n - a_d * a_d) * ax_ - (a_n * a_n * y_n - a_d * a_d * M)) :=
      sq_nonneg _
    have hcore_id :
        (a_n * a_n) * ((a_n * a_n - a_d * a_d) * ((y_n - ax_) * (y_n - ax_) - at_ * at_)
                       + a_d * a_d * (M - y_n) * (M - y_n)) =
        (a_n * a_n - a_d * a_d) * ((a_d * (M - ax_)) * (a_d * (M - ax_)) - (a_n * at_) * (a_n * at_))
        + ((a_n * a_n - a_d * a_d) * ax_ - (a_n * a_n * y_n - a_d * a_d * M)) *
          ((a_n * a_n - a_d * a_d) * ax_ - (a_n * a_n * y_n - a_d * a_d * M)) := by grind
    have hcore_nn : 0 ≤ (a_n * a_n) * ((a_n * a_n - a_d * a_d) * ((y_n - ax_) * (y_n - ax_) - at_ * at_)
                                        + a_d * a_d * (M - y_n) * (M - y_n)) := by
      have ht1 := Int.mul_nonneg (show 0 ≤ a_n * a_n - a_d * a_d by omega) hrem1
      omega
    have hcore_div : 0 ≤ (a_n * a_n - a_d * a_d) * ((y_n - ax_) * (y_n - ax_) - at_ * at_)
                         + a_d * a_d * (M - y_n) * (M - y_n) :=
      nonneg_of_mul_pos (Int.mul_pos han_pos han_pos) hcore_nn
    have hup : a_d * a_d * (M - y_n) * (M - y_n) ≤ a_d * a_d * (M_hi - Y_lo) * (M_hi - Y_lo) := by
      have := Int.mul_nonneg (sq_nonneg a_d) (show 0 ≤ (M_hi - Y_lo) * (M_hi - Y_lo) - (M - y_n) * (M - y_n) by omega)
      grind
    omega

theorem six_d_ricci_bridge : AletheiaSpec.SixDRicciBridgeProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro t1 t2 t3 s hsum
    grind
  · intro D B M u bnorm hB hD
    have hsq : 0 ≤ ((D - 12 * B) * u - 12 * bnorm * M) * ((D - 12 * B) * u - 12 * bnorm * M) :=
      sq_nonneg _
    have hid :
        (D - 12 * B) * (D * u * u - 12 * (M + bnorm * u) * (M + bnorm * u)) + 12 * D * M * M =
        ((D - 12 * B) * u - 12 * bnorm * M) * ((D - 12 * B) * u - 12 * bnorm * M) := by
      rw [hB]; grind
    omega
  · intro k lam nu Deff u z L1 L2 Sln hz hDeff
    by_cases hk0 : k = 0
    · subst hk0
      simp only [u, z, L1, L2, Sln, sumFin]
      grind
    · let alpha : Int := Int.ofNat k * z + u * u
      have halpha_pos : 0 < alpha := by
        have hk1 : (1 : Int) ≤ Int.ofNat k := Int.ofNat_le.mpr (Nat.pos_of_ne_zero hk0)
        have hkz : z ≤ Int.ofNat k * z := by
          have := Int.mul_nonneg (show 0 ≤ Int.ofNat k - 1 by omega) (show 0 ≤ z by omega); grind
        have hu2 : 0 ≤ u * u := sq_nonneg u
        omega
      let N2 : Int := sumFin k (fun i => nu i * nu i)
      have hDeff_eq : Deff = z + N2 := by omega
      let d : Fin k → Int := fun i => alpha * lam i - L1 * (z + u * nu i)
      have hsum_const : ∀ (n : Nat) (c : Int), sumFin n (fun _ => c) = Int.ofNat n * c := by
        intro n c
        induction n with
        | zero => simp [sumFin]
        | succ n ih =>
          simp only [sumFin, ih]
          grind
      have hd_nu : sumFin k (fun i => d i * nu i) = alpha * Sln - L1 * u * Deff := by
        have h1 : sumFin k (fun i => d i * nu i) =
            sumFin k (fun i => alpha * (lam i * nu i) + ((-L1 * z) * nu i + (-L1 * u) * (nu i * nu i))) := by
          apply sumFin_congr; intro i; dsimp [d]; grind
        rw [h1, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
        change alpha * Sln + ((-L1 * z) * u + (-L1 * u) * N2) = alpha * Sln - L1 * u * Deff
        rw [hDeff_eq]; grind
      have hd_sq : sumFin k (fun i => d i * d i) =
          alpha * alpha * L2 - 2 * alpha * L1 * (z * L1 + u * Sln)
            + L1 * L1 * (Int.ofNat k * z * z + 2 * z * u * u + u * u * N2) := by
        have h1 : sumFin k (fun i => d i * d i) =
            sumFin k (fun i =>
              (alpha * alpha) * (lam i * lam i)
              + ((-2 * alpha * L1 * z) * lam i
              + ((-2 * alpha * L1 * u) * (lam i * nu i)
              + ((L1 * L1 * z * z)
              + ((2 * L1 * L1 * z * u) * nu i
              + (L1 * L1 * u * u) * (nu i * nu i)))))) := by
          apply sumFin_congr; intro i; dsimp [d]; grind
        rw [h1, sumFin_add, sumFin_add, sumFin_add, sumFin_add, sumFin_add]
        rw [sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, hsum_const, sumFin_mul_left, sumFin_mul_left]
        change (alpha * alpha) * L2 + ((-2 * alpha * L1 * z) * L1 + ((-2 * alpha * L1 * u) * Sln +
          (Int.ofNat k * (L1 * L1 * z * z) + ((2 * L1 * L1 * z * u) * u + (L1 * L1 * u * u) * N2)))) = _
        grind
      have hcs : sumFin k (fun i => d i * d i) * N2 ≥
          sumFin k (fun i => d i * nu i) * sumFin k (fun i => d i * nu i) :=
        cauchy_schwarz_int k d nu
      have hd_nn : 0 ≤ sumFin k (fun i => d i * d i) := by
        apply sumFin_nonneg; intro i; exact sq_nonneg _
      have hDeff_ge : Deff * sumFin k (fun i => d i * d i) ≥
          sumFin k (fun i => d i * nu i) * sumFin k (fun i => d i * nu i) := by
        have hzd : 0 ≤ z * sumFin k (fun i => d i * d i) := Int.mul_nonneg (by omega) hd_nn
        have hid : Deff * sumFin k (fun i => d i * d i) =
            z * sumFin k (fun i => d i * d i) + sumFin k (fun i => d i * d i) * N2 := by
          rw [hDeff_eq]; grind
        omega
      have hmain_id :
          Deff * sumFin k (fun i => d i * d i) -
            sumFin k (fun i => d i * nu i) * sumFin k (fun i => d i * nu i) =
          alpha * (alpha * (Deff * L2 - Sln * Sln) - z * Deff * L1 * L1) := by
        rw [hd_sq, hd_nu, hDeff_eq]
        dsimp [alpha]
        grind
      have hprod_nn : 0 ≤ alpha * (alpha * (Deff * L2 - Sln * Sln) - z * Deff * L1 * L1) := by
        omega
      have hfin := nonneg_of_mul_pos halpha_pos hprod_nn
      exact Int.le_of_sub_nonneg hfin
