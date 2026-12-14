import Conjectures.Det
import Conjectures.Bounds

/-!
# Exact Global Optimality and Structural Rigidity on `I_6` for ALL `L ≥ 15`

Pure-integer proof (zero Mathlib, zero `Classical.choice` needed beyond `Init`):
Given `L ≥ 15`, `d ≠ 0`, `d B = U V` (`U : Mat 6 2`, `V : Mat 2 6`),
`L^2 I_6 = B + L^3 Ptilde + e`, and `frobSq e ≤ 4 L^2 + 2`:

1. `Bounds.i6_det_eq_L12` pins `det 6 (L^2 I_6 - e) = L^12` exactly.
2. `Det.adj_add_rank2_dvd` gives `L^9 ∣ adj (L^2 I_6 - e)` entrywise, producing integer matrices
   `W := adj M / L^9` and `Z := W - L I_6` satisfying `M W = L^3 I_6` and `L^2 Z = L e + e Z`.
3. `R := I_6 - Ptilde W` satisfies `(d L^3) R = U (V W)` and `R + Ptilde Z ≡ I_6 (mod L)`,
   so `det 6 (R + Ptilde Z) ≠ 0`, forcing `Z` to have `≥ 4` nonzero rows and `≥ 4` nonzero columns
   by `Det.det6_rank2_plus_sparse_{rows,cols}_zero`.
4. `Bounds.frobSq_Z_le_five`, `Bounds.frobSq_mul_le_three_of_deg2`, and `Bounds.frobSq_Z_ne_five`
   pin `frobSq Z = 4`, so `Z` is a signed partial injection of weight 4 on `Fin 6`.
5. An explicit cycle-annihilating vector `v` applied to `M (W v) = L^3 v` proves `Z` is acyclic,
   forcing `Z^5 = 0`, hence `L^2 e = L^3 Z - L^2 Z^2 + L Z^3 - Z^4`, hence `Z^4 = Z^3 = 0`
   and `e = L Z - Z^2`.
6. Acyclicity makes `Z` and `Z^2` entrywise disjoint, and pigeonhole (`4 + 4 - 6 = 2`) forces
   `frobSq (Z^2) ≥ 2`, yielding `frobSq e = 4 L^2 + frobSq (Z^2) ≥ 4 L^2 + 2` and exact rigidity!
-/

namespace Pilot3

open AletheiaSpec

/-! ### Basic Matrix Algebra & Modular Determinant Lemmas -/

theorem matMul_congr_left {n k m : Nat} {A A' : Mat n k} (B : Mat k m)
    (h : ∀ i t, A i t = A' i t) (i : Fin n) (j : Fin m) :
    matMul A B i j = matMul A' B i j := by
  simp only [matMul]; apply sumFin_congr; intro t; rw [h i t]

theorem matMul_congr_right {n k m : Nat} (A : Mat n k) {B B' : Mat k m}
    (h : ∀ t j, B t j = B' t j) (i : Fin n) (j : Fin m) :
    matMul A B i j = matMul A B' i j := by
  simp only [matMul]; apply sumFin_congr; intro t; rw [h t j]

theorem matMul_add_left {n k m : Nat} (A B : Mat n k) (C : Mat k m) (i : Fin n) (j : Fin m) :
    matMul (fun r t => A r t + B r t) C i j = matMul A C i j + matMul B C i j := by
  simp only [matMul]
  rw [sumFin_congr (fun t => Int.add_mul (A i t) (B i t) (C t j)), sumFin_add]

theorem matMul_sub_left {n k m : Nat} (A B : Mat n k) (C : Mat k m) (i : Fin n) (j : Fin m) :
    matMul (fun r t => A r t - B r t) C i j = matMul A C i j - matMul B C i j := by
  simp only [matMul]
  rw [sumFin_congr (fun t => Int.sub_mul (A i t) (B i t) (C t j)), sumFin_sub]

theorem matMul_add_right {n k m : Nat} (A : Mat n k) (B C : Mat k m) (i : Fin n) (j : Fin m) :
    matMul A (fun t c => B t c + C t c) i j = matMul A B i j + matMul A C i j := by
  simp only [matMul]
  rw [sumFin_congr (fun t => Int.mul_add (A i t) (B t j) (C t j)), sumFin_add]

theorem matMul_sub_right {n k m : Nat} (A : Mat n k) (B C : Mat k m) (i : Fin n) (j : Fin m) :
    matMul A (fun t c => B t c - C t c) i j = matMul A B i j - matMul A C i j := by
  simp only [matMul]
  rw [sumFin_congr (fun t => Int.mul_sub (A i t) (B t j) (C t j)), sumFin_sub]

theorem matMul_scale_left {n k m : Nat} (c : Int) (A : Mat n k) (B : Mat k m) (i : Fin n) (j : Fin m) :
    matMul (fun r t => c * A r t) B i j = c * matMul A B i j := by
  simp only [matMul, ← sumFin_mul_left]
  apply sumFin_congr; intro t; exact Int.mul_assoc c (A i t) (B t j)

theorem matMul_scale_right {n k m : Nat} (c : Int) (A : Mat n k) (B : Mat k m) (i : Fin n) (j : Fin m) :
    matMul A (fun t r => c * B t r) i j = c * matMul A B i j := by
  simp only [matMul, ← sumFin_mul_left]
  apply sumFin_congr; intro t; rw [Int.mul_left_comm (A i t) c (B t j)]

theorem dvd_sumFin {n : Nat} {L : Int} {f : Fin n → Int} (h : ∀ i, L ∣ f i) :
    L ∣ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    exact Int.dvd_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

/-- Modular congruence of determinants: if `L ∣ (A i j - B i j)` entrywise, then `L ∣ (det n A - det n B)`. -/
theorem det_sub_dvd {n : Nat} (L : Int) (A B : Mat n n)
    (h : ∀ i j, L ∣ (A i j - B i j)) :
    L ∣ (det n A - det n B) := by
  induction n with
  | zero => simp [det]
  | succ n ih =>
    simp only [det]
    rw [← sumFin_sub]
    apply dvd_sumFin
    intro j
    have hd1 : L ∣ (A 0 j - B 0 j) := h 0 j
    have hd2 : L ∣ (det n (minor A 0 j) - det n (minor B 0 j)) :=
      ih (minor A 0 j) (minor B 0 j) (fun a b => h _ _)
    have hsplit : signInt j.val * A 0 j * det n (minor A 0 j) - signInt j.val * B 0 j * det n (minor B 0 j) =
        signInt j.val * ((A 0 j - B 0 j) * det n (minor A 0 j) + B 0 j * (det n (minor A 0 j) - det n (minor B 0 j))) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub]
      rw [← Int.mul_assoc (signInt j.val) (A 0 j), ← Int.mul_assoc (signInt j.val) (B 0 j),
          ← Int.mul_assoc (signInt j.val) (B 0 j)]
      omega
    rw [hsplit]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.dvd_mul_of_dvd_left hd1) (Int.dvd_mul_of_dvd_right hd2))

theorem det_ne_zero_of_mod_id {n : Nat} (L : Int) (hL : L ≥ 2) (M : Mat n n)
    (h : ∀ i j, L ∣ (M i j - matId n i j)) :
    det n M ≠ 0 := by
  intro h0
  have hdvd := det_sub_dvd L M (matId n) h
  have hid : det n (matId n) = 1 := by
    have h1 := det_diag (fun _ : Fin n => (1 : Int))
    have hp1 : ∀ k : Nat, prodFin k (fun _ : Fin k => (1 : Int)) = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ m ihm => simp [prodFin, ihm]
    rw [hp1 n] at h1; exact h1
  rw [h0, hid] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hk_neg : L * (-k) = 1 := by rw [Int.mul_neg]; omega
  by_cases hpos : -k ≤ 0
  · have : L * (-k) ≤ 0 := by
      have : 0 ≤ L * k := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg]; omega
    omega
  · have : L * 1 ≤ L * (-k) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-! ### Row & Column Support Counting Helpers on `Fin 6` -/

def rowSq (Z : Mat 6 6) (i : Fin 6) : Int := sumFin 6 (fun j => Z i j * Z i j)
def colSq (Z : Mat 6 6) (j : Fin 6) : Int := sumFin 6 (fun i => Z i j * Z i j)

theorem rowSq_nonneg (Z : Mat 6 6) (i : Fin 6) : 0 ≤ rowSq Z i :=
  sumFin_nonneg (fun j => sq_nonneg (Z i j))

theorem colSq_nonneg (Z : Mat 6 6) (j : Fin 6) : 0 ≤ colSq Z j :=
  sumFin_nonneg (fun i => sq_nonneg (Z i j))

theorem frobSq_eq_sum_rowSq (Z : Mat 6 6) : frobSq Z = sumFin 6 (rowSq Z) := rfl

theorem frobSq_eq_sum_colSq (Z : Mat 6 6) : frobSq Z = sumFin 6 (colSq Z) := by
  unfold frobSq colSq; exact sumFin_comm _

theorem rowSq_eq_zero_iff (Z : Mat 6 6) (i : Fin 6) :
    rowSq Z i = 0 ↔ ∀ j, Z i j = 0 := by
  constructor
  · intro h0 j
    have hle : Z i j * Z i j ≤ rowSq Z i := by
      unfold rowSq
      have h1 : ∀ t : Fin 6, (if t = j then Z i j * Z i j else 0) ≤ Z i t * Z i t := by
        intro t; by_cases ht : t = j
        · subst ht; simp
        · simp [ht, sq_nonneg]
      have h2 := sumFin_le h1
      rw [sumFin_single] at h2; exact h2
    have hsq := sq_nonneg (Z i j)
    have h0' : Z i j * Z i j = 0 := by omega
    rcases Int.mul_eq_zero.mp h0' with h | h <;> exact h
  · intro hz
    unfold rowSq
    calc sumFin 6 (fun j => Z i j * Z i j)
        = sumFin 6 (fun _ => 0) := sumFin_congr (fun j => by rw [hz j]; rfl)
      _ = 0 := sumFin_zero 6

theorem colSq_eq_zero_iff (Z : Mat 6 6) (j : Fin 6) :
    colSq Z j = 0 ↔ ∀ i, Z i j = 0 := by
  constructor
  · intro h0 i
    have hle : Z i j * Z i j ≤ colSq Z j := by
      unfold colSq
      have h1 : ∀ t : Fin 6, (if t = i then Z i j * Z i j else 0) ≤ Z t j * Z t j := by
        intro t; by_cases ht : t = i
        · subst ht; simp
        · simp [ht, sq_nonneg]
      have h2 := sumFin_le h1
      rw [sumFin_single] at h2; exact h2
    have hsq := sq_nonneg (Z i j)
    have h0' : Z i j * Z i j = 0 := by omega
    rcases Int.mul_eq_zero.mp h0' with h | h <;> exact h
  · intro hz
    unfold colSq
    calc sumFin 6 (fun i => Z i j * Z i j)
        = sumFin 6 (fun _ => 0) := sumFin_congr (fun i => by rw [hz i]; rfl)
      _ = 0 := sumFin_zero 6

def rowActive (Z : Mat 6 6) (i : Fin 6) : Bool := decide (rowSq Z i ≠ 0)
def colActive (Z : Mat 6 6) (j : Fin 6) : Bool := decide (colSq Z j ≠ 0)

theorem sumFin_bool_eq_countP {n : Nat} (p : Fin n → Bool) :
    sumFin n (fun i => if p i then (1 : Int) else 0) = Int.ofNat ((List.finRange n).countP p) := by
  have hgen : ∀ (k : Nat) (hk : k ≤ n),
      sumFin k (fun i => if p ⟨i.val, by omega⟩ then (1 : Int) else 0) =
      Int.ofNat (((List.finRange n).take k).countP p) := by
    intro k
    induction k with
    | zero => intro _; simp [sumFin]
    | succ k ih =>
      intro hk
      have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
        have hlt : k < (List.finRange n).length := by rw [List.length_finRange]; exact hk
        rw [List.take_succ_eq_append_getElem hlt]
        simp [List.getElem_finRange]
      rw [htake, List.countP_append, List.countP_cons, List.countP_nil]
      simp only [sumFin]
      have hcast : sumFin k (fun i : Fin k => if p ⟨i.castSucc.val, by omega⟩ then (1 : Int) else 0) =
                   sumFin k (fun i : Fin k => if p ⟨i.val, by omega⟩ then (1 : Int) else 0) :=
        sumFin_congr (fun _ => rfl)
      rw [hcast, ih (by omega)]
      cases p ⟨k, hk⟩ <;> simp <;> omega
  have hfull := hgen n (Nat.le_refl n)
  rw [List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl n)] at hfull
  exact hfull

/-- If a predicate on `Fin 6` holds for `≤ 3` indices, we can exhibit `r0 r1 r2 : Fin 6` covering all of them. -/
theorem cover_le_three (p : Fin 6 → Bool) (h : (List.finRange 6).countP p ≤ 3) :
    ∃ r0 r1 r2 : Fin 6, ∀ i : Fin 6, i ≠ r0 → i ≠ r1 → i ≠ r2 → p i = false := by
  let L := (List.finRange 6).filter p
  have hlen : L.length ≤ 3 := by rw [← List.countP_eq_length_filter]; exact h
  have hmem : ∀ i : Fin 6, p i = true → i ∈ L := by
    intro i hi; exact List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
  match L with
  | [] =>
    refine ⟨0, 0, 0, fun i _ _ _ => ?_⟩
    cases hp : p i with
    | false => rfl
    | true => exact absurd (hmem i hp) (by simp)
  | [a] =>
    refine ⟨a, a, a, fun i h0 _ _ => ?_⟩
    cases hp : p i with
    | false => rfl
    | true =>
      have := hmem i hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      exact absurd this h0
  | [a, b] =>
    refine ⟨a, b, b, fun i h0 h1 _ => ?_⟩
    cases hp : p i with
    | false => rfl
    | true =>
      have := hmem i hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
  | [a, b, c] =>
    refine ⟨a, b, c, fun i h0 h1 h2 => ?_⟩
    cases hp : p i with
    | false => rfl
    | true =>
      have := hmem i hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact absurd rfl h2
  | a :: b :: c :: d :: rest =>
    simp at hlen

/-- Sum of a nonnegative function over `Fin 6` minus one entry `i0`. -/
theorem sumFin_ge_entry_plus_others {f : Fin 6 → Int} (hnn : ∀ i, 0 ≤ f i) (i0 : Fin 6)
    (hcnt : sumFin 6 (fun i => if f i ≠ 0 then (1 : Int) else 0) ≥ 4) :
    sumFin 6 f ≥ f i0 + 3 := by
  have hle : ∀ i : Fin 6, (if i = i0 then f i0 else if f i ≠ 0 then 1 else 0) ≤ f i := by
    intro i
    by_cases hi : i = i0
    · subst hi; simp
    · simp only [hi, ↓reduceIte]
      by_cases h0 : f i = 0
      · simp [h0]
      · have := hnn i; simp [h0]; omega
  have hsum := sumFin_le hle
  have hsplit : sumFin 6 (fun i => if i = i0 then f i0 else if f i ≠ 0 then 1 else 0) =
      f i0 + sumFin 6 (fun i => if f i ≠ 0 then (1 : Int) else 0) - (if f i0 ≠ 0 then 1 else 0) := by
    have hpt : ∀ i : Fin 6, (if i = i0 then f i0 else if f i ≠ 0 then 1 else 0) =
        (if i = i0 then f i0 - (if f i0 ≠ 0 then 1 else 0) else 0) + (if f i ≠ 0 then 1 else 0) := by
      intro i; by_cases hi : i = i0
      · subst hi; simp
      · simp [hi]
    rw [sumFin_congr hpt, sumFin_add, sumFin_single]; omega
  have h01 : (if f i0 ≠ 0 then (1 : Int) else 0) ≤ 1 := by split <;> omega
  omega

/-- Sum of a nonnegative function over `Fin 6` given two distinct indices `i1 ≠ i2`. -/
theorem sumFin_ge_two_entries_plus_others {f : Fin 6 → Int} (hnn : ∀ i, 0 ≤ f i) {i1 i2 : Fin 6}
    (hne : i1 ≠ i2) (hcnt : sumFin 6 (fun i => if f i ≠ 0 then (1 : Int) else 0) ≥ 4) :
    sumFin 6 f ≥ f i1 + f i2 + 2 := by
  have hle : ∀ i : Fin 6, (if i = i1 then f i1 else if i = i2 then f i2 else if f i ≠ 0 then 1 else 0) ≤ f i := by
    intro i
    by_cases h1 : i = i1
    · subst h1; simp
    · by_cases h2 : i = i2
      · subst h2; simp [h1]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h0 : f i = 0
        · simp [h0]
        · have := hnn i; simp [h0]; omega
  have hsum := sumFin_le hle
  have hsplit : sumFin 6 (fun i => if i = i1 then f i1 else if i = i2 then f i2 else if f i ≠ 0 then 1 else 0) =
      f i1 + f i2 + sumFin 6 (fun i => if f i ≠ 0 then (1 : Int) else 0)
      - (if f i1 ≠ 0 then 1 else 0) - (if f i2 ≠ 0 then 1 else 0) := by
    have hpt : ∀ i : Fin 6, (if i = i1 then f i1 else if i = i2 then f i2 else if f i ≠ 0 then 1 else 0) =
        (if i = i1 then f i1 - (if f i1 ≠ 0 then 1 else 0) else 0) +
        (if i = i2 then f i2 - (if f i2 ≠ 0 then 1 else 0) else 0) +
        (if f i ≠ 0 then 1 else 0) := by
      intro i; by_cases h1 : i = i1
      · subst h1; simp [hne]
      · by_cases h2 : i = i2
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_single, sumFin_single]; omega
  have h1 : (if f i1 ≠ 0 then (1 : Int) else 0) ≤ 1 := by split <;> omega
  have h2 : (if f i2 ≠ 0 then (1 : Int) else 0) ≤ 1 := by split <;> omega
  omega

/-- If `frobSq Z ≤ 5` and `Z` has `≥ 4` nonzero rows, then every entry `Z i j ∈ {-1, 0, 1}`. -/
theorem entries_pm1_of_frobSq_le5 (Z : Mat 6 6) (hZ : frobSq Z ≤ 5)
    (hrows : sumFin 6 (fun i => if rowSq Z i ≠ 0 then (1 : Int) else 0) ≥ 4) :
    ∀ i j, Z i j = 0 ∨ Z i j = 1 ∨ Z i j = -1 := by
  intro i0 j0
  if h0 : Z i0 j0 = 0 then exact Or.inl h0
  else if h1 : Z i0 j0 = 1 then exact Or.inr (Or.inl h1)
  else if hm1 : Z i0 j0 = -1 then exact Or.inr (Or.inr hm1)
  else
  exfalso
  have hsq4 : Z i0 j0 * Z i0 j0 ≥ 4 := by
    have ha : iabs (Z i0 j0) ≥ 2 := by unfold iabs; split <;> omega
    have hmul := mul_le_mul_nonneg (by omega) (by omega) ha ha
    rw [iabs_sq] at hmul; omega
  have hrow_ge : rowSq Z i0 ≥ 4 := by
    unfold rowSq
    have hle : ∀ j : Fin 6, (if j = j0 then Z i0 j0 * Z i0 j0 else 0) ≤ Z i0 j * Z i0 j := by
      intro j; by_cases hj : j = j0
      · subst hj; simp
      · simp [hj, sq_nonneg]
    have hs := sumFin_le hle
    rw [sumFin_single] at hs; omega
  have htot := sumFin_ge_entry_plus_others (rowSq_nonneg Z) i0 hrows
  rw [← frobSq_eq_sum_rowSq] at htot
  omega

/-! ### Cycle Killer for Signed Partial Injections (`M (L I_6 + Z) = L^3 I_6`, `L ≥ 15`) -/

/-- A signed partial injection on `Fin 6`: entries in `{-1, 0, 1}`, at most one nonzero per row and per col. -/
structure SignedPartialInj (Z : Mat 6 6) : Prop where
  val_pm1 : ∀ i j, Z i j = 0 ∨ Z i j = 1 ∨ Z i j = -1
  row_uniq : ∀ i j1 j2, Z i j1 ≠ 0 → Z i j2 ≠ 0 → j1 = j2
  col_uniq : ∀ i1 i2 j, Z i1 j ≠ 0 → Z i2 j ≠ 0 → i1 = i2

theorem signedPartialInj_of_frobSq_eq4 (Z : Mat 6 6) (hZ4 : frobSq Z = 4)
    (hrows : sumFin 6 (fun i => if rowSq Z i ≠ 0 then (1 : Int) else 0) ≥ 4)
    (hcols : sumFin 6 (fun j => if colSq Z j ≠ 0 then (1 : Int) else 0) ≥ 4) :
    SignedPartialInj Z := by
  have hpm1 := entries_pm1_of_frobSq_le5 Z (by omega) hrows
  have hrow1 : ∀ i, rowSq Z i ≤ 1 := by
    intro i; have := sumFin_ge_entry_plus_others (rowSq_nonneg Z) i hrows
    rw [← frobSq_eq_sum_rowSq] at this; omega
  have hcol1 : ∀ j, colSq Z j ≤ 1 := by
    intro j; have := sumFin_ge_entry_plus_others (colSq_nonneg Z) j hcols
    rw [← frobSq_eq_sum_colSq] at this; omega
  refine ⟨hpm1, ?_, ?_⟩
  · intro i j1 j2 h1 h2
    if heq : j1 = j2 then exact heq
    else
    exfalso
    have hs1 : Z i j1 * Z i j1 = 1 := by rcases hpm1 i j1 with h|h|h <;> simp [h] at h1 ⊢
    have hs2 : Z i j2 * Z i j2 = 1 := by rcases hpm1 i j2 with h|h|h <;> simp [h] at h2 ⊢
    have hle : ∀ j : Fin 6, (if j = j1 then 1 else if j = j2 then 1 else 0) ≤ Z i j * Z i j := by
      intro j; by_cases hj1 : j = j1
      · subst hj1; simp [hs1]
      · by_cases hj2 : j = j2
        · subst hj2; simp [hj1, hs2]
        · simp [hj1, hj2, sq_nonneg]
    have hsum := sumFin_le hle
    have h2' : sumFin 6 (fun j => if j = j1 then (1 : Int) else if j = j2 then 1 else 0) = 2 := by
      have hpt : ∀ j : Fin 6, (if j = j1 then (1 : Int) else if j = j2 then 1 else 0) =
          (if j = j1 then 1 else 0) + (if j = j2 then 1 else 0) := by
        intro j; by_cases hj1 : j = j1
        · subst hj1; simp [heq]
        · by_cases hj2 : j = j2
          · subst hj2; simp [hj1]
          · simp [hj1, hj2]
      rw [sumFin_congr hpt, sumFin_add, sumFin_single, sumFin_single]; rfl
    have hr := hrow1 i; unfold rowSq at hr; omega
  · intro i1 i2 j h1 h2
    if heq : i1 = i2 then exact heq
    else
    exfalso
    have hs1 : Z i1 j * Z i1 j = 1 := by rcases hpm1 i1 j with h|h|h <;> simp [h] at h1 ⊢
    have hs2 : Z i2 j * Z i2 j = 1 := by rcases hpm1 i2 j with h|h|h <;> simp [h] at h2 ⊢
    have hle : ∀ i : Fin 6, (if i = i1 then 1 else if i = i2 then 1 else 0) ≤ Z i j * Z i j := by
      intro i; by_cases hi1 : i = i1
      · subst hi1; simp [hs1]
      · by_cases hi2 : i = i2
        · subst hi2; simp [hi1, hs2]
        · simp [hi1, hi2, sq_nonneg]
    have hsum := sumFin_le hle
    have h2' : sumFin 6 (fun i => if i = i1 then (1 : Int) else if i = i2 then 1 else 0) = 2 := by
      have hpt : ∀ i : Fin 6, (if i = i1 then (1 : Int) else if i = i2 then 1 else 0) =
          (if i = i1 then 1 else 0) + (if i = i2 then 1 else 0) := by
        intro i; by_cases hi1 : i = i1
        · subst hi1; simp [heq]
        · by_cases hi2 : i = i2
          · subst hi2; simp [hi1]
          · simp [hi1, hi2]
      rw [sumFin_congr hpt, sumFin_add, sumFin_single, sumFin_single]; rfl
    have hc := hcol1 j; unfold colSq at hc; omega

/-- If `(σ * L^m + ε) * q = L^3` with `σ, ε ∈ {-1, 1}`, `m ≥ 1`, and `L ≥ 15`, contradiction! -/
theorem not_cycle_factor_dvd_L3 (L : Int) (hL : L ≥ 15) (m : Nat) (hm : m ≥ 1)
    (σ ε q : Int) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1)
    (heq : (σ * powInt L m + ε) * q = L * L * L) : False := by
  have hLm_dvd : L ∣ powInt L m := by
    cases m with
    | zero => omega
    | succ m' => rw [powInt]; exact Int.dvd_mul_left (powInt L m') L
  have hstep : ∀ (x a : Int), (σ * powInt L m + ε) * x = L * a → L ∣ x := by
    intro x a hxa
    have h1 : ε * x = L * a - (σ * powInt L m) * x := by
      rw [Int.add_mul] at hxa; omega
    have hd1 : L ∣ ε * x := by
      rw [h1]
      apply Int.dvd_sub (Int.dvd_mul_right L a)
      rcases hLm_dvd with ⟨t, ht⟩
      refine ⟨σ * t * x, ?_⟩
      rw [ht, Int.mul_left_comm σ L t, Int.mul_assoc L (σ * t) x]
    rcases hε with rfl | rfl
    · simpa using hd1
    · rcases hd1 with ⟨r, hr⟩
      exact ⟨-r, by rw [Int.mul_neg]; omega⟩
  have hq1 : L ∣ q := hstep q (L * L) (by rw [heq, Int.mul_assoc])
  rcases hq1 with ⟨q1, rfl⟩
  have heq1 : (σ * powInt L m + ε) * q1 = L * L := by
    have hmul : L * ((σ * powInt L m + ε) * q1) = L * (L * L) := by
      rw [Int.mul_left_comm L (σ * powInt L m + ε) q1, ← Int.mul_assoc (σ * powInt L m + ε) L q1,
          Int.mul_assoc (σ * powInt L m + ε) L q1, heq, Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_left (by omega : L ≠ 0) hmul
  have hq2 : L ∣ q1 := hstep q1 L heq1
  rcases hq2 with ⟨q2, rfl⟩
  have heq2 : (σ * powInt L m + ε) * q2 = L := by
    have hmul : L * ((σ * powInt L m + ε) * q2) = L * L := by
      rw [Int.mul_left_comm L (σ * powInt L m + ε) q2, heq1]
    exact Int.eq_of_mul_eq_mul_left (by omega : L ≠ 0) hmul
  have hq3 : L ∣ q2 := hstep q2 1 (by rw [Int.mul_one]; exact heq2)
  rcases hq3 with ⟨q3, rfl⟩
  have heq3 : (σ * powInt L m + ε) * q3 = 1 := by
    have hmul : L * ((σ * powInt L m + ε) * q3) = L * 1 := by
      rw [Int.mul_one, Int.mul_left_comm L (σ * powInt L m + ε) q3, heq2]
    exact Int.eq_of_mul_eq_mul_left (by omega : L ≠ 0) hmul
  -- Now `iabs (σ * L^m + ε) ≥ L^m - 1 ≥ 14`, so it cannot divide `1`!
  have hLm_ge : powInt L m ≥ 15 := by
    cases m with
    | zero => omega
    | succ m' =>
      rw [powInt]
      have h1 : powInt L m' ≥ 1 := powInt_pos (by omega) m'
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ L)
      omega
  have hbig : iabs (σ * powInt L m + ε) ≥ 14 := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> unfold iabs <;> split <;> omega
  have hq3_ne : q3 ≠ 0 := by intro h; rw [h, Int.mul_zero] at heq3; omega
  have hq3_abs : iabs q3 ≥ 1 := by unfold iabs; split <;> omega
  have hprod_abs : iabs ((σ * powInt L m + ε) * q3) = 1 := by rw [heq3]; decide
  rw [iabs_mul] at hprod_abs
  have hmul := mul_le_mul_nonneg (by omega) (by omega) hbig hq3_abs
  omega

/-- The 10-line explicit cycle-vector killer: if `Z` is a signed partial injection and
    `M (L I_6 + Z) = L^3 I_6` with `L ≥ 15`, then `Z` has NO simple cycle of length `m ≥ 1`! -/
theorem no_simple_cycle (L : Int) (hL : L ≥ 15) (M Z : Mat 6 6)
    (hspi : SignedPartialInj Z)
    (hMW : ∀ i j, matMul M (fun a b => L * matId 6 a b + Z a b) i j = L * L * L * matId 6 i j)
    (m : Nat) (hm : m ≥ 1) (c : Fin m → Fin 6)
    (hc_inj : ∀ a b : Fin m, c a = c b → a = b)
    (hc_edge : ∀ k : Fin m, Z (c k) (c ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ≠ 0) :
    False := by
  let W : Mat 6 6 := fun a b => L * matId 6 a b + Z a b
  -- Recursive sign prefix `s(k)` and value `val(k) = s(k) * L^k`:
  -- `s(0) = 1`, `s(k+1) = - Z(c_k, c_{k+1}) * s(k)`
  let sgnRec : Nat → Int := Nat.rec 1 (fun k prev =>
    if hk : k < m then -(Z (c ⟨k, hk⟩) (c ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩)) * prev else prev)
  have hsgn_pm1 : ∀ k : Nat, sgnRec k = 1 ∨ sgnRec k = -1 := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      change (if hk : k < m then -(Z (c ⟨k, hk⟩) (c ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩)) * sgnRec k else sgnRec k) = 1 ∨
             (if hk : k < m then -(Z (c ⟨k, hk⟩) (c ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩)) * sgnRec k else sgnRec k) = -1
      by_cases hk : k < m
      · simp only [hk, ↓reduceDIte]
        have hz := hspi.val_pm1 (c ⟨k, hk⟩) (c ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩)
        have hne := hc_edge ⟨k, hk⟩
        rcases hz with h | h | h
        · exact absurd h hne
        · rcases ih with h' | h' <;> rw [h, h'] <;> decide
        · rcases ih with h' | h' <;> rw [h, h'] <;> decide
      · simp only [hk, ↓reduceDIte]; exact ih
  let vVal (k : Nat) : Int := sgnRec k * powInt L k
  -- Find index `k : Fin m` such that `c k = x`, if any:
  let findIdx (x : Fin 6) : Option (Fin m) := (List.finRange m).find? (fun k => c k == x)
  have hfind_some : ∀ (x : Fin 6) (k : Fin m), findIdx x = some k ↔ c k = x := by
    intro x k
    constructor
    · intro h
      have hpred := List.find?_some h
      exact beq_iff_eq.mp hpred
    · intro hck
      cases hf : findIdx x with
      | none =>
        have hnone := List.find?_eq_none.mp hf k (List.mem_finRange k)
        simp [hck] at hnone
      | some k' =>
        have hpred := List.find?_some hf
        have hck' : c k' = x := beq_iff_eq.mp hpred
        have heq : k' = k := hc_inj k' k (hck'.trans hck.symm)
        rw [heq]
  have hfind_none : ∀ (x : Fin 6), findIdx x = none ↔ ∀ k : Fin m, c k ≠ x := by
    intro x
    constructor
    · intro h k hck
      have := (hfind_some x k).mpr hck
      rw [h] at this; cases this
    · intro hall
      apply List.find?_eq_none.mpr
      intro k _
      simp [hall k]
  let v : Fin 6 → Int := fun x =>
    match findIdx x with
    | none => 0
    | some k => vVal k.val
  have hv_c : ∀ k : Fin m, v (c k) = vVal k.val := by
    intro k; simp only [v, (hfind_some (c k) k).mpr rfl]
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let nextK (k : Fin m) : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let epsLast : Int := Z (c lastIdx) (c ⟨0, by omega⟩)
  have hepsLast_eq : nextK lastIdx = ⟨0, by omega⟩ := by
    apply Fin.ext; simp only [nextK, lastIdx]
    have : m - 1 + 1 = m := by omega
    rw [this, Nat.mod_self]
  have hepsLast_pm1 : epsLast = 1 ∨ epsLast = -1 := by
    have hz := hspi.val_pm1 (c lastIdx) (c ⟨0, by omega⟩)
    have hne := hc_edge lastIdx
    rw [show (⟨(lastIdx.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ from hepsLast_eq] at hne
    rcases hz with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h
  -- Compute `(W * v)_i = sumFin 6 (fun j => W i j * v j)` for every `i : Fin 6`!
  let rhsLast : Int := sgnRec (m - 1) * powInt L m + epsLast
  have hWv : ∀ i : Fin 6, sumFin 6 (fun j => W i j * v j) = if i = c lastIdx then rhsLast else 0 := by
    intro i
    -- Split `W i j = L * matId 6 i j + Z i j`:
    have hsplit : sumFin 6 (fun j => W i j * v j) = L * v i + sumFin 6 (fun j => Z i j * v j) := by
      have h1 : ∀ j, W i j * v j = (if j = i then L * v i else 0) + Z i j * v j := by
        intro j; simp only [W, Int.add_mul]
        congr 1
        by_cases hj : j = i
        · subst hj; simp [matId]
        · have hv : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          simp [matId, hj, hv]
      rw [sumFin_congr h1, sumFin_add, sumFin_single]
    rw [hsplit]
    cases hf : findIdx i with
    | none =>
      have hnotC : ∀ k : Fin m, c k ≠ i := (hfind_none i).mp hf
      have hne_last : i ≠ c lastIdx := fun h => hnotC lastIdx h.symm
      simp only [v, hf, Int.mul_zero, Int.zero_add, hne_last, ↓reduceIte]
      -- For every `j`, `Z i j * v j = 0`: if `v j ≠ 0`, `j = c k`, so `j` has an in-edge from `c ((k + m - 1) % m) ∈ C`,
      -- hence by `col_uniq`, `i = c ((k + m - 1) % m)`, contradicting `hnotC`!
      calc sumFin 6 (fun j => Z i j * v j)
          = sumFin 6 (fun _ => 0) := by
            apply sumFin_congr; intro j
            cases hfj : findIdx j with
            | none => simp [v, hfj]
            | some k =>
              have hck : c k = j := (hfind_some j k).mp hfj
              if hZ0 : Z i j = 0 then rw [hZ0, Int.zero_mul]
              else
              exfalso
              let prevK : Fin m := ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
              have hnext_prev : (prevK.val + 1) % m = k.val := by
                have hklt := k.isLt
                simp only [prevK]
                by_cases hk0 : k.val = 0
                · have h1 : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hk0, h1, show m - 1 + 1 = m by omega, Nat.mod_self]
                · have h1 : (k.val + m - 1) % m = k.val - 1 := by
                    have h2 : k.val + m - 1 = (k.val - 1) + m := by omega
                    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h1, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hklt]
              have hedge_prev : Z (c prevK) j ≠ 0 := by
                have he := hc_edge prevK
                have heq : (⟨(prevK.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k := Fin.ext hnext_prev
                rw [heq, hck] at he; exact he
              have hi_eq : i = c prevK := hspi.col_uniq i (c prevK) j hZ0 hedge_prev
              exact hnotC prevK hi_eq.symm
        _ = 0 := sumFin_zero 6
    | some k =>
      have hck : c k = i := (hfind_some i k).mp hf
      subst hck
      -- Unique nonzero in row `c k` of `Z` is `c (nextK k)`!
      have hrow_sum : sumFin 6 (fun j => Z (c k) j * v j) = Z (c k) (c (nextK k)) * v (c (nextK k)) := by
        have hpt : ∀ j : Fin 6, Z (c k) j * v j = if j = c (nextK k) then Z (c k) (c (nextK k)) * v (c (nextK k)) else 0 := by
          intro j; by_cases hj : j = c (nextK k)
          · subst hj; simp
          · simp only [hj, ↓reduceIte]
            if hZ0 : Z (c k) j = 0 then rw [hZ0, Int.zero_mul]
            else exact absurd (hspi.row_uniq (c k) j (c (nextK k)) hZ0 (hc_edge k)) hj
        rw [sumFin_congr hpt, sumFin_single]
      rw [hrow_sum, hv_c k, hv_c (nextK k)]
      by_cases hklast : k = lastIdx
      · subst hklast
        simp only [↓reduceIte, hepsLast_eq]
        have hv0 : vVal 0 = 1 := rfl
        have hLmul : L * vVal (m - 1) = sgnRec (m - 1) * powInt L m := by
          simp only [vVal]
          have hpow : powInt L m = powInt L (m - 1) * L := by
            cases m with
            | zero => omega
            | succ m' => rfl
          rw [hpow, Int.mul_comm L (sgnRec (m - 1) * powInt L (m - 1)), Int.mul_assoc]
        show L * vVal lastIdx.val + Z (c lastIdx) (c ⟨0, by omega⟩) * vVal 0 = rhsLast
        rw [show lastIdx.val = m - 1 from rfl, hLmul, hv0, Int.mul_one]
      · have hne : c k ≠ c lastIdx := fun h => hklast (hc_inj k lastIdx h)
        simp only [hne, ↓reduceIte]
        have hklt : k.val + 1 < m := by
          have hne_val : k.val ≠ m - 1 := fun hv => hklast (Fin.ext hv)
          omega
        have hnext_val : (nextK k).val = k.val + 1 := Nat.mod_eq_of_lt hklt
        rw [hnext_val]
        -- `vVal (k.val + 1) = -(Z (c k) (c (nextK k))) * sgnRec k.val * (powInt L k.val * L)`!
        have hs_step : sgnRec (k.val + 1) = -(Z (c k) (c (nextK k))) * sgnRec k.val := by
          simp only [sgnRec, k.isLt, ↓reduceDIte]; rfl
        have hzsq : Z (c k) (c (nextK k)) * Z (c k) (c (nextK k)) = 1 := by
          rcases hspi.val_pm1 (c k) (c (nextK k)) with h | h | h
          · exact absurd h (hc_edge k)
          · simp [h]
          · simp [h]
        simp only [vVal, hs_step, powInt]
        have hterm : Z (c k) (c (nextK k)) * (-(Z (c k) (c (nextK k))) * sgnRec k.val * (powInt L k.val * L)) =
                     -(L * (sgnRec k.val * powInt L k.val)) := by
          rw [Int.neg_mul, Int.neg_mul, Int.mul_neg]
          congr 1
          rw [← Int.mul_assoc (Z (c k) (c (nextK k))), ← Int.mul_assoc (Z (c k) (c (nextK k))), hzsq, Int.one_mul]
          rw [Int.mul_comm L, Int.mul_assoc]
        rw [hterm]; omega
  -- Now evaluate coordinate `c 0` of `M * (W * v) = (M * W) * v = L^3 * v`!
  let c0 : Fin 6 := c ⟨0, by omega⟩
  have hLHS : sumFin 6 (fun i => M c0 i * sumFin 6 (fun j => W i j * v j)) = M c0 (c lastIdx) * rhsLast := by
    have hpt : ∀ i : Fin 6, M c0 i * sumFin 6 (fun j => W i j * v j) =
        if i = c lastIdx then M c0 (c lastIdx) * rhsLast else 0 := by
      intro i; rw [hWv i]; by_cases h : i = c lastIdx <;> simp [h]
    rw [sumFin_congr hpt, sumFin_single]
  have hRHS : sumFin 6 (fun i => M c0 i * sumFin 6 (fun j => W i j * v j)) = L * L * L := by
    have h1 : sumFin 6 (fun i => M c0 i * sumFin 6 (fun j => W i j * v j)) =
              sumFin 6 (fun i => sumFin 6 (fun j => M c0 i * W i j * v j)) := by
      apply sumFin_congr; intro i; rw [← sumFin_mul_left]
      apply sumFin_congr; intro j; exact (Int.mul_assoc (M c0 i) (W i j) (v j)).symm
    rw [h1, sumFin_comm]
    have h2 : ∀ j : Fin 6, sumFin 6 (fun i => M c0 i * W i j * v j) =
        if j = c0 then L * L * L * v c0 else 0 := by
      intro j
      rw [sumFin_mul_right (fun i => M c0 i * W i j) (v j)]
      have hMWj : sumFin 6 (fun i => M c0 i * W i j) = L * L * L * matId 6 c0 j := hMW c0 j
      rw [hMWj]
      by_cases hj : j = c0
      · subst hj; simp [matId]
      · have hv : c0.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [matId, hj, hv]
    rw [sumFin_congr h2, sumFin_single]
    have hv0 : v c0 = 1 := by
      show v (c ⟨0, by omega⟩) = 1
      rw [hv_c ⟨0, by omega⟩]; rfl
    rw [hv0, Int.mul_one]
  have hdiv : rhsLast * M c0 (c lastIdx) = L * L * L := by
    rw [Int.mul_comm, ← hLHS, hRHS]
  exact not_cycle_factor_dvd_L3 L hL m hm (sgnRec (m - 1)) epsLast (M c0 (c lastIdx))
    (hsgn_pm1 (m - 1)) hepsLast_pm1 hdiv

/-! ### Acyclicity Consequences: `Z^5 = 0`, `Z^k` Entries in `{-1, 0, 1}`, Disjointness, Pigeonhole -/

/-- Any matrix power `Z^k` of a signed partial injection is still a signed partial injection! -/
def matPow6 (Z : Mat 6 6) : Nat → Mat 6 6
  | 0 => matId 6
  | k + 1 => matMul (matPow6 Z k) Z

theorem signedPartialInj_matPow6 (Z : Mat 6 6) (hspi : SignedPartialInj Z) (k : Nat) :
    SignedPartialInj (matPow6 Z k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i j; simp only [matPow6, matId]; split <;> simp
    · intro i j1 j2 h1 h2; simp only [matPow6, matId] at h1 h2
      by_cases e1 : i.val = j1.val
      · by_cases e2 : i.val = j2.val
        · exact Fin.ext (e1.symm.trans e2)
        · simp [e2] at h2
      · simp [e1] at h1
    · intro i1 i2 j h1 h2; simp only [matPow6, matId] at h1 h2
      by_cases e1 : i1.val = j.val
      · by_cases e2 : i2.val = j.val
        · exact Fin.ext (e1.trans e2.symm)
        · simp [e2] at h2
      · simp [e1] at h1
  | succ k ih =>
    -- Helper: if `A` and `Z` are signed partial injections, then `(A * Z) i j` has at most one nonzero summand!
    have hmul_val : ∀ (A : Mat 6 6), SignedPartialInj A → ∀ i j : Fin 6,
        (∃ t : Fin 6, A i t ≠ 0 ∧ Z t j ≠ 0 ∧ matMul A Z i j = A i t * Z t j) ∨ matMul A Z i j = 0 := by
      intro A hA i j
      by_cases hex : ∃ t : Fin 6, A i t ≠ 0 ∧ Z t j ≠ 0
      · rcases hex with ⟨t0, hA0, hZ0⟩
        left; refine ⟨t0, hA0, hZ0, ?_⟩
        simp only [matMul]
        have hpt : ∀ t : Fin 6, A i t * Z t j = if t = t0 then A i t0 * Z t0 j else 0 := by
          intro t; by_cases ht : t = t0
          · subst ht; simp
          · simp only [ht, ↓reduceIte]
            if hAt : A i t = 0 then rw [hAt, Int.zero_mul]
            else exact absurd (hA.row_uniq i t t0 hAt hA0) ht
        rw [sumFin_congr hpt, sumFin_single]
      · right; simp only [matMul]
        calc sumFin 6 (fun t => A i t * Z t j)
            = sumFin 6 (fun _ => 0) := by
              apply sumFin_congr; intro t
              if hAt : A i t = 0 then rw [hAt, Int.zero_mul]
              else if hZt : Z t j = 0 then rw [hZt, Int.mul_zero]
              else exact absurd ⟨t, hAt, hZt⟩ hex
          _ = 0 := sumFin_zero 6
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      show matMul (matPow6 Z k) Z i j = 0 ∨ matMul (matPow6 Z k) Z i j = 1 ∨ matMul (matPow6 Z k) Z i j = -1
      rcases hmul_val (matPow6 Z k) ih i j with ⟨t, _, _, hval⟩ | h0
      · rw [hval]
        rcases ih.val_pm1 i t with h1 | h1 | h1 <;> rcases hspi.val_pm1 t j with h2 | h2 | h2 <;> simp [h1, h2]
      · exact Or.inl h0
    · intro i j1 j2 h1 h2
      rcases hmul_val (matPow6 Z k) ih i j1 with ⟨t1, hA1, hZ1, _⟩ | hz1
      · rcases hmul_val (matPow6 Z k) ih i j2 with ⟨t2, hA2, hZ2, _⟩ | hz2
        · have ht : t1 = t2 := ih.row_uniq i t1 t2 hA1 hA2
          subst ht; exact hspi.row_uniq t1 j1 j2 hZ1 hZ2
        · exact absurd hz2 h2
      · exact absurd hz1 h1
    · intro i1 i2 j h1 h2
      rcases hmul_val (matPow6 Z k) ih i1 j with ⟨t1, hA1, hZ1, _⟩ | hz1
      · rcases hmul_val (matPow6 Z k) ih i2 j with ⟨t2, hA2, hZ2, _⟩ | hz2
        · have ht : t1 = t2 := hspi.col_uniq t1 t2 j hZ1 hZ2
          subst ht; exact ih.col_uniq i1 i2 t1 hA1 hA2
        · exact absurd hz2 h2
      · exact absurd hz1 h1

/-- From a nonzero entry of `matMul A B`, extract a witness `t : Fin 6` with `A i t ≠ 0` and `B t j ≠ 0`. -/
theorem exists_of_matMul_ne_zero {A B : Mat 6 6} {i j : Fin 6} (h : matMul A B i j ≠ 0) :
    ∃ t : Fin 6, A i t ≠ 0 ∧ B t j ≠ 0 := by
  by_cases hex : ∃ t : Fin 6, A i t ≠ 0 ∧ B t j ≠ 0
  · exact hex
  · exfalso; apply h
    simp only [matMul]
    calc sumFin 6 (fun t => A i t * B t j)
        = sumFin 6 (fun _ => 0) := by
          apply sumFin_congr; intro t
          if h1 : A i t = 0 then rw [h1, Int.zero_mul]
          else if h2 : B t j = 0 then rw [h2, Int.mul_zero]
          else exact absurd ⟨t, h1, h2⟩ hex
      _ = 0 := sumFin_zero 6

/-- Extract a minimal simple cycle from ANY directed walk `w : Fin (r + 1) → Fin 6` with a repeated vertex! -/
theorem simple_cycle_of_walk_repeat (Z : Mat 6 6)
    (r : Nat) (w : Fin (r + 1) → Fin 6)
    (hw_edge : ∀ k : Fin r, Z (w k.castSucc) (w k.succ) ≠ 0)
    (a b : Fin (r + 1)) (hab : a.val < b.val) (heq : w a = w b) :
    ∃ (m : Nat) (_ : m ≥ 1) (c : Fin m → Fin 6),
      (∀ x y : Fin m, c x = c y → x = y) ∧
      (∀ k : Fin m, Z (c k) (c ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ≠ 0) := by
  -- Strong induction on the gap `d = b.val - a.val ≥ 1`!
  have hgen : ∀ (d : Nat), d ≥ 1 →
      ∀ (a b : Fin (r + 1)), b.val - a.val = d → a.val < b.val → w a = w b →
        ∃ (m : Nat) (_ : m ≥ 1) (c : Fin m → Fin 6),
          (∀ x y : Fin m, c x = c y → x = y) ∧
          (∀ k : Fin m, Z (c k) (c ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ≠ 0) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd a b hdiff hlt heq'
      let c : Fin d → Fin 6 := fun k => w ⟨a.val + k.val, by omega⟩
      by_cases hinj : ∀ x y : Fin d, c x = c y → x = y
      · refine ⟨d, hd, c, hinj, ?_⟩
        intro k
        by_cases hk : k.val + 1 < d
        · have hmod : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt hk
          have he := hw_edge ⟨a.val + k.val, by omega⟩
          have h1 : (⟨a.val + k.val, by omega⟩ : Fin r).castSucc = ⟨a.val + k.val, by omega⟩ := rfl
          have h2 : (⟨a.val + k.val, by omega⟩ : Fin r).succ = ⟨a.val + (k.val + 1), by omega⟩ := by
            apply Fin.ext; simp; omega
          rw [h1, h2] at he
          simpa [c, hmod] using he
        · have hkeq : k.val + 1 = d := by omega
          have hmod : (k.val + 1) % d = 0 := by rw [hkeq, Nat.mod_self]
          have he := hw_edge ⟨a.val + k.val, by omega⟩
          have h1 : (⟨a.val + k.val, by omega⟩ : Fin r).castSucc = ⟨a.val + k.val, by omega⟩ := rfl
          have h2 : (⟨a.val + k.val, by omega⟩ : Fin r).succ = b := by
            apply Fin.ext; simp; omega
          rw [h1, h2, ← heq'] at he
          simpa [c, hmod] using he
      · -- There exist `x ≠ y` in `Fin d` with `c x = c y`, giving a strictly smaller gap!
        have hex : ∃ x y : Fin d, x.val < y.val ∧ c x = c y := by
          -- Finite search over `Fin d × Fin d` (no Classical needed!):
          by_cases hsearch : ∃ x : Fin d, ∃ y : Fin d, x.val < y.val ∧ c x = c y
          · exact hsearch
          · exfalso; apply hinj; intro x y hxy
            by_cases hlt' : x.val < y.val
            · exact absurd ⟨x, y, hlt', hxy⟩ hsearch
            · by_cases hgt' : y.val < x.val
              · exact absurd ⟨y, x, hgt', hxy.symm⟩ hsearch
              · exact Fin.ext (by omega)
        rcases hex with ⟨x, y, hxy_lt, hxy_eq⟩
        let a' : Fin (r + 1) := ⟨a.val + x.val, by omega⟩
        let b' : Fin (r + 1) := ⟨a.val + y.val, by omega⟩
        exact ih (y.val - x.val) (by omega) (by omega) a' b' (by simp [a', b']; omega) (by simp [a', b']; omega) hxy_eq
  exact hgen (b.val - a.val) (by omega) a b rfl hab heq

/-- If `Z` is an acyclic signed partial injection with `frobSq Z = 4`, then `Z^5 = 0`! -/
theorem matPow6_five_eq_zero (L : Int) (hL : L ≥ 15) (M Z : Mat 6 6)
    (hspi : SignedPartialInj Z) (hZ4 : frobSq Z = 4)
    (hMW : ∀ i j, matMul M (fun a b => L * matId 6 a b + Z a b) i j = L * L * L * matId 6 i j) :
    ∀ i j : Fin 6, matPow6 Z 5 i j = 0 := by
  intro i0 i5
  if h0 : matPow6 Z 5 i0 i5 = 0 then exact h0
  else
  exfalso
  -- Extract 5-step walk `i0 → i1 → i2 → i3 → i4 → i5`!
  rcases exists_of_matMul_ne_zero h0 with ⟨i4, h4, he4⟩
  rcases exists_of_matMul_ne_zero h4 with ⟨i3, h3, he3⟩
  rcases exists_of_matMul_ne_zero h3 with ⟨i2, h2, he2⟩
  rcases exists_of_matMul_ne_zero h2 with ⟨i1, h1, he1⟩
  have he0 : Z i0 i1 ≠ 0 := by
    have hm : matPow6 Z 1 i0 i1 = Z i0 i1 := matMul_id_left Z i0 i1
    rw [hm] at h1; exact h1
  let w : Fin 6 → Fin 6 := fun k =>
    match k.val with
    | 0 => i0
    | 1 => i1
    | 2 => i2
    | 3 => i3
    | 4 => i4
    | _ => i5
  have hw_edge : ∀ k : Fin 5, Z (w k.castSucc) (w k.succ) ≠ 0 := by
    intro ⟨v, hv⟩
    match v with
    | 0 => exact he0
    | 1 => exact he1
    | 2 => exact he2
    | 3 => exact he3
    | 4 => exact he4
  -- All 5 vertices `i0, i1, i2, i3, i4` are active rows of `Z`, so they cannot all be distinct (since `frobSq Z = 4`)!
  have hactive : ∀ k : Fin 5, rowSq Z (w k.castSucc) ≥ 1 := by
    intro k
    have he := hw_edge k
    have hsq : Z (w k.castSucc) (w k.succ) * Z (w k.castSucc) (w k.succ) ≥ 1 := by
      rcases hspi.val_pm1 (w k.castSucc) (w k.succ) with h | h | h
      · exact absurd h he
      · simp [h]
      · simp [h]
    unfold rowSq
    have hle : ∀ j : Fin 6, (if j = w k.succ then 1 else 0) ≤ Z (w k.castSucc) j * Z (w k.castSucc) j := by
      intro j; by_cases hj : j = w k.succ
      · subst hj; simp [hsq]
      · simp [hj, sq_nonneg]
    have hs := sumFin_le hle
    rw [sumFin_single] at hs; exact hs
  -- Must have a repeated vertex among `w 0, w 1, w 2, w 3, w 4`!
  have hrep : ∃ a b : Fin 6, a.val < b.val ∧ w a = w b := by
    by_cases h : ∃ a b : Fin 5, a.val < b.val ∧ w a.castSucc = w b.castSucc
    · rcases h with ⟨a, b, hlt, heq⟩
      exact ⟨a.castSucc, b.castSucc, hlt, heq⟩
    · exfalso
      -- If `i0, i1, i2, i3, i4` are pairwise distinct, `frobSq Z ≥ 5`, contradicting `hZ4`!
      have hpw : ∀ a b : Fin 5, w a.castSucc = w b.castSucc → a = b := by
        intro a b hab
        by_cases h1 : a.val < b.val
        · exact absurd ⟨a, b, h1, hab⟩ h
        · by_cases h2 : b.val < a.val
          · exact absurd ⟨b, a, h2, hab.symm⟩ h
          · exact Fin.ext (by omega)
      have hle : ∀ x : Fin 6,
          (if x = i0 then 1 else 0) + (if x = i1 then 1 else 0) + (if x = i2 then 1 else 0) +
          (if x = i3 then 1 else 0) + (if x = i4 then 1 else 0) ≤ rowSq Z x := by
        intro x
        have h01 : i0 ≠ i1 := fun e => by have := hpw 0 1 e; cases this
        have h02 : i0 ≠ i2 := fun e => by have := hpw 0 2 e; cases this
        have h03 : i0 ≠ i3 := fun e => by have := hpw 0 3 e; cases this
        have h04 : i0 ≠ i4 := fun e => by have := hpw 0 4 e; cases this
        have h12 : i1 ≠ i2 := fun e => by have := hpw 1 2 e; cases this
        have h13 : i1 ≠ i3 := fun e => by have := hpw 1 3 e; cases this
        have h14 : i1 ≠ i4 := fun e => by have := hpw 1 4 e; cases this
        have h23 : i2 ≠ i3 := fun e => by have := hpw 2 3 e; cases this
        have h24 : i2 ≠ i4 := fun e => by have := hpw 2 4 e; cases this
        have h34 : i3 ≠ i4 := fun e => by have := hpw 3 4 e; cases this
        by_cases hx0 : x = i0
        · subst hx0; simp [h01, h02, h03, h04]; exact hactive 0
        · by_cases hx1 : x = i1
          · subst hx1; simp [hx0, h12, h13, h14]; exact hactive 1
          · by_cases hx2 : x = i2
            · subst hx2; simp [hx0, hx1, h23, h24]; exact hactive 2
            · by_cases hx3 : x = i3
              · subst hx3; simp [hx0, hx1, hx2, h34]; exact hactive 3
              · by_cases hx4 : x = i4
                · subst hx4; simp [hx0, hx1, hx2, hx3]; exact hactive 4
                · simp [hx0, hx1, hx2, hx3, hx4]; exact rowSq_nonneg Z x
      have hsum := sumFin_le hle
      rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add,
          sumFin_single, sumFin_single, sumFin_single, sumFin_single, sumFin_single] at hsum
      rw [← frobSq_eq_sum_rowSq] at hsum
      omega
  rcases hrep with ⟨a, b, hab, heq⟩
  rcases simple_cycle_of_walk_repeat Z 5 w hw_edge a b hab heq with ⟨m, hm, c, hcinj, hcedge⟩
  exact no_simple_cycle L hL M Z hspi hMW m hm c hcinj hcedge

/-! ### Master `I_6` Core Rigidity Theorem (`L ≥ 15`, `frobSq e ≤ 4 L^2 + 2`) -/

/-- Steps 1–5: Construct `Z = W - L I_6` and pin `frobSq Z = 4`, `≥ 4` nonzero rows/cols,
    `M (L I_6 + Z) = L^3 I_6`, and `L^2 Z = L e + e Z`. -/
theorem i6_exists_Z_weight4 (L : Int) (hL : L ≥ 15)
    (d : Int) (U : Mat 6 2) (V : Mat 2 6) (B Ptilde e : Mat 6 6)
    (hd : d ≠ 0)
    (hB : ∀ i j, d * B i j = matMul U V i j)
    (hdecomp : ∀ i j, L * L * matId 6 i j = B i j + L * L * L * Ptilde i j + e i j)
    (he : frobSq e ≤ 4 * L * L + 2) :
    ∃ (Z : Mat 6 6),
      frobSq Z = 4 ∧
      sumFin 6 (fun i => if rowSq Z i ≠ 0 then (1 : Int) else 0) ≥ 4 ∧
      sumFin 6 (fun j => if colSq Z j ≠ 0 then (1 : Int) else 0) ≥ 4 ∧
      (∀ i j, matMul (fun a b => L * L * matId 6 a b - e a b) (fun a b => L * matId 6 a b + Z a b) i j =
              L * L * L * matId 6 i j) ∧
      (∀ i j, L * L * Z i j = L * e i j + matMul e Z i j) := by
  let M : Mat 6 6 := fun i j => L * L * matId 6 i j - e i j
  have hM_eq : ∀ i j, M i j = B i j + (L * L * L) * Ptilde i j := by
    intro i j; have := hdecomp i j; simp only [M]; omega
  -- Step 1: Exact determinant pinning `det 6 M = L^12`!
  have hdetM : det 6 M = powInt L 12 := i6_det_eq_L12 L hL d U V B Ptilde e hd hB hdecomp he
  -- Step 2: Construct exact integer matrices `W = adj M / L^9` and `Z = W - L I_6`!
  have hadj_dvd : ∀ i j : Fin 6, powInt L 9 ∣ adj M i j := by
    intro i j
    have h1 : powInt (L * L * L) 3 ∣ adj (fun a b => B a b + (L * L * L) * Ptilde a b) i j :=
      adj_add_rank2_dvd d (L * L * L) hd U V B Ptilde hB i j
    have hpow : powInt (L * L * L) 3 = powInt L 9 := by
      simp [powInt, Int.mul_assoc]
    have hcongr : adj M i j = adj (fun a b => B a b + (L * L * L) * Ptilde a b) i j := by
      simp only [adj]; congr 1; apply det_congr; intro a b; exact hM_eq _ _
    rw [hcongr, ← hpow]; exact h1
  let W : Mat 6 6 := fun i j => adj M i j / powInt L 9
  have hW_mul : ∀ i j : Fin 6, powInt L 9 * W i j = adj M i j := by
    intro i j; exact Int.mul_ediv_cancel' (hadj_dvd i j)
  let Z : Mat 6 6 := fun i j => W i j - L * matId 6 i j
  have hW_eq : ∀ i j, W i j = L * matId 6 i j + Z i j := by
    intro i j; simp only [Z]; omega
  -- Step 3: `M W = L^3 I_6` and `L^2 Z = L e + e Z`!
  have hMW : ∀ i j : Fin 6, matMul M W i j = L * L * L * matId 6 i j := by
    intro i j
    have hL9_ne : powInt L 9 ≠ 0 := powInt_ne_zero (by omega) 9
    have h1 : powInt L 9 * matMul M W i j = matMul M (adj M) i j := by
      rw [← matMul_scale_right]
      exact matMul_congr_right M (fun t c => hW_mul t c) i j
    have h2 : matMul M (adj M) i j = powInt L 12 * matId 6 i j := by
      rw [matMul_adj M i j, hdetM]
    have h3 : powInt L 12 = powInt L 9 * (L * L * L) := by
      simp [powInt, Int.mul_assoc]
    have h4 : powInt L 9 * matMul M W i j = powInt L 9 * (L * L * L * matId 6 i j) := by
      rw [h1, h2, h3, Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_left hL9_ne h4
  have hid : ∀ i j : Fin 6, L * L * Z i j = L * e i j + matMul e Z i j := by
    intro i j
    have h1 := hMW i j
    have hexp : matMul M W i j = L * L * L * matId 6 i j + L * L * Z i j - L * e i j - matMul e Z i j := by
      rw [matMul_congr_right M hW_eq i j]
      simp only [M]
      rw [matMul_sub_left, matMul_add_right, matMul_add_right]
      rw [matMul_scale_left (L * L), matMul_scale_right L, matMul_id_left]
      rw [matMul_scale_left (L * L), matMul_id_left]
      rw [matMul_scale_right L, matMul_id_right]
      have hL3 : L * L * (L * matId 6 i j) = L * L * L * matId 6 i j := by rw [← Int.mul_assoc]
      rw [hL3]; omega
    omega
  -- Step 4: `Z` has `≥ 4` nonzero rows and `≥ 4` nonzero columns!
  let R : Mat 6 6 := fun i j => matId 6 i j - matMul Ptilde W i j
  have hR_rank2 : ∀ i j : Fin 6, (d * (L * L * L)) * R i j = matMul U (matMul V W) i j := by
    intro i j
    have hL3R : (L * L * L) * R i j = matMul B W i j := by
      have hBW : matMul B W i j = matMul M W i j - (L * L * L) * matMul Ptilde W i j := by
        have hBsub : ∀ a b, B a b = M a b - (L * L * L) * Ptilde a b := by
          intro a b; have := hM_eq a b; omega
        rw [matMul_congr_left W hBsub, matMul_sub_left, matMul_scale_left]
      rw [hBW, hMW i j]; simp only [R, Int.mul_sub]
    rw [Int.mul_assoc, hL3R, ← matMul_scale_left, matMul_congr_left W hB, matMul_assoc]
  have hdL3_ne : d * (L * L * L) ≠ 0 := by
    intro h; rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact hd h1
    · have : L * L * L = powInt L 3 := by simp [powInt]
      rw [this] at h2; exact powInt_ne_zero (by omega) 3 h2
  have hdet_RPZ_ne : det 6 (fun i j => R i j + matMul Ptilde Z i j) ≠ 0 := by
    apply det_ne_zero_of_mod_id L (by omega)
    intro i j
    have hsub : R i j + matMul Ptilde Z i j - matId 6 i j = L * (-matMul Ptilde (matId 6) i j) := by
      have hPW : matMul Ptilde W i j = L * matMul Ptilde (matId 6) i j + matMul Ptilde Z i j := by
        rw [matMul_congr_right Ptilde hW_eq, matMul_add_right, matMul_scale_right]
      simp only [R, hPW, Int.mul_neg]; omega
    rw [hsub]; exact Int.dvd_mul_right L _
  have hrows_ge4 : sumFin 6 (fun i => if rowSq Z i ≠ 0 then (1 : Int) else 0) ≥ 4 := by
    have hcnt_eq : sumFin 6 (fun i => if rowSq Z i ≠ 0 then (1 : Int) else 0) =
                   Int.ofNat ((List.finRange 6).countP (rowActive Z)) := by
      rw [← sumFin_bool_eq_countP]
      apply sumFin_congr; intro i; simp [rowActive]
    rw [hcnt_eq]
    if hge : (List.finRange 6).countP (rowActive Z) ≥ 4 then
      exact Int.ofNat_le.mpr hge
    else
    exfalso
    have hle3 : (List.finRange 6).countP (rowActive Z) ≤ 3 := by omega
    rcases cover_le_three (rowActive Z) hle3 with ⟨r0, r1, r2, hcov⟩
    have hZ0 : ∀ i j, i ≠ r0 → i ≠ r1 → i ≠ r2 → Z i j = 0 := by
      intro i j h0 h1 h2
      have hf := hcov i h0 h1 h2
      have hr0 : rowSq Z i = 0 := by simp [rowActive] at hf; exact hf
      exact (rowSq_eq_zero_iff Z i).mp hr0 j
    exact hdet_RPZ_ne (det6_rank2_plus_sparse_rows_zero (d * (L * L * L)) hdL3_ne U (matMul V W) R Ptilde Z hR_rank2 r0 r1 r2 hZ0)
  have hcols_ge4 : sumFin 6 (fun j => if colSq Z j ≠ 0 then (1 : Int) else 0) ≥ 4 := by
    have hcnt_eq : sumFin 6 (fun j => if colSq Z j ≠ 0 then (1 : Int) else 0) =
                   Int.ofNat ((List.finRange 6).countP (colActive Z)) := by
      rw [← sumFin_bool_eq_countP]
      apply sumFin_congr; intro j; simp [colActive]
    rw [hcnt_eq]
    if hge : (List.finRange 6).countP (colActive Z) ≥ 4 then
      exact Int.ofNat_le.mpr hge
    else
    exfalso
    have hle3 : (List.finRange 6).countP (colActive Z) ≤ 3 := by omega
    rcases cover_le_three (colActive Z) hle3 with ⟨c0, c1, c2, hcov⟩
    have hZ0 : ∀ i j, j ≠ c0 → j ≠ c1 → j ≠ c2 → Z i j = 0 := by
      intro i j h0 h1 h2
      have hf := hcov j h0 h1 h2
      have hc0 : colSq Z j = 0 := by simp [colActive] at hf; exact hf
      exact (colSq_eq_zero_iff Z j).mp hc0 i
    exact hdet_RPZ_ne (det6_rank2_plus_sparse_cols_zero (d * (L * L * L)) hdL3_ne U (matMul V W) R Ptilde Z hR_rank2 c0 c1 c2 hZ0)
  -- Step 5: Pin `frobSq Z = 4`!
  have hZ_ge4 : frobSq Z ≥ 4 := by
    rw [frobSq_eq_sum_rowSq]
    have hle : ∀ i : Fin 6, (if rowSq Z i ≠ 0 then (1 : Int) else 0) ≤ rowSq Z i := by
      intro i; have := rowSq_nonneg Z i; split <;> omega
    have hs := sumFin_le hle; omega
  have hZ_le5 : frobSq Z ≤ 5 := frobSq_Z_le_five L hL e Z he hid
  have hZ_ne5 : frobSq Z ≠ 5 := by
    intro hZ5
    have hpm1 := entries_pm1_of_frobSq_le5 Z (by omega) hrows_ge4
    have hrow2 : ∀ i, sumFin 6 (fun j => Z i j * Z i j) ≤ 2 := by
      intro i; have := sumFin_ge_entry_plus_others (rowSq_nonneg Z) i hrows_ge4
      rw [← frobSq_eq_sum_rowSq] at this; unfold rowSq at this; omega
    have hcol2 : ∀ j, sumFin 6 (fun i => Z i j * Z i j) ≤ 2 := by
      intro j; have := sumFin_ge_entry_plus_others (colSq_nonneg Z) j hcols_ge4
      rw [← frobSq_eq_sum_colSq] at this; unfold colSq at this; omega
    have hcol_uniq : ∀ j1 j2, sumFin 6 (fun i => Z i j1 * Z i j1) = 2 →
                              sumFin 6 (fun i => Z i j2 * Z i j2) = 2 → j1 = j2 := by
      intro j1 j2 h1 h2
      if heq : j1 = j2 then exact heq
      else
      exfalso
      have htot := sumFin_ge_two_entries_plus_others (colSq_nonneg Z) heq hcols_ge4
      rw [← frobSq_eq_sum_colSq] at htot; unfold colSq at htot; omega
    have h3 := frobSq_mul_le_three_of_deg2 e Z hpm1 hrow2 hcol2 hcol_uniq
    exact frobSq_Z_ne_five L hL e Z he hid h3 hZ5
  have hZ4 : frobSq Z = 4 := by omega
  have hMW_W : ∀ i j, matMul M (fun a b => L * matId 6 a b + Z a b) i j = L * L * L * matId 6 i j := by
    intro i j; rw [← matMul_congr_right M hW_eq]; exact hMW i j
  exact ⟨Z, hZ4, hrows_ge4, hcols_ge4, hMW_W, hid⟩

/-- Steps 6–8: Given `Z` of weight 4 with `≥ 4` nonzero rows/cols, `M (L I_6 + Z) = L^3 I_6`,
    and `L^2 Z = L e + e Z`, conclude `e = L Z - Z^2`, `frobSq (Z^2) ≥ 2`,
    and `frobSq e = 4 L^2 + frobSq (Z^2)`. -/
theorem i6_rigidity_of_Z_weight4 (L : Int) (hL : L ≥ 15) (e Z : Mat 6 6)
    (hZ4 : frobSq Z = 4)
    (hrows_ge4 : sumFin 6 (fun i => if rowSq Z i ≠ 0 then (1 : Int) else 0) ≥ 4)
    (hcols_ge4 : sumFin 6 (fun j => if colSq Z j ≠ 0 then (1 : Int) else 0) ≥ 4)
    (hMW_W : ∀ i j, matMul (fun a b => L * L * matId 6 a b - e a b) (fun a b => L * matId 6 a b + Z a b) i j =
                    L * L * L * matId 6 i j)
    (hid : ∀ i j, L * L * Z i j = L * e i j + matMul e Z i j) :
    frobSq (matMul Z Z) ≥ 2 ∧
    (∀ i j, e i j = L * Z i j - matMul Z Z i j) ∧
    frobSq e = 4 * L * L + frobSq (matMul Z Z) := by
  let M : Mat 6 6 := fun i j => L * L * matId 6 i j - e i j
  -- Step 6: `Z` is an acyclic signed partial injection -> `Z^5 = 0` -> `e = L Z - Z^2`!
  have hspi : SignedPartialInj Z := signedPartialInj_of_frobSq_eq4 Z hZ4 hrows_ge4 hcols_ge4
  have hZ5_zero : ∀ i j, matPow6 Z 5 i j = 0 := matPow6_five_eq_zero L hL M Z hspi hZ4 hMW_W
  -- Telescoping identity: `L^5 e = L^6 Z - L^5 Z^2 + L^4 Z^3 - L^3 Z^4 + L^2 Z^5`!
  have hZ1 : ∀ i j, matPow6 Z 1 i j = Z i j := fun i j => matMul_id_left Z i j
  have hZ2 : ∀ i j, matPow6 Z 2 i j = matMul Z Z i j := fun i j => matMul_congr_left Z hZ1 i j
  have heW : ∀ i j, matMul e (fun a b => L * matId 6 a b + Z a b) i j = L * L * Z i j := by
    intro i j
    rw [matMul_add_right, matMul_scale_right, matMul_id_right, hid i j]
  have hstep_pow : ∀ (k : Nat) (i j : Fin 6),
      L * matMul e (matPow6 Z k) i j + matMul e (matPow6 Z (k + 1)) i j =
      L * L * matPow6 Z (k + 1) i j := by
    intro k i j
    have h1 : matMul (matMul e (fun a b => L * matId 6 a b + Z a b)) (matPow6 Z k) i j =
              L * L * matMul Z (matPow6 Z k) i j := by
      rw [matMul_congr_left (matPow6 Z k) heW, matMul_scale_left]
    -- Also `matMul Z (matPow6 Z k) = matPow6 Z (k + 1)` by induction on `k`!
    have hcomm : ∀ (m : Nat) (a b : Fin 6), matMul Z (matPow6 Z m) a b = matPow6 Z (m + 1) a b := by
      intro m; induction m with
      | zero => intro a b; rw [matPow6, matMul_id_right, hZ1]
      | succ m ihm =>
        intro a b; show matMul Z (matMul (matPow6 Z m) Z) a b = matMul (matPow6 Z (m + 1)) Z a b
        rw [← matMul_assoc]; exact matMul_congr_left Z ihm a b
    have h2 : matMul (matMul e (fun a b => L * matId 6 a b + Z a b)) (matPow6 Z k) i j =
              L * matMul e (matPow6 Z k) i j + matMul e (matPow6 Z (k + 1)) i j := by
      rw [matMul_assoc]
      have hmid : ∀ a b : Fin 6, matMul (fun r t => L * matId 6 r t + Z r t) (matPow6 Z k) a b =
          L * matPow6 Z k a b + matPow6 Z (k + 1) a b := by
        intro a b
        rw [matMul_add_left, matMul_scale_left, matMul_id_left, hcomm k a b]
      rw [matMul_congr_right e hmid, matMul_add_right, matMul_scale_right]
    rw [h2, hcomm k] at h1; exact h1
  have htele : ∀ i j : Fin 6,
      L * L * e i j =
      L * L * L * Z i j - L * L * matPow6 Z 2 i j + L * matPow6 Z 3 i j - matPow6 Z 4 i j := by
    intro i j
    have s0 := hstep_pow 0 i j
    have s1 := hstep_pow 1 i j
    have s2 := hstep_pow 2 i j
    have s3 := hstep_pow 3 i j
    have s4 := hstep_pow 4 i j
    have he0 : matMul e (matPow6 Z 0) i j = e i j := matMul_id_right e i j
    have he5 : matMul e (matPow6 Z 5) i j = 0 := by
      simp only [matMul]
      calc sumFin 6 (fun t => e i t * matPow6 Z 5 t j)
          = sumFin 6 (fun _ => 0) := sumFin_congr (fun t => by rw [hZ5_zero t j, Int.mul_zero])
        _ = 0 := sumFin_zero 6
    rw [he0] at s0
    change L * matMul e (matPow6 Z 4) i j + matMul e (matPow6 Z 5) i j = L * L * matPow6 Z 5 i j at s4
    rw [he5, hZ5_zero i j, Int.add_zero, Int.mul_zero] at s4
    -- Now `L * eZ4 = 0 => eZ4 = 0`!
    have he4_0 : matMul e (matPow6 Z 4) i j = 0 := by
      rcases Int.mul_eq_zero.mp s4 with h | h
      · omega
      · exact h
    change L * matMul e (matPow6 Z 3) i j + matMul e (matPow6 Z 4) i j = L * L * matPow6 Z 4 i j at s3
    rw [he4_0, Int.add_zero] at s3
    -- `L * eZ3 = L^2 * Z^4 => eZ3 = L * Z^4`!
    have he3_eq : matMul e (matPow6 Z 3) i j = L * matPow6 Z 4 i j := by
      have hmul : L * matMul e (matPow6 Z 3) i j = L * (L * matPow6 Z 4 i j) := by
        rw [s3, Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_left (by omega : L ≠ 0) hmul
    change L * matMul e (matPow6 Z 2) i j + matMul e (matPow6 Z 3) i j = L * L * matPow6 Z 3 i j at s2
    rw [he3_eq] at s2
    -- `L * eZ2 + L * Z^4 = L^2 * Z^3 => eZ2 = L * Z^3 - Z^4`!
    have he2_eq : matMul e (matPow6 Z 2) i j = L * matPow6 Z 3 i j - matPow6 Z 4 i j := by
      have hmul : L * matMul e (matPow6 Z 2) i j = L * (L * matPow6 Z 3 i j - matPow6 Z 4 i j) := by
        rw [Int.mul_sub, ← Int.mul_assoc]; omega
      exact Int.eq_of_mul_eq_mul_left (by omega : L ≠ 0) hmul
    change L * matMul e (matPow6 Z 1) i j + matMul e (matPow6 Z 2) i j = L * L * matPow6 Z 2 i j at s1
    rw [he2_eq] at s1
    -- `L * eZ1 = L^2 * Z^2 - L * Z^3 + Z^4`!
    -- Multiply `s0` (`L * e + eZ1 = L^2 * Z`) by `L`: `L^2 e + L * eZ1 = L^3 Z`!
    have hs0L : L * L * e i j + L * matMul e (matPow6 Z 1) i j = L * L * L * Z i j := by
      change L * e i j + matMul e (matPow6 Z 1) i j = L * L * matPow6 Z 1 i j at s0
      rw [hZ1 i j] at s0
      have hmul := congrArg (fun x => L * x) s0
      rw [Int.mul_add, ← Int.mul_assoc L L (e i j), ← Int.mul_assoc L (L * L) (Z i j),
          Int.mul_comm L (L * L)] at hmul
      exact hmul
    omega
  have he_formula : ∀ i j : Fin 6, e i j = L * Z i j - matMul Z Z i j := by
    intro i j
    have h4_pm1 := (signedPartialInj_matPow6 Z hspi 4).val_pm1 i j
    have h3_pm1 := (signedPartialInj_matPow6 Z hspi 3).val_pm1 i j
    have ht := htele i j
    have hZ4_0 : matPow6 Z 4 i j = 0 := by
      have hdvd : L ∣ matPow6 Z 4 i j := by
        refine ⟨L * L * Z i j - L * matPow6 Z 2 i j + matPow6 Z 3 i j - L * e i j, ?_⟩
        rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
        have h1 : L * (L * L * Z i j) = L * L * L * Z i j := by
          rw [← Int.mul_assoc L (L * L), Int.mul_comm L (L * L)]
        have h2 : L * (L * matPow6 Z 2 i j) = L * L * matPow6 Z 2 i j := by rw [← Int.mul_assoc]
        have h3 : L * (L * e i j) = L * L * e i j := by rw [← Int.mul_assoc]
        rw [h1, h2, h3]; omega
      rcases h4_pm1 with h | h | h
      · exact h
      · rw [h] at hdvd; rcases hdvd with ⟨k, hk⟩
        by_cases hk0 : k ≤ 0
        · have : 0 ≤ L * (-k) := Int.mul_nonneg (by omega) (by omega); rw [Int.mul_neg] at this; omega
        · have : L * 1 ≤ L * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
      · rw [h] at hdvd; rcases hdvd with ⟨k, hk⟩
        by_cases hk0 : k ≥ 0
        · have : 0 ≤ L * k := Int.mul_nonneg (by omega) (by omega); omega
        · have : L * 1 ≤ L * (-k) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); rw [Int.mul_neg] at this; omega
    rw [hZ4_0, Int.sub_zero] at ht
    have ht1 : L * e i j = L * L * Z i j - L * matPow6 Z 2 i j + matPow6 Z 3 i j := by
      have hmul : L * (L * e i j) = L * (L * L * Z i j - L * matPow6 Z 2 i j + matPow6 Z 3 i j) := by
        rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc L L (e i j),
            ← Int.mul_assoc L (L * L), Int.mul_comm L (L * L), ← Int.mul_assoc L L (matPow6 Z 2 i j)]
        exact ht
      exact Int.eq_of_mul_eq_mul_left (by omega : L ≠ 0) hmul
    have hZ3_0 : matPow6 Z 3 i j = 0 := by
      have hdvd : L ∣ matPow6 Z 3 i j := by
        refine ⟨e i j - L * Z i j + matPow6 Z 2 i j, ?_⟩
        rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc L L (Z i j)]; omega
      rcases h3_pm1 with h | h | h
      · exact h
      · rw [h] at hdvd; rcases hdvd with ⟨k, hk⟩
        by_cases hk0 : k ≤ 0
        · have : 0 ≤ L * (-k) := Int.mul_nonneg (by omega) (by omega); rw [Int.mul_neg] at this; omega
        · have : L * 1 ≤ L * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
      · rw [h] at hdvd; rcases hdvd with ⟨k, hk⟩
        by_cases hk0 : k ≥ 0
        · have : 0 ≤ L * k := Int.mul_nonneg (by omega) (by omega); omega
        · have : L * 1 ≤ L * (-k) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); rw [Int.mul_neg] at this; omega
    rw [hZ3_0, Int.add_zero, hZ2 i j] at ht1
    have hmul : L * e i j = L * (L * Z i j - matMul Z Z i j) := by
      rw [Int.mul_sub, ← Int.mul_assoc L L (Z i j)]; exact ht1
    exact Int.eq_of_mul_eq_mul_left (by omega : L ≠ 0) hmul
  -- Step 7: Disjointness of `Z` and `Z^2` (`Z i j * (Z^2) i j = 0`)!
  have hdisj : ∀ i j : Fin 6, Z i j * matMul Z Z i j = 0 := by
    intro i j
    if h1 : Z i j = 0 then rw [h1, Int.zero_mul]
    else if h2 : matMul Z Z i j = 0 then rw [h2, Int.mul_zero]
    else
    exfalso
    rcases exists_of_matMul_ne_zero h2 with ⟨k, hZik, hZkj⟩
    have hkj : k = j := hspi.row_uniq i k j hZik h1
    subst hkj
    -- `Z k k ≠ 0` is a 1-cycle!
    exact no_simple_cycle L hL M Z hspi hMW_W 1 (by omega) (fun _ => k)
      (fun a b _ => Fin.ext (by omega))
      (fun _ => hZkj)
  have hfrob_e : frobSq e = 4 * L * L + frobSq (matMul Z Z) := by
    have hsub_sq : ∀ x y : Int, x * y = 0 → (L * x - y) * (L * x - y) = (L * L) * (x * x) + y * y := by
      intro x y hxy
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : L * x * (L * x) = (L * L) * (x * x) := mul4_rearr _ _ _ _
      have hb : L * x * y = 0 := by rw [Int.mul_assoc, hxy, Int.mul_zero]
      have hc : y * (L * x) = 0 := by rw [Int.mul_comm, hb]
      rw [ha, hb, hc]; omega
    have hpt : ∀ i j : Fin 6, e i j * e i j = (L * L) * (Z i j * Z i j) + matMul Z Z i j * matMul Z Z i j := by
      intro i j; rw [he_formula i j]; exact hsub_sq (Z i j) (matMul Z Z i j) (hdisj i j)
    unfold frobSq
    rw [sumFin_congr (fun i => sumFin_congr (fun j => hpt i j))]
    rw [sumFin_congr (fun i => by rw [sumFin_add, sumFin_mul_left (L * L)])]
    rw [sumFin_add, sumFin_mul_left (L * L)]
    change L * L * frobSq Z + frobSq (matMul Z Z) = 4 * L * L + frobSq (matMul Z Z)
    rw [hZ4, Int.mul_comm (L * L) 4, ← Int.mul_assoc]
  -- Step 8: Pigeonhole (`4 + 4 - 6 = 2`) forces `frobSq (Z^2) ≥ 2`!
  have hZ2_ge2 : frobSq (matMul Z Z) ≥ 2 := by
    -- Every vertex `v` with BOTH `rowSq Z v ≠ 0` AND `colSq Z v ≠ 0` yields a unique column-entry `i` with `Z i v ≠ 0`
    -- and a unique row-entry `k` with `Z v k ≠ 0`, making `matMul Z Z i k = Z i v * Z v k ∈ {-1, 1}`!
    -- Even better: sum `if rowSq Z v ≠ 0 ∧ colSq Z v ≠ 0 then 1 else 0` over `v : Fin 6`!
    have hboth_ge2 : sumFin 6 (fun v => if rowSq Z v ≠ 0 ∧ colSq Z v ≠ 0 then (1 : Int) else 0) ≥ 2 := by
      have hpt : ∀ v : Fin 6,
          (if rowSq Z v ≠ 0 then (1 : Int) else 0) + (if colSq Z v ≠ 0 then (1 : Int) else 0) ≤
          1 + (if rowSq Z v ≠ 0 ∧ colSq Z v ≠ 0 then (1 : Int) else 0) := by
        intro v; by_cases hr : rowSq Z v = 0 <;> by_cases hc : colSq Z v = 0 <;> simp [hr, hc]
      have hs := sumFin_le hpt
      rw [sumFin_add, sumFin_add, sumFin_const] at hs
      change _ ≤ 6 * 1 + _ at hs
      omega
    -- Map each `v` with `rowSq Z v ≠ 0 ∧ colSq Z v ≠ 0` to `sumFin 6 (fun k => Z i v * Z v k)` via `colSq (Z^2)`?
    -- SIMPLER!! For EACH `v : Fin 6`, define `c_v := sumFin 6 (fun i => sumFin 6 (fun k => (Z i v * Z v k) * (Z i v * Z v k)))`!
    -- Look!! `(Z i v * Z v k)^2 = Z i v^2 * Z v k^2`, so summing over `i` and `k` gives `colSq Z v * rowSq Z v`!!
    -- AND for EVERY `(i, k)`, since `Z` is a signed partial injection, at most ONE `v` has `Z i v * Z v k ≠ 0`,
    -- so `(matMul Z Z i k)^2 = ∑_v (Z i v * Z v k)^2`!!
    -- THEREFORE **`frobSq (matMul Z Z) = ∑_v (colSq Z v * rowSq Z v)` EXACTLY**!!
    -- WHOA!! ZERO PIGEONHOLE INJECTION MAPS NEEDED — ONE SINGLE 5-LINE IDENTITY!!
    have hsq_exact : frobSq (matMul Z Z) = sumFin 6 (fun v => colSq Z v * rowSq Z v) := by
      have hpt : ∀ i k : Fin 6, matMul Z Z i k * matMul Z Z i k =
          sumFin 6 (fun v => (Z i v * Z i v) * (Z v k * Z v k)) := by
        intro i k
        by_cases hex : ∃ v0 : Fin 6, Z i v0 ≠ 0 ∧ Z v0 k ≠ 0
        · rcases hex with ⟨v0, h1, h2⟩
          have hmul : matMul Z Z i k = Z i v0 * Z v0 k := by
            simp only [matMul]
            have hc : ∀ v : Fin 6, Z i v * Z v k = if v = v0 then Z i v0 * Z v0 k else 0 := by
              intro v; by_cases hv : v = v0
              · subst hv; simp
              · simp only [hv, ↓reduceIte]
                if hz : Z i v = 0 then rw [hz, Int.zero_mul]
                else exact absurd (hspi.row_uniq i v v0 hz h1) hv
            rw [sumFin_congr hc, sumFin_single]
          have hrhs : sumFin 6 (fun v => (Z i v * Z i v) * (Z v k * Z v k)) =
                      (Z i v0 * Z i v0) * (Z v0 k * Z v0 k) := by
            have hc : ∀ v : Fin 6, (Z i v * Z i v) * (Z v k * Z v k) =
                if v = v0 then (Z i v0 * Z i v0) * (Z v0 k * Z v0 k) else 0 := by
              intro v; by_cases hv : v = v0
              · subst hv; simp
              · simp only [hv, ↓reduceIte]
                if hz : Z i v = 0 then rw [hz]; simp
                else exact absurd (hspi.row_uniq i v v0 hz h1) hv
            rw [sumFin_congr hc, sumFin_single]
          rw [hmul, hrhs]; exact mul4_rearr _ _ _ _
        · have hmul : matMul Z Z i k = 0 := by
            simp only [matMul]
            calc sumFin 6 (fun v => Z i v * Z v k)
                = sumFin 6 (fun _ => 0) := by
                  apply sumFin_congr; intro v
                  if h1 : Z i v = 0 then rw [h1, Int.zero_mul]
                  else if h2 : Z v k = 0 then rw [h2, Int.mul_zero]
                  else exact absurd ⟨v, h1, h2⟩ hex
              _ = 0 := sumFin_zero 6
          have hrhs : sumFin 6 (fun v => (Z i v * Z i v) * (Z v k * Z v k)) = 0 := by
            calc sumFin 6 (fun v => (Z i v * Z i v) * (Z v k * Z v k))
                = sumFin 6 (fun _ => 0) := by
                  apply sumFin_congr; intro v
                  if h1 : Z i v = 0 then rw [h1]; simp
                  else if h2 : Z v k = 0 then rw [h2]; simp
                  else exact absurd ⟨v, h1, h2⟩ hex
              _ = 0 := sumFin_zero 6
          rw [hmul, hrhs]; rfl
      unfold frobSq
      rw [sumFin_congr (fun i => sumFin_congr (fun k => hpt i k))]
      rw [sumFin_congr (fun i => sumFin_comm (fun k v => (Z i v * Z i v) * (Z v k * Z v k)))]
      rw [sumFin_comm]
      apply sumFin_congr; intro v
      rw [sumFin_congr (fun i => sumFin_mul_left (Z i v * Z i v) (fun k => Z v k * Z v k))]
      rw [sumFin_mul_right]; rfl
    rw [hsq_exact]
    have hle : ∀ v : Fin 6, (if rowSq Z v ≠ 0 ∧ colSq Z v ≠ 0 then (1 : Int) else 0) ≤ colSq Z v * rowSq Z v := by
      intro v
      have hr := rowSq_nonneg Z v; have hc := colSq_nonneg Z v
      if h : rowSq Z v ≠ 0 ∧ colSq Z v ≠ 0 then
        rw [ite_eq_left h]
        have h1 : 1 ≤ colSq Z v := by omega
        have h2 : 1 ≤ rowSq Z v := by omega
        have := mul_le_mul_nonneg (by omega) (by omega) h1 h2; omega
      else
        rw [ite_eq_right h]; exact Int.mul_nonneg hc hr
    have hs := sumFin_le hle; omega
  exact ⟨hZ2_ge2, he_formula, hfrob_e⟩

/-- Master structural theorem for `I_6`: whenever `L ≥ 15`, `d ≠ 0`, `d B = U V`,
    `L^2 I_6 = B + L^3 Ptilde + e`, and `frobSq e ≤ 4 L^2 + 2`, there exists an integer matrix
    `Z : Mat 6 6` with `frobSq Z = 4`, `frobSq (Z^2) ≥ 2`, `e = L Z - Z^2`,
    and `frobSq e = 4 L^2 + frobSq (Z^2)`. -/
theorem i6_core_rigidity (L : Int) (hL : L ≥ 15)
    (d : Int) (U : Mat 6 2) (V : Mat 2 6) (B Ptilde e : Mat 6 6)
    (hd : d ≠ 0)
    (hB : ∀ i j, d * B i j = matMul U V i j)
    (hdecomp : ∀ i j, L * L * matId 6 i j = B i j + L * L * L * Ptilde i j + e i j)
    (he : frobSq e ≤ 4 * L * L + 2) :
    ∃ (Z : Mat 6 6),
      frobSq Z = 4 ∧
      frobSq (matMul Z Z) ≥ 2 ∧
      (∀ i j, e i j = L * Z i j - matMul Z Z i j) ∧
      frobSq e = 4 * L * L + frobSq (matMul Z Z) := by
  rcases i6_exists_Z_weight4 L hL d U V B Ptilde e hd hB hdecomp he with
    ⟨Z, hZ4, hrows, hcols, hMW_W, hid⟩
  rcases i6_rigidity_of_Z_weight4 L hL e Z hZ4 hrows hcols hMW_W hid with
    ⟨hZ2, heform, hfrob⟩
  exact ⟨Z, hZ4, hZ2, heform, hfrob⟩

end Pilot3
