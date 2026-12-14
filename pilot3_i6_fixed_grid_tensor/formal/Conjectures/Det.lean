import Spec

/-!
`Conjectures/Det.lean` — Standalone zero-Mathlib (`import Init` only) integer determinant
and adjugate library for `Pilot3_ArithmeticTensor_I6_Rigidity`.
-/

namespace Pilot3

open AletheiaSpec

/-! ### Self-contained `succAbove` on `Fin` -/

def succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem succAbove_val {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    (succAbove p i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold succAbove
  split <;> rfl

theorem succAbove_zero {n : Nat} (i : Fin n) : succAbove (0 : Fin (n + 1)) i = i.succ := by
  apply Fin.ext
  rw [succAbove_val]
  simp

theorem succAbove_succ_zero {n : Nat} (p : Fin (n + 1)) :
    succAbove p.succ (0 : Fin (n + 1)) = 0 := by
  apply Fin.ext
  rw [succAbove_val]
  simp

theorem succAbove_succ_succ {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    succAbove p.succ i.succ = (succAbove p i).succ := by
  apply Fin.ext
  rw [succAbove_val]
  simp only [Fin.val_succ, succAbove_val]
  split <;> split <;> omega

theorem succAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : succAbove p i ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  rw [succAbove_val] at hv
  split at hv <;> omega

/-! ### Basic `sumFin` and `prodFin` lemmas -/

def prodFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodFin n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem prodFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    prodFin n f = prodFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih, Int.add_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin n (fun i => -f i) = -sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero m).symm
  | succ n ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

theorem sumFin_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  rw [← sumFin_zero n]
  exact sumFin_le h

theorem sumFin_abs_le {n : Nat} (f : Fin n → Int) :
    -sumFin n (fun i => (f i).natAbs) ≤ sumFin n f ∧
    sumFin n f ≤ sumFin n (fun i => (f i).natAbs) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc)
    have h2 := f ⟨n, Nat.lt_succ_self n⟩
    have h3 : -(h2.natAbs : Int) ≤ h2 ∧ h2 ≤ (h2.natAbs : Int) := by omega
    omega

theorem sumFin_single {n : Nat} (k : Fin n) (v : Int) :
    sumFin n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk'
      have h0 : sumFin n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        calc sumFin n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0)
            = sumFin n (fun _ => 0) := by
              apply sumFin_congr
              intro i
              have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              simp [hne]
          _ = 0 := sumFin_zero n
      rw [h0]
      simp
    · have hlt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [hlast, ↓reduceIte, Int.add_zero]
      have hcongr : sumFin n (fun i : Fin n => if i.castSucc = k then v else 0) =
                    sumFin n (fun i : Fin n => if i = k' then v else 0) := by
        apply sumFin_congr
        intro i
        rw [hkeq]
        by_cases h : i = k'
        · subst h; simp
        · have hne : i.castSucc ≠ k'.castSucc := fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [h, hne]
      rw [hcongr, ih k']

theorem sumFin_succ_zero {n : Nat} (f : Fin (n + 1) → Int) :
    sumFin (n + 1) f = f 0 + sumFin n (fun i => f i.succ) := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    have h := ih (fun i => f i.castSucc)
    have hstep : sumFin (n + 2) f = sumFin (n + 1) (fun i => f i.castSucc) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
    rw [hstep, h]
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
    have h1 : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := fun _ => Fin.ext rfl
    have h2 : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ := Fin.ext rfl
    have hr : sumFin (n + 1) (fun i => f i.succ) =
              sumFin n (fun i => f i.castSucc.succ) + f (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ := rfl
    rw [hr, h0, h2]
    have hc : sumFin n (fun i => f i.succ.castSucc) = sumFin n (fun i => f i.castSucc.succ) :=
      sumFin_congr (fun i => by rw [h1 i])
    rw [hc]
    omega

theorem sumFin_split_at {n : Nat} (r : Fin (n + 1)) (f : Fin (n + 1) → Int) :
    sumFin (n + 1) f = f r + sumFin n (fun i => f (succAbove r i)) := by
  induction n with
  | zero =>
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    simp [sumFin]
  | succ n ih =>
    by_cases hr : r.val = 0
    · have hr0 : r = 0 := Fin.ext hr
      subst hr0
      rw [sumFin_succ_zero]
      have hc : sumFin (n + 1) (fun i => f i.succ) = sumFin (n + 1) (fun i => f (succAbove (0 : Fin (n + 2)) i)) := by
        apply sumFin_congr
        intro i
        rw [succAbove_zero]
      rw [hc]
    · let r' : Fin (n + 1) := ⟨r.val - 1, by omega⟩
      have hreq : r = r'.succ := Fin.ext (by simp [r']; omega)
      rw [sumFin_succ_zero]
      rw [ih r' (fun i => f i.succ)]
      rw [sumFin_succ_zero (fun i => f (succAbove r i))]
      have h0 : succAbove r 0 = 0 := by rw [hreq, succAbove_succ_zero]
      rw [h0, hreq]
      have hc : sumFin n (fun i => f (succAbove r'.succ i.succ)) = sumFin n (fun i => f (succAbove r' i).succ) := by
        apply sumFin_congr
        intro i
        rw [succAbove_succ_succ]
      rw [hc]
      omega

theorem sumFin_dvd {n : Nat} {d : Int} {f : Fin n → Int} (h : ∀ i, d ∣ f i) :
    d ∣ sumFin n f := by
  induction n with
  | zero => exact ⟨0, by simp [sumFin]⟩
  | succ n ih =>
    simp only [sumFin]
    exact Int.dvd_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_mod {n : Nat} {d : Int} {f g : Fin n → Int} (h : ∀ i, d ∣ (f i - g i)) :
    d ∣ (sumFin n f - sumFin n g) := by
  rw [← sumFin_sub]
  exact sumFin_dvd h

theorem sumFin_perm_swap {n : Nat} (a b : Fin n) (hab : a ≠ b) (f : Fin n → Int) :
    sumFin n (fun i => f (if i = a then b else if i = b then a else i)) = sumFin n f := by
  have hdiff : ∀ i : Fin n,
      f (if i = a then b else if i = b then a else i) - f i =
      (if i = a then f b - f a else 0) + (if i = b then f a - f b else 0) := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp [hab]
    · by_cases hib : i = b
      · subst hib
        simp [hia]
      · simp [hia, hib]
  have hsum : sumFin n (fun i => f (if i = a then b else if i = b then a else i)) - sumFin n f = 0 := by
    rw [← sumFin_sub]
    rw [sumFin_congr hdiff, sumFin_add, sumFin_single, sumFin_single]
    omega
  omega

/-! ### Matrix utilities -/

def transpose {n m : Nat} (A : Mat n m) : Mat m n :=
  fun i j => A j i

def replaceRow {n m : Nat} (M : Mat n m) (r : Fin n) (v : Fin m → Int) : Mat n m :=
  fun i j => if i = r then v j else M i j

def swapRows {n m : Nat} (M : Mat n m) (a b : Fin n) : Mat n m :=
  fun i j => M (if i = a then b else if i = b then a else i) j

def minor {n : Nat} (M : Mat (n + 1) (n + 1)) (r c : Fin (n + 1)) : Mat n n :=
  fun i j => M (succAbove r i) (succAbove c j)

def signInt (k : Nat) : Int := if k % 2 == 0 then 1 else -1

theorem signInt_add (a b : Nat) : signInt (a + b) = signInt a * signInt b := by
  unfold signInt
  have : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [this, ha, hb]

theorem signInt_succ (a : Nat) : signInt (a + 1) = -signInt a := by
  rw [signInt_add]
  simp [signInt]

theorem signInt_sq (a : Nat) : signInt a * signInt a = 1 := by
  unfold signInt
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha]

theorem matMul_assoc {n k l m : Nat} (A : Mat n k) (B : Mat k l) (C : Mat l m) (i : Fin n) (j : Fin m) :
    matMul (matMul A B) C i j = matMul A (matMul B C) i j := by
  simp only [matMul]
  have h1 : sumFin l (fun t => sumFin k (fun s => A i s * B s t) * C t j) =
            sumFin l (fun t => sumFin k (fun s => A i s * (B s t * C t j))) := by
    apply sumFin_congr
    intro t
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro s
    exact Int.mul_assoc _ _ _
  rw [h1, sumFin_comm]
  apply sumFin_congr
  intro s
  rw [sumFin_mul_left]

theorem matMul_id_right {n m : Nat} (A : Mat n m) (i : Fin n) (j : Fin m) :
    matMul A (matId m) i j = A i j := by
  simp only [matMul, matId]
  have hc : sumFin m (fun t => A i t * (if t.val = j.val then 1 else 0)) =
            sumFin m (fun t => if t = j then A i j else 0) := by
    apply sumFin_congr
    intro t
    by_cases h : t = j
    · subst h; simp
    · have hv : t.val ≠ j.val := fun heq => h (Fin.ext heq)
      simp [h, hv]
  rw [hc, sumFin_single]

theorem matMul_id_left {n m : Nat} (A : Mat n m) (i : Fin n) (j : Fin m) :
    matMul (matId n) A i j = A i j := by
  simp only [matMul, matId]
  have hc : sumFin n (fun t => (if i.val = t.val then 1 else 0) * A t j) =
            sumFin n (fun t => if t = i then A i j else 0) := by
    apply sumFin_congr
    intro t
    by_cases h : t = i
    · subst h; simp
    · have hv : i.val ≠ t.val := fun heq => h (Fin.ext heq.symm)
      simp [h, hv]
  rw [hc, sumFin_single]

/-! ### Recursive Cofactor Determinant & Adjugate -/

def det : (n : Nat) → Mat n n → Int
  | 0, _ => 1
  | n + 1, M =>
    sumFin (n + 1) (fun j => signInt j.val * M 0 j * det n (minor M 0 j))

def adj : {n : Nat} → Mat n n → Mat n n
  | 0, _ => fun _ _ => 1
  | n + 1, M => fun i j => signInt (i.val + j.val) * det n (minor M j i)

theorem det_congr {n : Nat} {A B : Mat n n} (h : ∀ i j, A i j = B i j) :
    det n A = det n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [det]
    apply sumFin_congr
    intro j
    rw [h 0 j]
    congr 1
    exact ih (fun a b => h (succAbove 0 a) (succAbove j b))

theorem det_id (n : Nat) : det n (matId n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [det]
    rw [sumFin_succ_zero]
    have h0 : signInt (0 : Fin (n + 1)).val * matId (n + 1) 0 0 * det n (minor (matId (n + 1)) 0 0) = 1 := by
      have hm : ∀ i j : Fin n, minor (matId (n + 1)) 0 0 i j = matId n i j := by
        intro i j
        simp only [minor, matId, succAbove_zero]
        by_cases h : i.val = j.val <;> simp [h]
      rw [det_congr hm, ih]
      simp [signInt, matId]
    have hrest : sumFin n (fun i => signInt i.succ.val * matId (n + 1) 0 i.succ * det n (minor (matId (n + 1)) 0 i.succ)) = 0 := by
      rw [← sumFin_zero n]
      apply sumFin_congr
      intro i
      have hne : (0 : Nat) ≠ i.succ.val := by simp
      simp [matId, hne]
    rw [h0, hrest, Int.add_zero]

/-! ### Row Multilinearity -/

theorem det_replaceRow_add {n : Nat} (M : Mat n n) (r : Fin n) (u v : Fin n → Int) :
    det n (replaceRow M r (fun j => u j + v j)) =
    det n (replaceRow M r u) + det n (replaceRow M r v) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    simp only [det]
    by_cases hr : r.val = 0
    · have hr0 : r = 0 := Fin.ext hr
      subst hr0
      rw [← sumFin_add]
      apply sumFin_congr
      intro j
      have hm1 : ∀ a b : Fin n, minor (replaceRow M 0 (fun j => u j + v j)) 0 j a b = minor M 0 j a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        have hne : a.succ ≠ (0 : Fin (n + 1)) := fun h => by have := congrArg Fin.val h; simp at this
        simp [hne]
      have hm2 : ∀ a b : Fin n, minor (replaceRow M 0 u) 0 j a b = minor M 0 j a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        have hne : a.succ ≠ (0 : Fin (n + 1)) := fun h => by have := congrArg Fin.val h; simp at this
        simp [hne]
      have hm3 : ∀ a b : Fin n, minor (replaceRow M 0 v) 0 j a b = minor M 0 j a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        have hne : a.succ ≠ (0 : Fin (n + 1)) := fun h => by have := congrArg Fin.val h; simp at this
        simp [hne]
      rw [det_congr hm1, det_congr hm2, det_congr hm3]
      simp only [replaceRow, ↓reduceIte]
      rw [Int.mul_add, Int.add_mul]
    · let r' : Fin n := ⟨r.val - 1, by omega⟩
      have hreq : r = r'.succ := Fin.ext (by simp [r']; omega)
      have h0ne : (0 : Fin (n + 1)) ≠ r := fun h => hr (by simpa using (congrArg Fin.val h).symm)
      rw [← sumFin_add]
      apply sumFin_congr
      intro j
      simp only [replaceRow, h0ne, ↓reduceIte]
      have hm_add : ∀ a b : Fin n, minor (replaceRow M r (fun c => u c + v c)) 0 j a b =
          replaceRow (minor M 0 j) r' (fun b => u (succAbove j b) + v (succAbove j b)) a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        rw [hreq]
        by_cases h : a = r'
        · subst h; simp
        · have hne : a.succ ≠ r'.succ := fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [h, hne]
      have hm_u : ∀ a b : Fin n, minor (replaceRow M r u) 0 j a b =
          replaceRow (minor M 0 j) r' (fun b => u (succAbove j b)) a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        rw [hreq]
        by_cases h : a = r'
        · subst h; simp
        · have hne : a.succ ≠ r'.succ := fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [h, hne]
      have hm_v : ∀ a b : Fin n, minor (replaceRow M r v) 0 j a b =
          replaceRow (minor M 0 j) r' (fun b => v (succAbove j b)) a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        rw [hreq]
        by_cases h : a = r'
        · subst h; simp
        · have hne : a.succ ≠ r'.succ := fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [h, hne]
      rw [det_congr hm_add, det_congr hm_u, det_congr hm_v]
      rw [ih (minor M 0 j) r' (fun b => u (succAbove j b)) (fun b => v (succAbove j b))]
      rw [Int.mul_add]

theorem det_replaceRow_scale {n : Nat} (M : Mat n n) (r : Fin n) (c : Int) (u : Fin n → Int) :
    det n (replaceRow M r (fun j => c * u j)) = c * det n (replaceRow M r u) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    simp only [det]
    rw [← sumFin_mul_left]
    by_cases hr : r.val = 0
    · have hr0 : r = 0 := Fin.ext hr
      subst hr0
      apply sumFin_congr
      intro j
      have hm1 : ∀ a b : Fin n, minor (replaceRow M 0 (fun j => c * u j)) 0 j a b = minor M 0 j a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        have hne : a.succ ≠ (0 : Fin (n + 1)) := fun h => by have := congrArg Fin.val h; simp at this
        simp [hne]
      have hm2 : ∀ a b : Fin n, minor (replaceRow M 0 u) 0 j a b = minor M 0 j a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        have hne : a.succ ≠ (0 : Fin (n + 1)) := fun h => by have := congrArg Fin.val h; simp at this
        simp [hne]
      rw [det_congr hm1, det_congr hm2]
      simp only [replaceRow, ↓reduceIte]
      have hcomm : signInt j.val * (c * u j) * det n (minor M 0 j) =
                   c * (signInt j.val * u j * det n (minor M 0 j)) := by
        rw [Int.mul_left_comm (signInt j.val) c, Int.mul_assoc c]
      exact hcomm
    · let r' : Fin n := ⟨r.val - 1, by omega⟩
      have hreq : r = r'.succ := Fin.ext (by simp [r']; omega)
      have h0ne : (0 : Fin (n + 1)) ≠ r := fun h => hr (by simpa using (congrArg Fin.val h).symm)
      apply sumFin_congr
      intro j
      simp only [replaceRow, h0ne, ↓reduceIte]
      have hm1 : ∀ a b : Fin n, minor (replaceRow M r (fun k => c * u k)) 0 j a b =
          replaceRow (minor M 0 j) r' (fun b => c * u (succAbove j b)) a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        rw [hreq]
        by_cases h : a = r'
        · subst h; simp
        · have hne : a.succ ≠ r'.succ := fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [h, hne]
      have hm2 : ∀ a b : Fin n, minor (replaceRow M r u) 0 j a b =
          replaceRow (minor M 0 j) r' (fun b => u (succAbove j b)) a b := by
        intro a b
        simp only [minor, replaceRow, succAbove_zero]
        rw [hreq]
        by_cases h : a = r'
        · subst h; simp
        · have hne : a.succ ≠ r'.succ := fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [h, hne]
      rw [det_congr hm1, det_congr hm2]
      rw [ih (minor M 0 j) r' (fun b => u (succAbove j b))]
      rw [Int.mul_left_comm]

theorem det_replaceRow_zero {n : Nat} (M : Mat n n) (r : Fin n) :
    det n (replaceRow M r (fun _ => 0)) = 0 := by
  have h := det_replaceRow_scale M r 0 (fun _ => 0)
  have hc : ∀ i j, replaceRow M r (fun _ => (0 : Int) * 0) i j = replaceRow M r (fun _ => 0) i j := by
    intro i j; simp [replaceRow]
  rw [← det_congr hc, h, Int.zero_mul]

theorem det_replaceRow_sum {n m : Nat} (M : Mat n n) (r : Fin n) (c : Fin m → Int) (v : Fin m → Fin n → Int) :
    det n (replaceRow M r (fun j => sumFin m (fun t => c t * v t j))) =
    sumFin m (fun t => c t * det n (replaceRow M r (v t))) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact det_replaceRow_zero M r
  | succ m ih =>
    simp only [sumFin]
    rw [det_replaceRow_add, ih (fun t => c t.castSucc) (fun t => v t.castSucc), det_replaceRow_scale]

/-! ### Row Alternating Property -/

private theorem succAbove_comm_lt {n : Nat} (j1 : Fin (n + 2)) (j2 : Fin (n + 1)) :
    if hlt : j2.val < j1.val then
      (succAbove j1 j2 = j2.castSucc ∧
       ∀ k : Fin n, succAbove j1 (succAbove j2 k) = succAbove j2.castSucc (succAbove ⟨j1.val - 1, by omega⟩ k))
    else
      (succAbove j1 j2 = j2.succ ∧
       ∀ k : Fin n, succAbove j1 (succAbove j2 k) = succAbove j2.succ (succAbove ⟨j1.val, by have := j2.isLt; omega⟩ k)) := by
  by_cases hlt : j2.val < j1.val
  · simp only [hlt, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · apply Fin.ext; rw [succAbove_val]; simp [hlt]
    · intro k; apply Fin.ext; simp only [succAbove_val, Fin.val_castSucc]
      repeat (first | split | omega)
  · simp only [hlt, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · apply Fin.ext; rw [succAbove_val]; simp [hlt]
    · intro k; apply Fin.ext; simp only [succAbove_val, Fin.val_succ]
      repeat (first | split | omega)

private theorem double_sum_skew_zero {n : Nat} (F : Fin (n + 2) → Fin (n + 1) → Int)
    (hskew : ∀ (a : Fin (n + 2)) (b : Fin (n + 1)),
      if hlt : b.val < a.val then
        F a b + F b.castSucc ⟨a.val - 1, by omega⟩ = 0
      else
        F a b + F b.succ ⟨a.val, by have := b.isLt; omega⟩ = 0) :
    sumFin (n + 2) (fun a => sumFin (n + 1) (fun b => F a b)) = 0 := by
  let G : Fin (n + 2) → Fin (n + 2) → Int := fun a c =>
    if hlt : c.val < a.val then F a ⟨c.val, by omega⟩
    else if hgt : a.val < c.val then F a ⟨c.val - 1, by omega⟩
    else 0
  have hrow : ∀ a : Fin (n + 2), sumFin (n + 1) (fun b => F a b) = sumFin (n + 2) (fun c => G a c) := by
    intro a
    rw [sumFin_split_at a (G a)]
    have hdiag : G a a = 0 := by simp [G]
    rw [hdiag, Int.zero_add]
    apply sumFin_congr
    intro b
    simp only [G, succAbove_val]
    by_cases hlt : b.val < a.val
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
    · have h1 : ¬ (b.val + 1 < a.val) := by omega
      have h2 : a.val < b.val + 1 := by omega
      simp only [hlt, ↓reduceIte, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
  have hGskew : ∀ a c : Fin (n + 2), G a c + G c a = 0 := by
    intro a c
    by_cases hlt : c.val < a.val
    · have hna : ¬ (a.val < c.val) := by omega
      have h1 : G a c = F a ⟨c.val, by omega⟩ := by simp [G, hlt]
      have h2 : G c a = F c ⟨a.val - 1, by omega⟩ := by simp [G, hna, hlt]
      rw [h1, h2]
      have hs := hskew a ⟨c.val, by omega⟩
      simp only [hlt, ↓reduceDIte] at hs
      have hce : (⟨c.val, by omega⟩ : Fin (n + 1)).castSucc = c := Fin.ext rfl
      rw [hce] at hs
      exact hs
    · by_cases hgt : a.val < c.val
      · have hnc : ¬ (c.val < a.val) := hlt
        have h1 : G a c = F a ⟨c.val - 1, by omega⟩ := by simp [G, hnc, hgt]
        have h2 : G c a = F c ⟨a.val, by omega⟩ := by simp [G, hgt]
        rw [h1, h2]
        have hs := hskew c ⟨a.val, by omega⟩
        simp only [hgt, ↓reduceDIte] at hs
        have hae : (⟨a.val, by omega⟩ : Fin (n + 1)).castSucc = a := Fin.ext rfl
        rw [hae] at hs
        omega
      · have heq : a = c := Fin.ext (by omega)
        subst heq
        simp [G]
  have hS : sumFin (n + 2) (fun a => sumFin (n + 1) (fun b => F a b)) =
            sumFin (n + 2) (fun a => sumFin (n + 2) (fun c => G a c)) :=
    sumFin_congr hrow
  rw [hS]
  have h2S : sumFin (n + 2) (fun a => sumFin (n + 2) (fun c => G a c)) +
             sumFin (n + 2) (fun a => sumFin (n + 2) (fun c => G a c)) = 0 := by
    conv => lhs; rhs; rw [sumFin_comm]
    rw [← sumFin_add, ← sumFin_zero (n + 2)]
    apply sumFin_congr
    intro a
    rw [← sumFin_add, ← sumFin_zero (n + 2)]
    apply sumFin_congr
    intro c
    exact hGskew a c
  omega

theorem det_eq_zero_of_row_zero_eq_one {n : Nat} (M : Mat (n + 2) (n + 2))
    (heq : ∀ j, M 0 j = M ⟨1, by omega⟩ j) :
    det (n + 2) M = 0 := by
  have htop : det (n + 2) M = sumFin (n + 2) (fun j1 => signInt j1.val * M 0 j1 * det (n + 1) (minor M 0 j1)) := rfl
  rw [htop]
  have hexp : ∀ j1 : Fin (n + 2),
      signInt j1.val * M 0 j1 * det (n + 1) (minor M 0 j1) =
      sumFin (n + 1) (fun j2 =>
        signInt (j1.val + j2.val) * M 0 j1 * M 0 (succAbove j1 j2) * det n (minor (minor M 0 j1) 0 j2)) := by
    intro j1
    simp only [det]
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j2
    have hm0 : minor M 0 j1 0 j2 = M 0 (succAbove j1 j2) := by
      simp only [minor, succAbove_zero]
      exact (heq (succAbove j1 j2)).symm
    rw [hm0, signInt_add]
    have hassoc : signInt j1.val * M 0 j1 * (signInt j2.val * M 0 (succAbove j1 j2) * det n (minor (minor M 0 j1) 0 j2)) =
                  signInt j1.val * signInt j2.val * M 0 j1 * M 0 (succAbove j1 j2) * det n (minor (minor M 0 j1) 0 j2) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      congr 1
      rw [Int.mul_assoc (signInt j1.val) (M 0 j1) (signInt j2.val)]
      rw [Int.mul_comm (M 0 j1) (signInt j2.val)]
      rw [← Int.mul_assoc]
    exact hassoc
  rw [sumFin_congr hexp]
  apply double_sum_skew_zero
  intro j1 j2
  have hcomm := succAbove_comm_lt j1 j2
  by_cases hlt : j2.val < j1.val
  · simp only [hlt, ↓reduceDIte] at hcomm ⊢
    rcases hcomm with ⟨h1, h2⟩
    have hdet : det n (minor (minor M 0 j1) 0 j2) =
                det n (minor (minor M 0 j2.castSucc) 0 ⟨j1.val - 1, by omega⟩) := by
      apply det_congr
      intro a b
      simp only [minor, succAbove_zero]
      rw [h2 b]
    have hj2 : succAbove j2.castSucc ⟨j1.val - 1, by omega⟩ = j1 := by
      apply Fin.ext; rw [succAbove_val]; simp; split <;> omega
    rw [h1, hj2, hdet]
    have hsgn : signInt (j1.val + j2.val) + signInt (j2.castSucc.val + (⟨j1.val - 1, by omega⟩ : Fin (n + 1)).val) = 0 := by
      have hval : j1.val + j2.val = (j2.castSucc.val + (j1.val - 1)) + 1 := by simp; omega
      rw [hval, signInt_succ]; simp only [Fin.val_castSucc]; omega
    have hmul : M 0 j1 * M 0 j2.castSucc = M 0 j2.castSucc * M 0 j1 := Int.mul_comm _ _
    let A := M 0 j1 * M 0 j2.castSucc * det n (minor (minor M 0 j2.castSucc) 0 ⟨j1.val - 1, by omega⟩)
    have ht1 : signInt (j1.val + j2.val) * M 0 j1 * M 0 j2.castSucc * det n (minor (minor M 0 j2.castSucc) 0 ⟨j1.val - 1, by omega⟩) =
               signInt (j1.val + j2.val) * A := by simp only [A, Int.mul_assoc]
    have ht2 : signInt (j2.castSucc.val + (⟨j1.val - 1, by omega⟩ : Fin (n + 1)).val) * M 0 j2.castSucc * M 0 j1 * det n (minor (minor M 0 j2.castSucc) 0 ⟨j1.val - 1, by omega⟩) =
               signInt (j2.castSucc.val + (⟨j1.val - 1, by omega⟩ : Fin (n + 1)).val) * A := by
      simp only [A]; rw [Int.mul_assoc (signInt _), ← hmul]; simp only [Int.mul_assoc]
    rw [ht1, ht2, ← Int.add_mul, hsgn, Int.zero_mul]
  · simp only [hlt, ↓reduceDIte] at hcomm ⊢
    rcases hcomm with ⟨h1, h2⟩
    have hdet : det n (minor (minor M 0 j1) 0 j2) =
                det n (minor (minor M 0 j2.succ) 0 ⟨j1.val, by have := j2.isLt; omega⟩) := by
      apply det_congr
      intro a b
      simp only [minor, succAbove_zero]
      rw [h2 b]
    have hj2 : succAbove j2.succ ⟨j1.val, by have := j2.isLt; omega⟩ = j1 := by
      apply Fin.ext; rw [succAbove_val]; simp only [Fin.val_succ, show j1.val < j2.val + 1 by omega, ↓reduceIte]
    rw [h1, hj2, hdet]
    have hsgn : signInt (j1.val + j2.val) + signInt (j2.succ.val + (⟨j1.val, by have := j2.isLt; omega⟩ : Fin (n + 1)).val) = 0 := by
      have hval : j2.succ.val + j1.val = (j1.val + j2.val) + 1 := by simp; omega
      rw [hval, signInt_succ]; omega
    have hmul : M 0 j1 * M 0 j2.succ = M 0 j2.succ * M 0 j1 := Int.mul_comm _ _
    let A := M 0 j1 * M 0 j2.succ * det n (minor (minor M 0 j2.succ) 0 ⟨j1.val, by have := j2.isLt; omega⟩)
    have ht1 : signInt (j1.val + j2.val) * M 0 j1 * M 0 j2.succ * det n (minor (minor M 0 j2.succ) 0 ⟨j1.val, by have := j2.isLt; omega⟩) =
               signInt (j1.val + j2.val) * A := by simp only [A, Int.mul_assoc]
    have ht2 : signInt (j2.succ.val + (⟨j1.val, by have := j2.isLt; omega⟩ : Fin (n + 1)).val) * M 0 j2.succ * M 0 j1 * det n (minor (minor M 0 j2.succ) 0 ⟨j1.val, by have := j2.isLt; omega⟩) =
               signInt (j2.succ.val + (⟨j1.val, by have := j2.isLt; omega⟩ : Fin (n + 1)).val) * A := by
      simp only [A]; rw [Int.mul_assoc (signInt _), ← hmul]; simp only [Int.mul_assoc]
    rw [ht1, ht2, ← Int.add_mul, hsgn, Int.zero_mul]

theorem det_swap_adj {n : Nat} (M : Mat (n + 2) (n + 2)) (k : Fin (n + 1)) :
    det (n + 2) (swapRows M k.castSucc k.succ) = -det (n + 2) M := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    have hdet2 : ∀ A : Mat 2 2, det 2 A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      intro A
      have h0 : det 2 A =
          signInt 0 * A 0 0 * (signInt 0 * A 1 1 * 1) +
          signInt 1 * A 0 1 * (signInt 0 * A 1 0 * 1) := by
        have hstep : det 2 A =
            signInt (0 : Fin 2).val * A 0 0 * det 1 (minor A 0 0) +
            signInt (1 : Fin 2).val * A 0 1 * det 1 (minor A 0 1) := by
          simp only [det, sumFin, Int.zero_add]; rfl
        rw [hstep]
        have hm0 : det 1 (minor A 0 0) = signInt 0 * A 1 1 * 1 := by
          simp only [det, sumFin, minor, succAbove, Int.zero_add]; rfl
        have hm1 : det 1 (minor A 0 1) = signInt 0 * A 1 0 * 1 := by
          simp only [det, sumFin, minor, succAbove, Int.zero_add]; rfl
        rw [hm0, hm1]; rfl
      rw [h0]
      simp only [signInt, Nat.zero_mod, beq_self_eq_true, ↓reduceIte, Int.one_mul, Int.mul_one]
      have h1 : (1 % 2 == 0) = false := by decide
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      rw [Int.neg_mul, Int.one_mul, Int.neg_mul]
      omega
    rw [hdet2, hdet2]
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    have h0c : (0 : Fin 1).castSucc = (0 : Fin 2) := by decide
    have h0s : (0 : Fin 1).succ = (1 : Fin 2) := by decide
    simp only [swapRows, h0c, h0s, h01, h10, ↓reduceIte]
    rw [Int.mul_comm (M 1 0) (M 0 1), Int.mul_comm (M 1 1) (M 0 0)]
    omega
  | succ n ih =>
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      let r0 : Fin (n + 3) → Int := fun j => M 0 j
      let r1 : Fin (n + 3) → Int := fun j => M ⟨1, by omega⟩ j
      let sum_r : Fin (n + 3) → Int := fun j => r0 j + r1 j
      let M_both := replaceRow (replaceRow M 0 sum_r) ⟨1, by omega⟩ sum_r
      have h01 : (0 : Fin (n + 3)) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      have hzero : det (n + 3) M_both = 0 := by
        apply det_eq_zero_of_row_zero_eq_one
        intro j; simp [M_both, replaceRow, h01]
      have hexp1 : det (n + 3) M_both =
          det (n + 3) (replaceRow (replaceRow M 0 sum_r) ⟨1, by omega⟩ r0) +
          det (n + 3) (replaceRow (replaceRow M 0 sum_r) ⟨1, by omega⟩ r1) :=
        det_replaceRow_add (replaceRow M 0 sum_r) ⟨1, by omega⟩ r0 r1
      have hcomm_rep : ∀ (u v : Fin (n + 3) → Int) (i j : Fin (n + 3)),
          replaceRow (replaceRow M 0 u) ⟨1, by omega⟩ v i j =
          replaceRow (replaceRow M ⟨1, by omega⟩ v) 0 u i j := by
        intro u v i j; simp only [replaceRow]
        by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1; simp [h01.symm]
        · by_cases hi0 : i = 0
          · subst hi0; simp [hi1]
          · simp only [hi0, hi1, ↓reduceIte]
      have h1 : det (n + 3) (replaceRow (replaceRow M 0 sum_r) ⟨1, by omega⟩ r0) =
                det (n + 3) (replaceRow (replaceRow M ⟨1, by omega⟩ r0) 0 r0) +
                det (n + 3) (replaceRow (replaceRow M ⟨1, by omega⟩ r0) 0 r1) := by
        rw [det_congr (hcomm_rep sum_r r0), det_replaceRow_add]
      have h2 : det (n + 3) (replaceRow (replaceRow M 0 sum_r) ⟨1, by omega⟩ r1) =
                det (n + 3) (replaceRow (replaceRow M ⟨1, by omega⟩ r1) 0 r0) +
                det (n + 3) (replaceRow (replaceRow M ⟨1, by omega⟩ r1) 0 r1) := by
        rw [det_congr (hcomm_rep sum_r r1), det_replaceRow_add]
      rw [h1, h2] at hexp1
      have hz1 : det (n + 3) (replaceRow (replaceRow M ⟨1, by omega⟩ r0) 0 r0) = 0 := by
        apply det_eq_zero_of_row_zero_eq_one; intro j; simp [replaceRow, h01.symm]
      have hz2 : det (n + 3) (replaceRow (replaceRow M ⟨1, by omega⟩ r1) 0 r1) = 0 := by
        apply det_eq_zero_of_row_zero_eq_one; intro j; simp [replaceRow, h01.symm]
      have hid : ∀ i j, replaceRow (replaceRow M ⟨1, by omega⟩ r1) 0 r0 i j = M i j := by
        intro i j; simp only [replaceRow, r0, r1]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i = ⟨1, by omega⟩
          · subst h1; simp [h0]
          · simp only [h0, h1, ↓reduceIte]
      have hsw : ∀ i j, replaceRow (replaceRow M ⟨1, by omega⟩ r0) 0 r1 i j =
          swapRows M (0 : Fin (n + 2)).castSucc (0 : Fin (n + 2)).succ i j := by
        intro i j; simp only [replaceRow, swapRows, r0, r1]
        have hc0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := Fin.ext rfl
        have hs0 : (0 : Fin (n + 2)).succ = ⟨1, by omega⟩ := Fin.ext rfl
        rw [hc0, hs0]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i = ⟨1, by omega⟩
          · subst h1; simp [h0]
          · simp only [h0, h1, ↓reduceIte]
      rw [hz1, hz2, det_congr hid, det_congr hsw] at hexp1
      omega
    · let k' : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      have htop1 : det (n + 3) (swapRows M k.castSucc k.succ) =
          sumFin (n + 3) (fun j => signInt j.val * swapRows M k.castSucc k.succ 0 j * det (n + 2) (minor (swapRows M k.castSucc k.succ) 0 j)) := rfl
      have htop2 : det (n + 3) M =
          sumFin (n + 3) (fun j => signInt j.val * M 0 j * det (n + 2) (minor M 0 j)) := rfl
      rw [htop1, htop2, ← sumFin_neg]
      apply sumFin_congr
      intro j
      have h0ne1 : (0 : Fin (n + 3)) ≠ k.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
      have h0ne2 : (0 : Fin (n + 3)) ≠ k.succ := by intro h; have := congrArg Fin.val h; simp at this
      have hm0 : swapRows M k.castSucc k.succ 0 j = M 0 j := by simp [swapRows, h0ne1, h0ne2]
      have hmin : ∀ a b : Fin (n + 2), minor (swapRows M k.castSucc k.succ) 0 j a b =
          swapRows (minor M 0 j) k'.castSucc k'.succ a b := by
        intro a b
        simp only [minor, swapRows, succAbove_zero]
        have h1 : k.castSucc = k'.castSucc.succ := Fin.ext (by simp [k']; omega)
        have h2 : k.succ = k'.succ.succ := Fin.ext (by simp [k']; omega)
        rw [h1, h2]
        by_cases ha1 : a = k'.castSucc
        · subst ha1; simp
        · have has1 : a.succ ≠ k'.castSucc.succ := fun h => ha1 (Fin.ext (by simpa using congrArg Fin.val h))
          by_cases ha2 : a = k'.succ
          · subst ha2; simp [ha1, has1]
          · have has2 : a.succ ≠ k'.succ.succ := fun h => ha2 (Fin.ext (by simpa using congrArg Fin.val h))
            simp [ha1, has1, ha2, has2]
      rw [hm0, det_congr hmin, ih (minor M 0 j) k']
      rw [Int.mul_neg]

def moveRowToZero {n : Nat} (M : Mat (n + 1) (n + 1)) (r : Fin (n + 1)) : Mat (n + 1) (n + 1) :=
  fun i j =>
    if h0 : i.val = 0 then M r j
    else M (succAbove r ⟨i.val - 1, by have := i.isLt; omega⟩) j

theorem det_moveRowToZero {n : Nat} (M : Mat (n + 1) (n + 1)) (r : Fin (n + 1)) :
    det (n + 1) (moveRowToZero M r) = signInt r.val * det (n + 1) M := by
  have hgen : ∀ (k : Nat) (hk : k < n + 1) (M : Mat (n + 1) (n + 1)),
      det (n + 1) (moveRowToZero M ⟨k, hk⟩) = signInt k * det (n + 1) M := by
    intro k
    induction k with
    | zero =>
      intro hk M
      have heq : ∀ i j, moveRowToZero M ⟨0, hk⟩ i j = M i j := by
        intro i j
        simp only [moveRowToZero]
        by_cases h0 : i.val = 0
        · have hi0 : i = ⟨0, hk⟩ := Fin.ext h0
          subst hi0; simp
        · simp only [h0, ↓reduceDIte]
          congr 1; apply Fin.ext; rw [succAbove_val]; simp; omega
      rw [det_congr heq]; simp [signInt]
    | succ k ih =>
      intro hk M
      cases n with
      | zero => omega
      | succ m =>
        let kFin : Fin (m + 1) := ⟨k, by omega⟩
        let M' := swapRows M kFin.castSucc kFin.succ
        have hstep : ∀ i j, moveRowToZero M ⟨k + 1, hk⟩ i j = moveRowToZero M' ⟨k, by omega⟩ i j := by
          intro i j
          simp only [moveRowToZero, M', swapRows]
          by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceDIte]
            have hke : (⟨k, by omega⟩ : Fin (m + 2)) = kFin.castSucc := Fin.ext rfl
            have hks : (⟨k + 1, hk⟩ : Fin (m + 2)) = kFin.succ := Fin.ext rfl
            rw [hke, hks]; simp
          · simp only [h0, ↓reduceDIte]
            have hi_lt := i.isLt
            congr 1; apply Fin.ext
            by_cases hi : i.val - 1 < k
            · have h1 : (succAbove (⟨k + 1, hk⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩).val = i.val - 1 := by
                rw [succAbove_val]; simp [show i.val - 1 < k + 1 by omega]
              have h2 : (succAbove (⟨k, by omega⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩).val = i.val - 1 := by
                rw [succAbove_val]; simp [hi]
              have hne1 : succAbove (⟨k, by omega⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩ ≠ kFin.castSucc := by
                intro h; have := congrArg Fin.val h; rw [h2] at this; simp [kFin] at this; omega
              have hne2 : succAbove (⟨k, by omega⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩ ≠ kFin.succ := by
                intro h; have := congrArg Fin.val h; rw [h2] at this; simp [kFin] at this; omega
              simp only [hne1, hne2, ↓reduceIte]; omega
            · by_cases hi_eq : i.val - 1 = k
              · have h1 : (succAbove (⟨k + 1, hk⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩).val = k := by
                  rw [succAbove_val]; simp [show i.val - 1 < k + 1 by omega]; omega
                have h2 : succAbove (⟨k, by omega⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩ = kFin.succ := by
                  apply Fin.ext; rw [succAbove_val]; simp [kFin, hi]; omega
                have hne1 : kFin.succ ≠ kFin.castSucc := by
                  intro h; have := congrArg Fin.val h; simp [kFin] at this
                rw [h2]; simp only [hne1, ↓reduceIte]; simp [kFin, h1]
              · have h1 : (succAbove (⟨k + 1, hk⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩).val = i.val := by
                  rw [succAbove_val]; have hnot : ¬ (i.val - 1 < k + 1) := by omega
                  simp [hnot]; omega
                have h2 : (succAbove (⟨k, by omega⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩).val = i.val := by
                  rw [succAbove_val]; simp [hi]; omega
                have hne1 : succAbove (⟨k, by omega⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩ ≠ kFin.castSucc := by
                  intro h; have := congrArg Fin.val h; rw [h2] at this; simp [kFin] at this; omega
                have hne2 : succAbove (⟨k, by omega⟩ : Fin (m + 2)) ⟨i.val - 1, by omega⟩ ≠ kFin.succ := by
                  intro h; have := congrArg Fin.val h; rw [h2] at this; simp [kFin] at this; omega
                simp only [hne1, hne2, ↓reduceIte]; omega
        rw [det_congr hstep, ih (by omega) M', det_swap_adj M kFin, signInt_succ]
        rw [Int.mul_neg, Int.neg_mul]
  exact hgen r.val r.isLt M

/-- Laplace expansion along ANY row `r`! -/
theorem det_laplace_row {n : Nat} (M : Mat (n + 1) (n + 1)) (r : Fin (n + 1)) :
    det (n + 1) M = sumFin (n + 1) (fun j => signInt (r.val + j.val) * M r j * det n (minor M r j)) := by
  have hm := det_moveRowToZero M r
  have hmul : signInt r.val * det (n + 1) (moveRowToZero M r) = det (n + 1) M := by
    rw [hm, ← Int.mul_assoc, signInt_sq, Int.one_mul]
  rw [← hmul]
  simp only [det]
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j
  have hrow0 : moveRowToZero M r 0 j = M r j := by simp [moveRowToZero]
  have hmin : ∀ a b : Fin n, minor (moveRowToZero M r) 0 j a b = minor M r j a b := by
    intro a b
    simp only [minor, moveRowToZero, succAbove_zero]
    have hne : a.succ.val ≠ 0 := by simp
    simp [hne]
  rw [hrow0, det_congr hmin, signInt_add]
  rw [← Int.mul_assoc, ← Int.mul_assoc]

/-- General alternating property: ANY two distinct equal rows imply `det n M = 0`. -/
theorem det_eq_zero_of_row_eq {n : Nat} (M : Mat n n) {a b : Fin n} (hab : a ≠ b)
    (heq : ∀ j, M a j = M b j) : det n M = 0 := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ m =>
    cases m with
    | zero => exfalso; apply hab; apply Fin.ext; omega
    | succ k =>
      have hma := det_moveRowToZero M a
      have hb_pos : ∃ b' : Fin (k + 1), succAbove a b' = b := by
        by_cases hlt : b.val < a.val
        · refine ⟨⟨b.val, by omega⟩, ?_⟩
          apply Fin.ext; rw [succAbove_val]; simp [hlt]
        · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
          have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
          apply Fin.ext; rw [succAbove_val]; simp; split <;> omega
      rcases hb_pos with ⟨b', hb'⟩
      let M1 := moveRowToZero M a
      have h0b : ∀ j, M1 0 j = M1 b'.succ j := by
        intro j
        simp only [M1, moveRowToZero]
        have h00 : (0 : Fin (k + 2)).val = 0 := rfl
        have hne : ¬ (b'.val + 1 = 0) := Nat.succ_ne_zero b'.val
        simp only [h00, Fin.val_succ, hne, ↓reduceDIte, Nat.add_sub_cancel]
        have heta : (⟨b'.val, b'.isLt⟩ : Fin (k + 1)) = b' := rfl
        rw [heta, hb']
        exact heq j
      have hmove1 : ∀ (t : Nat) (ht : t < k + 1) (N : Mat (k + 2) (k + 2)),
          (∀ j, N 0 j = N ⟨t + 1, by omega⟩ j) → det (k + 2) N = 0 := by
        intro t
        induction t with
        | zero =>
          intro _ N h01
          exact det_eq_zero_of_row_zero_eq_one N h01
        | succ t ih =>
          intro ht N h0t
          let idx : Fin (k + 1) := ⟨t + 1, by omega⟩
          have hsw := det_swap_adj N idx
          have h0t' : ∀ j, swapRows N idx.castSucc idx.succ 0 j =
              swapRows N idx.castSucc idx.succ ⟨t + 1, by omega⟩ j := by
            intro j
            simp only [swapRows, idx]
            have h0a : (0 : Fin (k + 2)) ≠ (⟨t + 1, by omega⟩ : Fin (k + 1)).castSucc := by
              intro h; have := congrArg Fin.val h; simp at this
            have h0b : (0 : Fin (k + 2)) ≠ (⟨t + 1, by omega⟩ : Fin (k + 1)).succ := by
              intro h; have := congrArg Fin.val h; simp at this
            have hte : (⟨t + 1, by omega⟩ : Fin (k + 2)) = (⟨t + 1, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
            have hts : (⟨t + 1, by omega⟩ : Fin (k + 1)).succ = ⟨t + 2, by omega⟩ := Fin.ext rfl
            simp only [h0a, h0b, hte, hts, ↓reduceIte]
            exact h0t j
          have hz := ih (by omega) (swapRows N idx.castSucc idx.succ) h0t'
          omega
      have hz1 : det (k + 2) M1 = 0 := hmove1 b'.val b'.isLt M1 h0b
      have hmul : signInt a.val * det (k + 2) M1 = det (k + 2) M := by
        rw [hma, ← Int.mul_assoc, signInt_sq, Int.one_mul]
      rw [← hmul, hz1, Int.mul_zero]

/-- Cramer's Identity: `M * adj M = det M * I`! -/
theorem matMul_adj {n : Nat} (M : Mat n n) (i j : Fin n) :
    matMul M (adj M) i j = det n M * matId n i j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    simp only [matMul, adj, matId]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Int.mul_one]
      rw [det_laplace_row M i]
      apply sumFin_congr
      intro t
      have hcomm : signInt (t.val + i.val) = signInt (i.val + t.val) := by rw [Nat.add_comm]
      rw [hcomm, ← Int.mul_assoc, Int.mul_comm (M i t) (signInt _)]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hne, ↓reduceIte, Int.mul_zero]
      let M' := replaceRow M j (fun t => M i t)
      have hzero : det (m + 1) M' = 0 := by
        apply det_eq_zero_of_row_eq M' hij
        intro t; simp [M', replaceRow, hij]
      rw [det_laplace_row M' j] at hzero
      rw [← hzero]
      apply sumFin_congr
      intro t
      have hrow : M' j t = M i t := by simp [M', replaceRow]
      have hmin : ∀ a b : Fin m, minor M' j t a b = minor M j t a b := by
        intro a b
        simp only [minor, M', replaceRow]
        have hna : succAbove j a ≠ j := succAbove_ne j a
        simp [hna]
      rw [hrow, det_congr hmin]
      have hcomm : signInt (t.val + j.val) = signInt (j.val + t.val) := by rw [Nat.add_comm]
      rw [hcomm, ← Int.mul_assoc, Int.mul_comm (M i t) (signInt _)]

/-! ### `sumAllMap`: Unified Expansion for Rank-`<n` and `det(AB) = det(A) det(B)` -/

def snocFin {n : Nat} {α : Type} (g : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then g ⟨i.val, h⟩ else x

def sumAllMap (m : Nat) : (k : Nat) → ((Fin k → Fin m) → Int) → Int
  | 0, F => F (fun i => Fin.elim0 i)
  | k + 1, F => sumFin m (fun x => sumAllMap m k (fun g => F (snocFin g x)))

theorem sumAllMap_congr {m k : Nat} {F G : (Fin k → Fin m) → Int}
    (h : ∀ f, F f = G f) : sumAllMap m k F = sumAllMap m k G := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    simp only [sumAllMap]
    apply sumFin_congr
    intro x
    exact ih (fun g => h (snocFin g x))

theorem sumAllMap_zero (m k : Nat) : sumAllMap m k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumAllMap, ih]
    exact sumFin_zero m

theorem sumAllMap_mul_right {m k : Nat} (F : (Fin k → Fin m) → Int) (c : Int) :
    sumAllMap m k (fun f => F f * c) = sumAllMap m k F * c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumAllMap]
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro x
    exact ih (fun g => F (snocFin g x))

private def partialCombo {n m : Nat} (k : Nat)
    (C : Mat n m) (R : Mat m n) (M : Mat n n) : Mat n n :=
  fun i j => if i.val < k then sumFin m (fun t => C i t * R t j) else M i j

private def partialPick {n m : Nat} (k : Nat)
    (f : Fin k → Fin m) (R : Mat m n) (M : Mat n n) : Mat n n :=
  fun i j => if h : i.val < k then R (f ⟨i.val, h⟩) j else M i j

private theorem det_partialCombo {n m : Nat} (k : Nat) (hk : k ≤ n)
    (C : Mat n m) (R : Mat m n) (M : Mat n n) :
    det n (partialCombo k C R M) =
    sumAllMap m k (fun f =>
      prodFin k (fun i => C ⟨i.val, by omega⟩ (f i)) * det n (partialPick k f R M)) := by
  induction k generalizing M with
  | zero =>
    simp only [sumAllMap, prodFin, Int.one_mul]
    apply det_congr; intro i j; simp [partialCombo, partialPick]
  | succ k ih =>
    let rk : Fin n := ⟨k, hk⟩
    have hrep : ∀ i j, partialCombo (k + 1) C R M i j =
        replaceRow (partialCombo k C R M) rk (fun j => sumFin m (fun t => C rk t * R t j)) i j := by
      intro i j
      simp only [partialCombo, replaceRow, rk]
      by_cases hi : i.val = k
      · have hieq : i = ⟨k, hk⟩ := Fin.ext hi
        have hlt : i.val < k + 1 := by omega
        simp [hieq, hlt]
      · have hine : i ≠ ⟨k, hk⟩ := fun h => hi (congrArg Fin.val h)
        by_cases hlt : i.val < k
        · have hlt1 : i.val < k + 1 := by omega
          simp [hine, hlt, hlt1]
        · have hlt1 : ¬ (i.val < k + 1) := by omega
          simp [hine, hlt, hlt1]
    rw [det_congr hrep, det_replaceRow_sum]
    simp only [sumAllMap]
    apply sumFin_congr
    intro x
    let M' := replaceRow M rk (fun j => R x j)
    have hstep : ∀ i j, replaceRow (partialCombo k C R M) rk (R x) i j =
        partialCombo k C R M' i j := by
      intro i j
      simp only [replaceRow, partialCombo, M', rk]
      by_cases hi : i.val < k
      · have hine : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp [hi, hine]
      · simp [hi]
    rw [det_congr hstep, ih (by omega) M']
    have hcomm : C rk x * sumAllMap m k (fun g => prodFin k (fun i => C ⟨i.val, by omega⟩ (g i)) * det n (partialPick k g R M')) =
        sumAllMap m k (fun g => prodFin k (fun i => C ⟨i.val, by omega⟩ (g i)) * det n (partialPick k g R M') * C rk x) := by
      rw [sumAllMap_mul_right, Int.mul_comm]
    rw [hcomm]
    apply sumAllMap_congr
    intro g
    have hprod : prodFin (k + 1) (fun i => C ⟨i.val, by omega⟩ (snocFin g x i)) =
        prodFin k (fun i => C ⟨i.val, by omega⟩ (g i)) * C rk x := by
      simp only [prodFin, snocFin, rk]
      have hnot : ¬ (k < k) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply prodFin_congr
      intro i
      simp [i.isLt]
    have hpick : ∀ i j, partialPick (k + 1) (snocFin g x) R M i j =
        partialPick k g R M' i j := by
      intro i j
      simp only [partialPick, snocFin, M', replaceRow, rk]
      by_cases h1 : i.val < k
      · have h2 : i.val < k + 1 := by omega
        simp [h1, h2]
      · by_cases h2 : i.val < k + 1
        · have hieq : i = ⟨k, hk⟩ := Fin.ext (by simp; omega)
          simp [h1, h2, hieq]
        · have hine : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [h1, h2, hine]
    rw [hprod, det_congr hpick, Int.mul_right_comm]

/-- Master Multilinearity Expansion: `det(C * R) = ∑_{f : Fin n → Fin m} (∏_i C_{i,f(i)}) det(R ∘ f)`. -/
theorem det_matMul_expand {n m : Nat} (C : Mat n m) (R : Mat m n) :
    det n (matMul C R) =
    sumAllMap m n (fun f => prodFin n (fun i => C i (f i)) * det n (fun i j => R (f i) j)) := by
  have h1 : ∀ i j, matMul C R i j = partialCombo n C R (matId n) i j := by
    intro i j; simp [matMul, partialCombo, i.isLt]
  rw [det_congr h1, det_partialCombo n (Nat.le_refl n) C R (matId n)]
  apply sumAllMap_congr
  intro f
  have hdet : det n (partialPick n f R (matId n)) = det n (fun i j => R (f i) j) :=
    det_congr (fun i j => by simp [partialPick, i.isLt])
  have hp : prodFin n (fun i : Fin n => C ⟨i.val, i.isLt⟩ (f i)) = prodFin n (fun i => C i (f i)) :=
    prodFin_congr (fun _ => rfl)
  rw [hdet, hp]

/-- Pigeonhole principle: any map `f : Fin n → Fin m` with `m < n` has a collision. -/
theorem pigeonhole_fin {n m : Nat} (h : m < n) (f : Fin n → Fin m) :
    ∃ (a b : Fin n), a ≠ b ∧ f a = f b := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, by omega⟩)
    | succ m =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let target := f last
      have hsearch : ∀ (k : Nat) (hk : k ≤ n),
          (∃ i : Fin n, i.val < k ∧ f i.castSucc = target) ∨
          (∀ i : Fin n, i.val < k → f i.castSucc ≠ target) := by
        intro k
        induction k with
        | zero => intro _; exact Or.inr (fun i hi => by omega)
        | succ k ihk =>
          intro hk
          cases ihk (by omega) with
          | inl ex =>
            rcases ex with ⟨i, hi, hf⟩
            exact Or.inl ⟨i, by omega, hf⟩
          | inr allne =>
            let ik : Fin n := ⟨k, by omega⟩
            by_cases heq : f ik.castSucc = target
            · exact Or.inl ⟨ik, Nat.lt_succ_self k, heq⟩
            · refine Or.inr (fun i hi => ?_)
              by_cases hlt : i.val < k
              · exact allne i hlt
              · have hieq : i = ik := Fin.ext (by simp [ik]; omega)
                rw [hieq]; exact heq
      cases hsearch n (Nat.le_refl n) with
      | inl ex =>
        rcases ex with ⟨i, _, hf⟩
        have hne : i.castSucc ≠ last := by intro heq; have := congrArg Fin.val heq; simp [last] at this; omega
        exact ⟨i.castSucc, last, hne, hf⟩
      | inr allne =>
        let f' : Fin n → Fin m := fun i =>
          if hlt : (f i.castSucc).val < target.val then ⟨(f i.castSucc).val, by have := target.isLt; omega⟩
          else ⟨(f i.castSucc).val - 1, by
            have hne : f i.castSucc ≠ target := allne i i.isLt
            have hv : (f i.castSucc).val ≠ target.val := fun heq => hne (Fin.ext heq)
            have hf_lt := (f i.castSucc).isLt
            omega⟩
        rcases ih (by omega) f' with ⟨a, b, hab, hfab⟩
        have ha : f a.castSucc ≠ target := allne a a.isLt
        have hb : f b.castSucc ≠ target := allne b b.isLt
        have hfeq : f a.castSucc = f b.castSucc := by
          have hv := congrArg Fin.val hfab
          simp only [f'] at hv
          have hav : (f a.castSucc).val ≠ target.val := fun heq => ha (Fin.ext heq)
          have hbv : (f b.castSucc).val ≠ target.val := fun heq => hb (Fin.ext heq)
          apply Fin.ext
          split at hv <;> split at hv <;> simp_all <;> omega
        have hne : a.castSucc ≠ b.castSucc := fun heq => hab (Fin.ext (by simpa using congrArg Fin.val heq))
        exact ⟨a.castSucc, b.castSucc, hne, hfeq⟩

/-- Rank `< n` vanishing: `det n (C * R) = 0` whenever inner dimension `m < n`! -/
theorem det_matMul_eq_zero_of_lt {n m : Nat} (h : m < n) (C : Mat n m) (R : Mat m n) :
    det n (matMul C R) = 0 := by
  rw [det_matMul_expand, ← sumAllMap_zero m n]
  apply sumAllMap_congr
  intro f
  rcases pigeonhole_fin h f with ⟨a, b, hab, hfab⟩
  have hz : det n (fun i j => R (f i) j) = 0 :=
    det_eq_zero_of_row_eq _ hab (fun j => by rw [hfab])
  rw [hz, Int.mul_zero]

/-- Any two distinct rows can be swapped with sign flip. -/
theorem det_swapRows {n : Nat} (M : Mat n n) (a b : Fin n) (hab : a ≠ b) :
    det n (swapRows M a b) = -det n M := by
  let ra : Fin n → Int := fun j => M a j
  let rb : Fin n → Int := fun j => M b j
  let sum_r : Fin n → Int := fun j => ra j + rb j
  let M_both := replaceRow (replaceRow M a sum_r) b sum_r
  have hzero : det n M_both = 0 := by
    apply det_eq_zero_of_row_eq M_both hab
    intro j; simp [M_both, replaceRow, hab]
  have hexp : det n M_both =
      det n (replaceRow (replaceRow M a sum_r) b ra) +
      det n (replaceRow (replaceRow M a sum_r) b rb) :=
    det_replaceRow_add (replaceRow M a sum_r) b ra rb
  have hcomm : ∀ (u v : Fin n → Int) (i j : Fin n),
      replaceRow (replaceRow M a u) b v i j = replaceRow (replaceRow M b v) a u i j := by
    intro u v i j; simp only [replaceRow]
    by_cases hib : i = b
    · subst hib; simp [hab.symm]
    · by_cases hia : i = a
      · subst hia; simp [hab]
      · simp [hia, hib]
  have h1 : det n (replaceRow (replaceRow M a sum_r) b ra) =
            det n (replaceRow (replaceRow M b ra) a ra) +
            det n (replaceRow (replaceRow M b ra) a rb) := by
    rw [det_congr (hcomm sum_r ra), det_replaceRow_add]
  have h2 : det n (replaceRow (replaceRow M a sum_r) b rb) =
            det n (replaceRow (replaceRow M b rb) a ra) +
            det n (replaceRow (replaceRow M b rb) a rb) := by
    rw [det_congr (hcomm sum_r rb), det_replaceRow_add]
  rw [h1, h2] at hexp
  have hz1 : det n (replaceRow (replaceRow M b ra) a ra) = 0 := by
    apply det_eq_zero_of_row_eq _ hab; intro j; simp [replaceRow, hab.symm]
  have hz2 : det n (replaceRow (replaceRow M b rb) a rb) = 0 := by
    apply det_eq_zero_of_row_eq _ hab; intro j; simp [replaceRow, hab.symm]
  have hid : ∀ i j, replaceRow (replaceRow M b rb) a ra i j = M i j := by
    intro i j; simp only [replaceRow, ra, rb]
    by_cases h1 : i = a
    · subst h1; simp
    · by_cases h2 : i = b
      · subst h2; simp only [hab.symm, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
  have hsw : ∀ i j, replaceRow (replaceRow M b ra) a rb i j = swapRows M a b i j := by
    intro i j; simp only [replaceRow, swapRows, ra, rb]
    by_cases h1 : i = a
    · subst h1; simp
    · by_cases h2 : i = b
      · subst h2; simp only [hab.symm, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
  rw [hz1, hz2, det_congr hid, det_congr hsw] at hexp
  omega

/-- Row-permutation factor lemma: `det n (B ∘ f) = det n (I ∘ f) * det n B` for EVERY `f : Fin n → Fin n`! -/
theorem det_comp_row {n : Nat} (B : Mat n n) (f : Fin n → Fin n) :
    det n (fun i j => B (f i) j) = det n (fun i j => matId n (f i) j) * det n B := by
  have haux : ∀ (k : Nat) (hk : k ≤ n) (f : Fin n → Fin n),
      (∀ i : Fin n, i.val ≥ k → f i = i) →
      det n (fun i j => B (f i) j) = det n (fun i j => matId n (f i) j) * det n B := by
    intro k
    induction k with
    | zero =>
      intro _ f hfix
      have hB : ∀ i j, B (f i) j = B i j := fun i j => by rw [hfix i (Nat.zero_le _)]
      have hI : ∀ i j, matId n (f i) j = matId n i j := fun i j => by rw [hfix i (Nat.zero_le _)]
      rw [det_congr hB, det_congr hI, det_id, Int.one_mul]
    | succ k ih =>
      intro hk f hfix
      let idx : Fin n := ⟨k, hk⟩
      have hfind : ∀ (t : Nat) (ht : t ≤ k + 1),
          (∃ i : Fin n, i.val < t ∧ f i = idx) ∨ (∀ i : Fin n, i.val < t → f i ≠ idx) := by
        intro t
        induction t with
        | zero => intro _; exact Or.inr (fun i hi => by omega)
        | succ t iht =>
          intro ht
          cases iht (by omega) with
          | inl ex => rcases ex with ⟨i, hi, hf⟩; exact Or.inl ⟨i, by omega, hf⟩
          | inr allne =>
            let it : Fin n := ⟨t, by omega⟩
            by_cases heq : f it = idx
            · exact Or.inl ⟨it, Nat.lt_succ_self t, heq⟩
            · refine Or.inr (fun i hi => ?_)
              by_cases hlt : i.val < t
              · exact allne i hlt
              · have hieq : i = it := Fin.ext (by simp [it]; omega)
                rw [hieq]; exact heq
      cases hfind (k + 1) (Nat.le_refl _) with
      | inr none_hits =>
        have hnot_hit : ∀ i : Fin n, f i ≠ idx := by
          intro i
          by_cases hi : i.val < k + 1
          · exact none_hits i hi
          · rw [hfix i (by omega)]
            intro heq; have := congrArg Fin.val heq; simp [idx] at this; omega
        cases n with
        | zero => exact Fin.elim0 idx
        | succ m =>
          let g : Fin (m + 1) → Fin m := fun i =>
            if hlt : (f i).val < idx.val then ⟨(f i).val, by have := idx.isLt; omega⟩
            else ⟨(f i).val - 1, by
              have hne : (f i).val ≠ idx.val := fun h => hnot_hit i (Fin.ext h)
              have hfi := (f i).isLt
              omega⟩
          rcases pigeonhole_fin (Nat.lt_succ_self m) g with ⟨a, b, hab, hgab⟩
          have hfab : f a = f b := by
            have hv := congrArg Fin.val hgab
            simp only [g] at hv
            have ha : (f a).val ≠ idx.val := fun h => hnot_hit a (Fin.ext h)
            have hb : (f b).val ≠ idx.val := fun h => hnot_hit b (Fin.ext h)
            apply Fin.ext
            split at hv <;> split at hv <;> simp_all <;> omega
          rw [det_eq_zero_of_row_eq _ hab (fun j => by rw [hfab]),
              det_eq_zero_of_row_eq _ hab (fun j => by rw [hfab]), Int.zero_mul]
      | inl ex =>
        rcases ex with ⟨p, hp, hfp⟩
        by_cases hpeq : p = idx
        · apply ih (by omega) f
          intro i hi
          by_cases hik : i.val = k
          · have : i = idx := Fin.ext hik
            rw [this, ← hpeq, hfp, hpeq]
          · exact hfix i (by omega)
        · let f' : Fin n → Fin n := fun i => f (if i = p then idx else if i = idx then p else i)
          have hf'_fix : ∀ i : Fin n, i.val ≥ k → f' i = i := by
            intro i hi
            by_cases hik : i.val = k
            · have hieq : i = idx := Fin.ext hik
              subst hieq
              have hne_ip : idx ≠ p := fun h => hpeq h.symm
              simp only [f', hne_ip, ↓reduceIte]
              exact hfp
            · have hne1 : i ≠ p := fun h => by have := congrArg Fin.val h; omega
              have hne2 : i ≠ idx := fun h => by have := congrArg Fin.val h; simp [idx] at this; omega
              simp only [f', hne1, hne2, ↓reduceIte]
              exact hfix i (by omega)
          have hih := ih (by omega) f' hf'_fix
          have hBsw := det_swapRows (fun i j => B (f i) j) p idx hpeq
          have hIsw := det_swapRows (fun i j => matId n (f i) j) p idx hpeq
          have hBeq : ∀ i j, swapRows (fun i j => B (f i) j) p idx i j = B (f' i) j := fun _ _ => rfl
          have hIeq : ∀ i j, swapRows (fun i j => matId n (f i) j) p idx i j = matId n (f' i) j := fun _ _ => rfl
          rw [det_congr hBeq] at hBsw
          rw [det_congr hIeq] at hIsw
          rw [hBsw, hIsw, Int.neg_mul] at hih
          omega
  exact haux n (Nat.le_refl n) f (fun i hi => by omega)

/-- Leibniz Formula for `det n A`! -/
theorem det_leibniz {n : Nat} (A : Mat n n) :
    det n A = sumAllMap n n (fun f => prodFin n (fun i => A i (f i)) * det n (fun i j => matId n (f i) j)) := by
  have h := det_matMul_expand A (matId n)
  rw [det_congr (fun i j => matMul_id_right A i j)] at h
  exact h

/-- Multiplicativity of Determinant: `det(A * B) = det(A) * det(B)`! -/
theorem det_matMul {n : Nat} (A B : Mat n n) :
    det n (matMul A B) = det n A * det n B := by
  rw [det_matMul_expand]
  have hc : ∀ f : Fin n → Fin n,
      prodFin n (fun i => A i (f i)) * det n (fun i j => B (f i) j) =
      (prodFin n (fun i => A i (f i)) * det n (fun i j => matId n (f i) j)) * det n B := by
    intro f
    rw [det_comp_row B f, Int.mul_assoc]
  rw [sumAllMap_congr hc, sumAllMap_mul_right, ← det_leibniz]

def powInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => powInt x k * x

theorem powInt_add (x : Int) (a b : Nat) : powInt x (a + b) = powInt x a * powInt x b := by
  induction b with
  | zero => simp [powInt]
  | succ b ih => rw [Nat.add_succ, powInt, ih, powInt, Int.mul_assoc]

theorem powInt_mul (x y : Int) (k : Nat) : powInt (x * y) k = powInt x k * powInt y k := by
  induction k with
  | zero => simp [powInt]
  | succ k ih =>
    simp only [powInt, ih]
    rw [Int.mul_assoc (powInt x k), Int.mul_left_comm (powInt y k) x, ← Int.mul_assoc]

theorem powInt_ne_zero {d : Int} (hd : d ≠ 0) (k : Nat) : powInt d k ≠ 0 := by
  induction k with
  | zero => simp [powInt]
  | succ k ih =>
    simp only [powInt]
    intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · exact hd h2

theorem det_scale_mat {n : Nat} (c : Int) (M : Mat n n) :
    det n (fun i j => c * M i j) = powInt c n * det n M := by
  induction n with
  | zero => simp [det, powInt]
  | succ n ih =>
    simp only [det, powInt]
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j
    have hm : ∀ a b : Fin n, minor (fun i j => c * M i j) 0 j a b = c * minor M 0 j a b := fun _ _ => rfl
    rw [det_congr hm, ih (minor M 0 j)]
    have h1 : signInt j.val * (c * M 0 j) * (powInt c n * det n (minor M 0 j)) =
              powInt c n * c * (signInt j.val * M 0 j * det n (minor M 0 j)) := by
      rw [Int.mul_left_comm (signInt j.val) c, Int.mul_assoc c]
      rw [Int.mul_left_comm (signInt j.val * M 0 j) (powInt c n)]
      rw [← Int.mul_assoc c, Int.mul_comm c (powInt c n)]
    exact h1

theorem det_diag {n : Nat} (d : Fin n → Int) :
    det n (fun i j => if i.val = j.val then d i else 0) = prodFin n d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [det]
    rw [sumFin_succ_zero]
    have hrest : sumFin n (fun j : Fin n =>
        signInt j.succ.val * (if (0 : Fin (n + 1)).val = j.succ.val then d 0 else 0) *
        det n (minor (fun i j => if i.val = j.val then d i else 0) 0 j.succ)) = 0 := by
      calc sumFin n (fun j : Fin n =>
            signInt j.succ.val * (if (0 : Fin (n + 1)).val = j.succ.val then d 0 else 0) *
            det n (minor (fun i j => if i.val = j.val then d i else 0) 0 j.succ))
          = sumFin n (fun _ => 0) := by
            apply sumFin_congr
            intro j
            have hne : (0 : Fin (n + 1)).val ≠ j.succ.val := by simp
            simp [hne]
        _ = 0 := sumFin_zero n
    rw [hrest, Int.add_zero]
    simp only [signInt, Fin.val_zero, Nat.zero_mod, beq_self_eq_true, ↓reduceIte, Int.one_mul]
    have hm : ∀ a b : Fin n,
        minor (fun i j => if i.val = j.val then d i else 0) 0 0 a b =
        (if a.val = b.val then d a.succ else 0) := by
      intro a b
      simp only [minor, succAbove_zero]
      by_cases h : a.val = b.val <;> simp [h]
    rw [det_congr hm, ih (fun i => d i.succ)]
    have hprod : ∀ (k : Nat) (g : Fin (k + 1) → Int),
        g 0 * prodFin k (fun i => g i.succ) = prodFin (k + 1) g := by
      intro k
      induction k with
      | zero => intro g; simp [prodFin]
      | succ k ihk =>
        intro g
        have hstep1 : prodFin (k + 1) (fun i => g i.succ) =
                      prodFin k (fun i => g i.castSucc.succ) * g (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ := rfl
        have hstep2 : prodFin (k + 2) g =
                      prodFin (k + 1) (fun i => g i.castSucc) * g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
        rw [hstep1, hstep2, ← Int.mul_assoc]
        have hc : prodFin k (fun i => g i.castSucc.succ) = prodFin k (fun i => g i.succ.castSucc) :=
          prodFin_congr (fun _ => rfl)
        rw [hc]
        have h0 : g 0 = g (0 : Fin (k + 1)).castSucc := rfl
        rw [h0, ihk (fun i => g i.castSucc)]
        rfl
    exact hprod n d

/-! ### Row-subset multilinearity for `det(B + q • P)` with `d * B = U * V` -/

private theorem det_add_rows_div {n : Nat} (d q : Int) (hd : d ≠ 0)
    (U : Mat n 2) (V : Mat 2 n) (A P : Mat n n)
    (hA : ∀ i j, d * A i j = matMul U V i j) :
    ∀ (k : Nat) (hk : k ≤ n) (M : Mat n n) (fromA : Fin n → Bool),
      (∀ i j, i.val < k → M i j = A i j + q * P i j) →
      (∀ i : Fin n, i.val ≥ k →
        if fromA i then (∀ j, M i j = A i j) else (∀ j, M i j = q * P i j)) →
      powInt q (n - 2) ∣ det n M := by
  intro k
  induction k with
  | zero =>
    intro _ M fromA _ hrows
    let cA := (List.finRange n).countP fromA
    by_cases hgt : cA ≥ 3
    · have h3 : ∃ (a b c : Fin n), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ fromA a = true ∧ fromA b = true ∧ fromA c = true := by
        let L := (List.finRange n).filter fromA
        have hlen : L.length = cA := by
          simp only [L, cA, List.countP_eq_length_filter]
        have hnodup : L.Nodup := (List.nodup_finRange n).filter _
        match hL : L with
        | a :: b :: c :: rest =>
          have ha_mem : a ∈ L := by rw [hL]; simp
          have hb_mem : b ∈ L := by rw [hL]; simp
          have hc_mem : c ∈ L := by rw [hL]; simp
          have ha : fromA a = true := (List.mem_filter.mp ha_mem).2
          have hb : fromA b = true := (List.mem_filter.mp hb_mem).2
          have hc : fromA c = true := (List.mem_filter.mp hc_mem).2
          have hnodup' : (a :: b :: c :: rest).Nodup := hL ▸ hnodup
          have hab : a ≠ b := by
            intro heq; subst heq; have := (List.nodup_cons.mp hnodup').1; simp at this
          have hac : a ≠ c := by
            intro heq; subst heq; have := (List.nodup_cons.mp hnodup').1; simp at this
          have hbc : b ≠ c := by
            intro heq; subst heq; have := (List.nodup_cons.mp (List.nodup_cons.mp hnodup').2).1; simp at this
          exact ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
        | [] => simp [hL] at hlen; omega
        | [_] => simp [hL] at hlen; omega
        | [_, _] => simp [hL] at hlen; omega
      rcases h3 with ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
      have hda : ∀ j, d * M a j = U a 0 * V 0 j + U a 1 * V 1 j := by
        intro j
        have hMa := hrows a (Nat.zero_le _)
        simp only [ha, ↓reduceIte] at hMa
        rw [hMa j, hA a j]
        simp [matMul, sumFin]
      have hdb : ∀ j, d * M b j = U b 0 * V 0 j + U b 1 * V 1 j := by
        intro j
        have hMb := hrows b (Nat.zero_le _)
        simp only [hb, ↓reduceIte] at hMb
        rw [hMb j, hA b j]
        simp [matMul, sumFin]
      have hdc : ∀ j, d * M c j = U c 0 * V 0 j + U c 1 * V 1 j := by
        intro j
        have hMc := hrows c (Nat.zero_le _)
        simp only [hc, ↓reduceIte] at hMc
        rw [hMc j, hA c j]
        simp [matMul, sumFin]
      let M1 := replaceRow M a (fun j => d * M a j)
      let M2 := replaceRow M1 b (fun j => d * M b j)
      let M3 := replaceRow M2 c (fun j => d * M c j)
      have hm1 : det n M1 = d * det n M := by
        have h := det_replaceRow_scale M a d (fun j => M a j)
        have heq : ∀ i j, replaceRow M a (fun j => M a j) i j = M i j := by
          intro i j; simp only [replaceRow]; by_cases h : i = a <;> simp [h]
        rw [det_congr heq] at h; exact h
      have hm2 : det n M2 = d * det n M1 := by
        have h := det_replaceRow_scale M1 b d (fun j => M b j)
        have heq : ∀ i j, replaceRow M1 b (fun j => M b j) i j = M1 i j := by
          intro i j; simp only [M1, replaceRow]
          by_cases h1 : i = b
          · subst h1; simp [hab.symm]
          · simp [h1]
        rw [det_congr heq] at h; exact h
      have hm3 : det n M3 = d * det n M2 := by
        have h := det_replaceRow_scale M2 c d (fun j => M c j)
        have heq : ∀ i j, replaceRow M2 c (fun j => M c j) i j = M2 i j := by
          intro i j; simp only [M2, M1, replaceRow]
          by_cases h1 : i = c
          · subst h1; simp [hac.symm, hbc.symm]
          · simp [h1]
        rw [det_congr heq] at h; exact h
      have hM3_zero : det n M3 = 0 := by
        have hkill : ∀ (t1 t2 t3 : Fin 2),
            det n (replaceRow (replaceRow (replaceRow M a (V t1)) b (V t2)) c (V t3)) = 0 := by
          intro t1 t2 t3
          have hpair : t1 = t2 ∨ t1 = t3 ∨ t2 = t3 := by
            rcases t1 with ⟨v1, h1⟩; rcases t2 with ⟨v2, h2⟩; rcases t3 with ⟨v3, h3⟩
            by_cases h12 : v1 = v2
            · exact Or.inl (Fin.ext h12)
            · by_cases h13 : v1 = v3
              · exact Or.inr (Or.inl (Fin.ext h13))
              · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
          rcases hpair with h12 | h13 | h23
          · subst h12; apply det_eq_zero_of_row_eq _ hab; intro j; simp [replaceRow, hac, hbc, hab]
          · subst h13; apply det_eq_zero_of_row_eq _ hac; intro j; simp [replaceRow, hac, hbc, hab]
          · subst h23; apply det_eq_zero_of_row_eq _ hbc; intro j; simp [replaceRow, hac, hbc, hab]
        have hc3 : ∀ i j, M3 i j = replaceRow M2 c (fun j => U c 0 * V 0 j + U c 1 * V 1 j) i j := by
          intro i j; simp only [M3, replaceRow]; by_cases h : i = c <;> simp [h, hdc]
        rw [det_congr hc3, det_replaceRow_add, det_replaceRow_scale, det_replaceRow_scale]
        have hexp_ab : ∀ (t3 : Fin 2), det n (replaceRow M2 c (V t3)) = 0 := by
          intro t3
          have hswap_cb : ∀ i j, replaceRow M2 c (V t3) i j =
              replaceRow (replaceRow M1 c (V t3)) b (fun j => U b 0 * V 0 j + U b 1 * V 1 j) i j := by
            intro i j; simp only [M2, replaceRow]
            by_cases hi1 : i = c
            · subst hi1; simp [hbc.symm]
            · by_cases hi2 : i = b
              · subst hi2; simp [hi1, hdb]
              · simp [hi1, hi2]
          rw [det_congr hswap_cb, det_replaceRow_add, det_replaceRow_scale, det_replaceRow_scale]
          have hexp_a : ∀ (t2 : Fin 2), det n (replaceRow (replaceRow M1 c (V t3)) b (V t2)) = 0 := by
            intro t2
            have hswap_a : ∀ i j, replaceRow (replaceRow M1 c (V t3)) b (V t2) i j =
                replaceRow (replaceRow (replaceRow M c (V t3)) b (V t2)) a (fun j => U a 0 * V 0 j + U a 1 * V 1 j) i j := by
              intro i j; simp only [M1, replaceRow]
              by_cases hi1 : i = b
              · subst hi1; simp [hab.symm]
              · by_cases hi2 : i = c
                · subst hi2; simp [hac.symm, hi1]
                · by_cases hi3 : i = a
                  · subst hi3; simp [hi1, hi2, hda]
                  · simp [hi1, hi2, hi3]
            rw [det_congr hswap_a, det_replaceRow_add, det_replaceRow_scale, det_replaceRow_scale]
            have hord : ∀ (t1 : Fin 2) (i j : Fin n),
                replaceRow (replaceRow (replaceRow M c (V t3)) b (V t2)) a (V t1) i j =
                replaceRow (replaceRow (replaceRow M a (V t1)) b (V t2)) c (V t3) i j := by
              intro t1 i j; simp only [replaceRow]
              by_cases h1 : i = c
              · subst h1; simp [hac.symm, hbc.symm]
              · by_cases h2 : i = b
                · subst h2; simp [hab.symm, h1]
                · by_cases h3 : i = a
                  · subst h3; simp [h1, h2]
                  · simp [h1, h2, h3]
            rw [det_congr (hord 0), det_congr (hord 1), hkill 0 t2 t3, hkill 1 t2 t3]
            simp
          rw [hexp_a 0, hexp_a 1]; simp
        rw [hexp_ab 0, hexp_ab 1]; simp
      have hdet0 : det n M = 0 := by
        rw [hm3, hm2, hm1] at hM3_zero
        rcases Int.mul_eq_zero.mp hM3_zero with h | h
        · exact absurd h hd
        · rcases Int.mul_eq_zero.mp h with h | h
          · exact absurd h hd
          · rcases Int.mul_eq_zero.mp h with h | h
            · exact absurd h hd
            · exact h
      rw [hdet0]
      exact Int.dvd_zero _
    · have hfactor : ∀ (t : Nat) (ht : t ≤ n) (N : Mat n n),
          (∀ i : Fin n, i.val < t → fromA i = false → ∀ j, N i j = q * P i j) →
          powInt q ((List.finRange n).countP (fun i => decide (i.val < t) && !fromA i)) ∣ det n N := by
        intro t
        induction t with
        | zero =>
          intro _ N _
          have hc0 : (List.finRange n).countP (fun i => decide (i.val < 0) && !fromA i) = 0 := by simp
          rw [hc0, powInt]; exact Int.one_dvd _
        | succ t iht =>
          intro ht N hN
          let idx : Fin n := ⟨t, ht⟩
          have hcnt : (List.finRange n).countP (fun i => decide (i.val < t + 1) && !fromA i) =
              (List.finRange n).countP (fun i => decide (i.val < t) && !fromA i) +
              (if fromA idx = false then 1 else 0) := by
            have hpart : ∀ (L : List (Fin n)), L.Nodup →
                (idx ∈ L → L.countP (fun i => decide (i.val < t + 1) && !fromA i) =
                  L.countP (fun i => decide (i.val < t) && !fromA i) + (if fromA idx = false then 1 else 0)) ∧
                (idx ∉ L → L.countP (fun i => decide (i.val < t + 1) && !fromA i) =
                  L.countP (fun i => decide (i.val < t) && !fromA i)) := by
              intro L hnd
              induction L with
              | nil => simp
              | cons x xs ihxs =>
                have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
                have ⟨hin, hnout⟩ := ihxs hxsnd
                constructor
                · intro hmem
                  simp only [List.countP_cons]
                  by_cases hxi : x = idx
                  · subst hxi
                    rw [hnout hxnot]
                    have h1 : decide (idx.val < t + 1) = true := by simp [idx]
                    have h2 : decide (idx.val < t) = false := by simp [idx]
                    cases hfa : fromA idx <;> simp [h1, h2]
                  · have hmem' : idx ∈ xs := by
                      cases List.mem_cons.mp hmem with | inl h => exact absurd h.symm hxi | inr h => exact h
                    rw [hin hmem']
                    have hxv : x.val ≠ t := fun h => hxi (Fin.ext h)
                    have heqb : decide (x.val < t + 1) = decide (x.val < t) := by
                      by_cases h : x.val < t
                      · have h1 : x.val < t + 1 := by omega
                        simp [h, h1]
                      · have h1 : ¬ (x.val < t + 1) := by omega
                        simp [h, h1]
                    rw [heqb]; omega
                · intro hnot
                  have hxi : x ≠ idx := fun h => hnot (by subst h; simp)
                  have hnot' : idx ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
                  simp only [List.countP_cons, hnout hnot']
                  have hxv : x.val ≠ t := fun h => hxi (Fin.ext h)
                  have heqb : decide (x.val < t + 1) = decide (x.val < t) := by
                    by_cases h : x.val < t
                    · have h1 : x.val < t + 1 := by omega
                      simp [h, h1]
                    · have h1 : ¬ (x.val < t + 1) := by omega
                      simp [h, h1]
                  rw [heqb]
            exact (hpart (List.finRange n) (List.nodup_finRange n)).1 (List.mem_finRange idx)
          rw [hcnt]
          by_cases hfa : fromA idx = false
          · simp only [hfa, ↓reduceIte]
            rw [powInt]
            let N' := replaceRow N idx (P idx)
            have hN' : det n N = q * det n N' := by
              have h := det_replaceRow_scale N idx q (P idx)
              have heq : ∀ i j, replaceRow N idx (fun j => q * P idx j) i j = N i j := by
                intro i j; simp only [replaceRow]
                by_cases h1 : i = idx
                · subst h1; simp [hN idx (Nat.lt_succ_self t) hfa]
                · simp [h1]
              rw [det_congr heq] at h; exact h
            have hdiv' : powInt q ((List.finRange n).countP (fun i => decide (i.val < t) && !fromA i)) ∣ det n N' := by
              apply iht (by omega) N'
              intro i hi hfi j
              have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; simp [idx] at this; omega
              simp only [N', replaceRow, hne, ↓reduceIte]
              exact hN i (by omega) hfi j
            rw [hN', Int.mul_comm q]
            rcases hdiv' with ⟨w, hw⟩
            exact ⟨w, by rw [hw, Int.mul_assoc, Int.mul_comm w q, ← Int.mul_assoc]⟩
          · simp only [hfa, ↓reduceIte, Nat.add_zero]
            exact iht (by omega) N (fun i hi hfi j => hN i (by omega) hfi j)
      have hfull := hfactor n (Nat.le_refl n) M (fun i _ hfi j => by
        have h := hrows i (Nat.zero_le _)
        simp only [hfi, Bool.false_eq_true, ↓reduceIte] at h
        exact h j)
      have hsum_cnt : cA + (List.finRange n).countP (fun i => decide (i.val < n) && !fromA i) = n := by
        have h2 : (List.finRange n).countP (fun i => decide (i.val < n) && !fromA i) =
                  (List.finRange n).countP (fun i => !fromA i) := by
          congr 1; funext i; simp [i.isLt]
        rw [h2]
        have hgen : ∀ (L : List (Fin n)), L.countP fromA + L.countP (fun i => !fromA i) = L.length := by
          intro L; induction L with
          | nil => simp
          | cons x xs ihxs =>
            simp only [List.countP_cons, List.length_cons]
            cases fromA x <;> simp <;> omega
        exact (hgen (List.finRange n)).trans List.length_finRange
      let cB := (List.finRange n).countP (fun i => decide (i.val < n) && !fromA i)
      have hle : n - 2 ≤ cB := by omega
      have hpow_dvd : powInt q (n - 2) ∣ powInt q cB := by
        have hdiff : cB = (n - 2) + (cB - (n - 2)) := by omega
        rw [hdiff, powInt_add]
        exact Int.dvd_mul_right _ _
      exact Int.dvd_trans hpow_dvd hfull
  | succ k ih =>
    intro hk M fromA hcomb hrows
    let rk : Fin n := ⟨k, hk⟩
    let MA := replaceRow M rk (A rk)
    let MB := replaceRow M rk (fun j => q * P rk j)
    have hsplit : det n M = det n MA + det n MB := by
      have heq : ∀ i j, M i j = replaceRow M rk (fun j => A rk j + q * P rk j) i j := by
        intro i j; simp only [replaceRow]
        by_cases h : i = rk
        · subst h; simp [hcomb rk j (Nat.lt_succ_self k)]
        · simp [h]
      rw [det_congr heq, det_replaceRow_add]
    rw [hsplit]
    apply Int.dvd_add
    · exact ih (by omega) MA (fun i => if i = rk then true else fromA i)
        (fun i j hi => by
          have hne : i ≠ rk := fun h => by have := congrArg Fin.val h; simp [rk] at this; omega
          simp only [MA, replaceRow, hne, ↓reduceIte]; exact hcomb i j (by omega))
        (fun i hi => by
          by_cases heq : i = rk
          · subst heq; simp [MA, replaceRow]
          · have hgt : i.val ≥ k + 1 := by have : i.val ≠ k := fun h => heq (Fin.ext h); omega
            simp only [heq, ↓reduceIte, MA, replaceRow]; exact hrows i hgt)
    · exact ih (by omega) MB (fun i => if i = rk then false else fromA i)
        (fun i j hi => by
          have hne : i ≠ rk := fun h => by have := congrArg Fin.val h; simp [rk] at this; omega
          simp only [MB, replaceRow, hne, ↓reduceIte]; exact hcomb i j (by omega))
        (fun i hi => by
          by_cases heq : i = rk
          · subst heq; simp [MB, replaceRow]
          · have hgt : i.val ≥ k + 1 := by have : i.val ≠ k := fun h => heq (Fin.ext h); omega
            simp only [heq, ↓reduceIte, MB, replaceRow]; exact hrows i hgt)

/-- Master Rank-≤2 Divisibility Theorem: if `d * B = U * V` (`d ≠ 0`), then `q^(n - 2) ∣ det n (B + q • P)`! -/
theorem det_add_rank2_dvd {n : Nat} (d q : Int) (hd : d ≠ 0)
    (U : Mat n 2) (V : Mat 2 n) (B P : Mat n n)
    (hB : ∀ i j, d * B i j = matMul U V i j) :
    powInt q (n - 2) ∣ det n (fun i j => B i j + q * P i j) :=
  det_add_rows_div d q hd U V B P hB n (Nat.le_refl n) (fun i j => B i j + q * P i j) (fun _ => false)
    (fun _ _ _ => rfl) (fun i hi => by omega)

/-- Corollary for `adj`: if `d * B = U * V` (`d ≠ 0`), then `q^(n - 2) ∣ adj (B + q • P) i j`! -/
theorem adj_add_rank2_dvd {n : Nat} (d q : Int) (hd : d ≠ 0)
    (U : Mat (n + 1) 2) (V : Mat 2 (n + 1)) (B P : Mat (n + 1) (n + 1))
    (hB : ∀ i j, d * B i j = matMul U V i j) (i j : Fin (n + 1)) :
    powInt q (n - 2) ∣ adj (fun a b => B a b + q * P a b) i j := by
  simp only [adj]
  apply Int.dvd_mul_of_dvd_right
  let U' : Mat n 2 := fun a t => U (succAbove j a) t
  let V' : Mat 2 n := fun t b => V t (succAbove i b)
  let B' : Mat n n := minor B j i
  let P' : Mat n n := minor P j i
  have hB' : ∀ a b, d * B' a b = matMul U' V' a b := by
    intro a b
    simp only [B', minor, U', V', matMul]
    exact hB (succAbove j a) (succAbove i b)
  have hm : ∀ a b, minor (fun r c => B r c + q * P r c) j i a b = B' a b + q * P' a b := fun _ _ => rfl
  rw [det_congr hm]
  exact det_add_rank2_dvd d q hd U' V' B' P' hB'

/-! ### Determinant of Transpose (`det (transpose M) = det M`) -/

theorem det_laplace_col0 {n : Nat} (M : Mat (n + 1) (n + 1)) :
    det (n + 1) M = sumFin (n + 1) (fun i => signInt i.val * M i 0 * det n (minor M i 0)) := by
  induction n with
  | zero =>
    simp [det, sumFin, signInt]
  | succ n ih =>
    have hL0 : det (n + 2) M =
        signInt (0 : Fin (n + 2)).val * M 0 0 * det (n + 1) (minor M 0 0) +
        sumFin (n + 1) (fun j => signInt j.succ.val * M 0 j.succ * det (n + 1) (minor M 0 j.succ)) := by
      simp only [det]
      exact sumFin_succ_zero (fun j => signInt j.val * M 0 j * det (n + 1) (minor M 0 j))
    have hR0 : sumFin (n + 2) (fun i => signInt i.val * M i 0 * det (n + 1) (minor M i 0)) =
        signInt (0 : Fin (n + 2)).val * M 0 0 * det (n + 1) (minor M 0 0) +
        sumFin (n + 1) (fun i => signInt i.succ.val * M i.succ 0 * det (n + 1) (minor M i.succ 0)) :=
      sumFin_succ_zero (fun i => signInt i.val * M i 0 * det (n + 1) (minor M i 0))
    rw [hL0, hR0]
    congr 1
    have hL : ∀ j : Fin (n + 1),
        signInt j.succ.val * M 0 j.succ * det (n + 1) (minor M 0 j.succ) =
        sumFin (n + 1) (fun i =>
          signInt j.succ.val * signInt i.val * M 0 j.succ * M i.succ 0 * det n (minor (minor M 0 j.succ) i 0)) := by
      intro j
      rw [ih (minor M 0 j.succ), ← sumFin_mul_left]
      apply sumFin_congr
      intro i
      have h0 : minor M 0 j.succ i 0 = M i.succ 0 := by
        simp only [minor, succAbove_zero, succAbove_succ_zero]
      rw [h0]
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      congr 1
      rw [Int.mul_assoc (signInt j.succ.val) (M 0 j.succ) (signInt i.val)]
      rw [Int.mul_comm (M 0 j.succ) (signInt i.val), ← Int.mul_assoc]
    have hR : ∀ i : Fin (n + 1),
        signInt i.succ.val * M i.succ 0 * det (n + 1) (minor M i.succ 0) =
        sumFin (n + 1) (fun j =>
          signInt i.succ.val * signInt j.val * M i.succ 0 * M 0 j.succ * det n (minor (minor M i.succ 0) 0 j)) := by
      intro i
      simp only [det]
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro j
      have h0 : minor M i.succ 0 0 j = M 0 j.succ := by
        simp only [minor, succAbove_zero, succAbove_succ_zero]
      rw [h0]
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      congr 1
      rw [Int.mul_assoc (signInt i.succ.val) (M i.succ 0) (signInt j.val)]
      rw [Int.mul_comm (M i.succ 0) (signInt j.val), ← Int.mul_assoc]
    rw [sumFin_congr hL, sumFin_congr hR, sumFin_comm]
    apply sumFin_congr
    intro i
    apply sumFin_congr
    intro j
    have hmin_eq : ∀ a b : Fin n, minor (minor M 0 j.succ) i 0 a b = minor (minor M i.succ 0) 0 j a b := by
      intro a b
      simp only [minor, succAbove_zero]
      congr 1
      · exact (succAbove_succ_succ i a).symm
      · exact succAbove_succ_succ j b
    rw [det_congr hmin_eq]
    have hsgn : signInt j.succ.val * signInt i.val = signInt i.succ.val * signInt j.val := by
      rw [← signInt_add, ← signInt_add]
      congr 1; simp; omega
    rw [hsgn, Int.mul_assoc (signInt i.succ.val * signInt j.val), Int.mul_comm (M 0 j.succ) (M i.succ 0), ← Int.mul_assoc]

/-- Determinant is invariant under transpose: `det n (transpose M) = det n M`! -/
theorem det_transpose {n : Nat} (M : Mat n n) :
    det n (transpose M) = det n M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [det_laplace_col0 M]
    simp only [det]
    apply sumFin_congr
    intro i
    have h0 : transpose M 0 i = M i 0 := rfl
    have hm : ∀ a b : Fin n, minor (transpose M) 0 i a b = transpose (minor M i 0) a b := fun _ _ => rfl
    rw [h0, det_congr hm, ih (minor M i 0)]

/-! ### Rank-≤2 + Sparse-Row / Sparse-Col Vanishing Theorem (Key Step 4 Lemma!) -/

theorem det6_rank2_plus_sparse_rows_zero (d : Int) (hd : d ≠ 0)
    (U : Mat 6 2) (V : Mat 2 6) (B P' Z : Mat 6 6)
    (hB : ∀ i j, d * B i j = matMul U V i j)
    (r0 r1 r2 : Fin 6)
    (hZ : ∀ i j, i ≠ r0 → i ≠ r1 → i ≠ r2 → Z i j = 0) :
    det 6 (fun i j => B i j + matMul P' Z i j) = 0 := by
  let C : Mat 6 5 := fun i t =>
    match t.val with
    | 0 => U i 0
    | 1 => U i 1
    | 2 => d * P' i r0
    | 3 => if r1 = r0 then 0 else d * P' i r1
    | _ => if r2 = r0 ∨ r2 = r1 then 0 else d * P' i r2
  let R : Mat 5 6 := fun t j =>
    match t.val with
    | 0 => V 0 j
    | 1 => V 1 j
    | 2 => Z r0 j
    | 3 => Z r1 j
    | _ => Z r2 j
  have hfac : ∀ i j : Fin 6, d * (B i j + matMul P' Z i j) = matMul C R i j := by
    intro i j
    rw [Int.mul_add, hB i j]
    have hCR : matMul C R i j =
        (U i 0 * V 0 j + U i 1 * V 1 j) +
        (d * P' i r0 * Z r0 j +
         (if r1 = r0 then 0 else d * P' i r1) * Z r1 j +
         (if r2 = r0 ∨ r2 = r1 then 0 else d * P' i r2) * Z r2 j) := by
      simp only [matMul, sumFin, C, R]
      have h0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
      have h1 : (1 : Fin 2) = ⟨1, by omega⟩ := rfl
      simp only [Fin.castSucc_mk, Fin.val_mk, Int.zero_add]
      omega
    have hUV : matMul U V i j = U i 0 * V 0 j + U i 1 * V 1 j := by
      simp only [matMul, sumFin, Fin.castSucc_mk, Int.zero_add]
      rfl
    have hPZ : d * matMul P' Z i j =
        d * P' i r0 * Z r0 j +
        (if r1 = r0 then 0 else d * P' i r1) * Z r1 j +
        (if r2 = r0 ∨ r2 = r1 then 0 else d * P' i r2) * Z r2 j := by
      simp only [matMul]
      rw [← sumFin_mul_left]
      have hterm : ∀ k : Fin 6, d * (P' i k * Z k j) =
          (if k = r0 then d * P' i r0 * Z r0 j else 0) +
          (if k = r1 then (if r1 = r0 then 0 else d * P' i r1) * Z r1 j else 0) +
          (if k = r2 then (if r2 = r0 ∨ r2 = r1 then 0 else d * P' i r2) * Z r2 j else 0) := by
        intro k
        by_cases h0 : k = r0
        · subst h0
          by_cases h1 : k = r1
          · subst h1
            by_cases h2 : k = r2
            · subst h2; simp [Int.mul_assoc]
            · simp [h2, Int.mul_assoc]
          · by_cases h2 : k = r2
            · subst h2; simp [h1, Int.mul_assoc]
            · simp [h1, h2, Int.mul_assoc]
        · by_cases h1 : k = r1
          · subst h1
            by_cases h2 : k = r2
            · subst h2; simp [h0, Int.mul_assoc]
            · simp [h0, h2, Int.mul_assoc]
          · by_cases h2 : k = r2
            · subst h2; simp [h0, h1, Int.mul_assoc]
            · have hz : Z k j = 0 := hZ k j h0 h1 h2
              simp [h0, h1, h2, hz]
      rw [sumFin_congr hterm, sumFin_add, sumFin_add, sumFin_single, sumFin_single, sumFin_single]
    rw [hCR, hUV, hPZ]
  have h0 : det 6 (fun i j => d * (B i j + matMul P' Z i j)) = 0 := by
    rw [det_congr hfac]
    exact det_matMul_eq_zero_of_lt (by omega : 5 < 6) C R
  rw [det_scale_mat] at h0
  rcases Int.mul_eq_zero.mp h0 with h | h
  · exact absurd h (powInt_ne_zero hd 6)
  · exact h

theorem det6_rank2_plus_sparse_cols_zero (d : Int) (hd : d ≠ 0)
    (U : Mat 6 2) (V : Mat 2 6) (B P' Z : Mat 6 6)
    (hB : ∀ i j, d * B i j = matMul U V i j)
    (c0 c1 c2 : Fin 6)
    (hZ : ∀ i j, j ≠ c0 → j ≠ c1 → j ≠ c2 → Z i j = 0) :
    det 6 (fun i j => B i j + matMul P' Z i j) = 0 := by
  let Q : Mat 6 6 := fun j i => d * matMul P' Z i j
  have hQ : ∀ j i, j ≠ c0 → j ≠ c1 → j ≠ c2 → Q j i = 0 := by
    intro j i h0 h1 h2
    simp only [Q, matMul]
    have hz : sumFin 6 (fun k => P' i k * Z k j) = 0 := by
      calc sumFin 6 (fun k => P' i k * Z k j)
          = sumFin 6 (fun _ => 0) := by
            apply sumFin_congr; intro k; rw [hZ k j h0 h1 h2, Int.mul_zero]
        _ = 0 := sumFin_zero 6
    rw [hz, Int.mul_zero]
  let C : Mat 6 5 := fun j t =>
    match t.val with
    | 0 => V 0 j
    | 1 => V 1 j
    | 2 => if j = c0 then 1 else 0
    | 3 => if j = c1 ∧ c1 ≠ c0 then 1 else 0
    | _ => if j = c2 ∧ c2 ≠ c0 ∧ c2 ≠ c1 then 1 else 0
  let R : Mat 5 6 := fun t i =>
    match t.val with
    | 0 => U i 0
    | 1 => U i 1
    | 2 => Q c0 i
    | 3 => Q c1 i
    | _ => Q c2 i
  have hfac : ∀ j i : Fin 6, transpose (fun a b => d * (B a b + matMul P' Z a b)) j i = matMul C R j i := by
    intro j i
    simp only [transpose]
    rw [Int.mul_add, hB i j]
    have hUV : matMul U V i j = V 0 j * U i 0 + V 1 j * U i 1 := by
      have h1 : matMul U V i j = U i 0 * V 0 j + U i 1 * V 1 j := by
        simp only [matMul, sumFin, Fin.castSucc_mk, Int.zero_add]; rfl
      rw [h1, Int.mul_comm (U i 0) (V 0 j), Int.mul_comm (U i 1) (V 1 j)]
    have hCR : matMul C R j i =
        (V 0 j * U i 0 + V 1 j * U i 1) +
        ((if j = c0 then 1 else 0) * Q c0 i +
         (if j = c1 ∧ c1 ≠ c0 then 1 else 0) * Q c1 i +
         (if j = c2 ∧ c2 ≠ c0 ∧ c2 ≠ c1 then 1 else 0) * Q c2 i) := by
      simp only [matMul, sumFin, C, R, Fin.castSucc_mk, Fin.val_mk, Int.zero_add]
      omega
    rw [hUV, hCR]
    congr 1
    show Q j i = _
    by_cases h0 : j = c0
    · subst h0
      have h1 : ¬ (j = c1 ∧ c1 ≠ j) := fun ⟨a, b⟩ => b a.symm
      have h2 : ¬ (j = c2 ∧ c2 ≠ j ∧ c2 ≠ c1) := fun ⟨a, b, _⟩ => b a.symm
      simp [h1, h2]
    · by_cases h1 : j = c1
      · subst h1
        have h2 : ¬ (j = c2 ∧ c2 ≠ c0 ∧ c2 ≠ j) := fun ⟨a, _, c⟩ => c a.symm
        simp [h0, h2]
      · by_cases h2 : j = c2
        · subst h2; simp [h0, h1]
        · rw [hQ j i h0 h1 h2]; simp [h0, h1, h2]
  have h0 : det 6 (fun i j => d * (B i j + matMul P' Z i j)) = 0 := by
    rw [← det_transpose, det_congr hfac]
    exact det_matMul_eq_zero_of_lt (by omega : 5 < 6) C R
  rw [det_scale_mat] at h0
  rcases Int.mul_eq_zero.mp h0 with h | h
  · exact absurd h (powInt_ne_zero hd 6)
  · exact h

end Pilot3
