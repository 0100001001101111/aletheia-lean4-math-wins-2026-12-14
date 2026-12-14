import Conjectures.Det

/-!
`Conjectures/Bounds.lean` — Pure-integer determinant bounds (`I_7` for `L ≥ 11`, `I_6` for `L ≥ 15`)
and Frobenius Cauchy-Schwarz / submultiplicativity bounds eliminating `‖Z‖_F^2 ≥ 5` for `L ≥ 15`.
Standalone Lean 4.36.0 core only (zero Mathlib).
-/

namespace Pilot3

open AletheiaSpec

/-! ### Integer absolute value & polynomial positivity helpers -/

def iabs (x : Int) : Int := if x ≥ 0 then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by unfold iabs; split <;> omega
theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by unfold iabs; split <;> split <;> omega
theorem neg_iabs_le (x : Int) : -iabs x ≤ x := by unfold iabs; split <;> omega
theorem le_iabs (x : Int) : x ≤ iabs x := by unfold iabs; split <;> omega
theorem iabs_le_iff (x b : Int) : iabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by unfold iabs; split <;> omega
theorem iabs_add (x y : Int) : iabs (x + y) ≤ iabs x + iabs y := by unfold iabs; split <;> split <;> split <;> omega
theorem iabs_sub (x y : Int) : iabs (x - y) ≤ iabs x + iabs y := by unfold iabs; split <;> split <;> split <;> omega

theorem iabs_mul (x y : Int) : iabs (x * y) = iabs x * iabs y := by
  unfold iabs
  by_cases hx : x ≥ 0 <;> by_cases hy : y ≥ 0
  · have hxy : x * y ≥ 0 := Int.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hy' : -y ≥ 0 := by omega
    have hxy : x * y ≤ 0 := by
      have := Int.mul_nonneg hx hy'
      rw [Int.mul_neg] at this; omega
    by_cases h0 : x * y = 0
    · simp only [hx, hy, ↓reduceIte, h0]
      have hne : y ≠ 0 := by omega
      rcases Int.mul_eq_zero.mp h0 with hx0 | hy0
      · subst hx0; simp
      · exact absurd hy0 hne
    · have hlt : ¬ (x * y ≥ 0) := by omega
      simp [hx, hy, hlt, Int.mul_neg]
  · have hx' : -x ≥ 0 := by omega
    have hxy : x * y ≤ 0 := by
      have := Int.mul_nonneg hx' hy
      rw [Int.neg_mul] at this; omega
    by_cases h0 : x * y = 0
    · simp only [hx, hy, ↓reduceIte, h0]
      have hne : x ≠ 0 := by omega
      rcases Int.mul_eq_zero.mp h0 with hx0 | hy0
      · exact absurd hx0 hne
      · subst hy0; simp
    · have hlt : ¬ (x * y ≥ 0) := by omega
      simp [hx, hy, hlt, Int.neg_mul]
  · have hx' : -x ≥ 0 := by omega
    have hy' : -y ≥ 0 := by omega
    have hxy : x * y ≥ 0 := by
      have := Int.mul_nonneg hx' hy'
      rw [Int.neg_mul_neg] at this; exact this
    simp [hx, hy, hxy, Int.neg_mul_neg]

theorem iabs_signInt (k : Nat) : iabs (signInt k) = 1 := by
  unfold signInt iabs
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

theorem iabs_sumFin_le {n : Nat} (f : Fin n → Int) :
    iabs (sumFin n f) ≤ sumFin n (fun i => iabs (f i)) := by
  induction n with
  | zero => simp [sumFin, iabs]
  | succ n ih =>
    simp only [sumFin]
    have h1 := iabs_add (sumFin n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)
    have h2 := ih (fun i => f i.castSucc)
    omega

theorem mul_le_mul_nonneg {a b c d : Int} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := by omega
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd hb
  omega

theorem powInt_nonneg {x : Int} (hx : 0 ≤ x) (k : Nat) : 0 ≤ powInt x k := by
  induction k with
  | zero => simp [powInt]
  | succ k ih => exact Int.mul_nonneg ih hx

theorem powInt_pos {x : Int} (hx : 0 < x) (k : Nat) : 0 < powInt x k := by
  induction k with
  | zero => simp [powInt]
  | succ k ih => exact Int.mul_pos ih hx

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at this
    exact this

theorem two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h := sq_nonneg (a - b)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a] at h
  omega

theorem ofNat_nonneg (k : Nat) : 0 ≤ Int.ofNat k := Int.natCast_nonneg k
theorem ofNat_succ (k : Nat) : Int.ofNat (k + 1) = Int.ofNat k + 1 := Int.natCast_succ k

theorem iabs_sq (x : Int) : iabs x * iabs x = x * x := by
  unfold iabs
  by_cases h : x ≥ 0
  · simp [h]
  · simp [h, Int.neg_mul_neg]

theorem mul4_rearr (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

theorem sumFin_const (m : Nat) (v : Int) : sumFin m (fun _ => v) = Int.ofNat m * v := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    rw [ofNat_succ, Int.add_mul, Int.one_mul]

theorem succAbove_inj {n : Nat} (p : Fin (n + 1)) {a b : Fin n} (h : succAbove p a = succAbove p b) : a = b := by
  have hv := congrArg Fin.val h
  simp only [succAbove_val] at hv
  apply Fin.ext
  by_cases ha : a.val < p.val <;> by_cases hb : b.val < p.val <;> simp [ha, hb] at hv <;> omega

theorem iabs_mul_le_sq_avg (a b : Int) : 2 * iabs (a * b) ≤ a * a + b * b := by
  have h1 := two_mul_le_sq_add_sq (iabs a) (iabs b)
  rw [iabs_sq a, iabs_sq b] at h1
  rw [iabs_mul]
  exact h1

/-! ### Recursive Permanent Bound `permBound n r D E` -/

/-- Exact recursive permanent upper bound for an `n × n` matrix having at most `r` entries bounded by `D`
    (at most one per row and at most one per column) and all other entries bounded by `E`. -/
def permBound : (n : Nat) → (r : Nat) → Int → Int → Int
  | 0, _, _, _ => 1
  | n + 1, 0, _, E => Int.ofNat (n + 1) * E * permBound n 0 0 E
  | n + 1, r + 1, D, E =>
    D * permBound n r D E +
    Int.ofNat r * E * permBound n (r - 1) D E +
    Int.ofNat (n - r) * E * permBound n r D E

theorem permBound_nonneg (n r : Nat) (D E : Int) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    0 ≤ permBound n r D E := by
  induction n generalizing r D with
  | zero => simp [permBound]
  | succ n ih =>
    cases r with
    | zero =>
      simp only [permBound]
      exact Int.mul_nonneg (Int.mul_nonneg (ofNat_nonneg _) hE) (ih 0 0 (Int.le_refl 0))
    | succ r =>
      simp only [permBound]
      have h1 := Int.mul_nonneg hD (ih r D hD)
      have h2 := Int.mul_nonneg (Int.mul_nonneg (ofNat_nonneg r) hE) (ih (r - 1) D hD)
      have h3 := Int.mul_nonneg (Int.mul_nonneg (ofNat_nonneg (n - r)) hE) (ih r D hD)
      omega

theorem permBound_mono_r (n : Nat) (D E : Int) (hE : 0 ≤ E) (hED : E ≤ D) :
    ∀ r1 r2 : Nat, r1 ≤ r2 → r2 ≤ n → permBound n r1 D E ≤ permBound n r2 D E := by
  have hstep : ∀ (m : Nat) (r : Nat), r + 1 ≤ m → permBound m r D E ≤ permBound m (r + 1) D E := by
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      have hD : 0 ≤ D := by omega
      cases r with
      | zero =>
        simp only [permBound]
        have hP0 : 0 ≤ permBound m 0 D E := permBound_nonneg m 0 D E hD hE
        have hP0_eq : permBound m 0 0 E = permBound m 0 D E := by
          clear ih hr hP0
          induction m with
          | zero => rfl
          | succ k ihk => simp only [permBound, ihk]
        rw [hP0_eq]
        have hcoeff : Int.ofNat (m + 1) * E ≤ D + Int.ofNat m * E := by
          rw [ofNat_succ, Int.add_mul, Int.one_mul]; omega
        have hmul := Int.mul_le_mul_of_nonneg_right hcoeff hP0
        rw [Int.add_mul] at hmul
        have h0 : Int.ofNat 0 = 0 := rfl
        rw [h0, Int.zero_mul, Int.zero_mul, Int.add_zero, Nat.sub_zero]
        exact hmul
      | succ r =>
        simp only [permBound]
        have h1 : r + 1 ≤ m := by omega
        have hP_r : permBound m r D E ≤ permBound m (r + 1) D E := ih r h1
        have hP_rm1 : permBound m (r - 1) D E ≤ permBound m r D E := by
          cases r with
          | zero => exact Int.le_refl _
          | succ r' => exact ih r' (by omega)
        have hm_sub : Int.ofNat (m - r) = Int.ofNat (m - (r + 1)) + 1 := by
          have : m - r = (m - (r + 1)) + 1 := by omega
          rw [this, ofNat_succ]
        have hr_add : Int.ofNat (r + 1) = Int.ofNat r + 1 := ofNat_succ r
        have ht1 : D * permBound m r D E ≤ D * permBound m (r + 1) D E :=
          Int.mul_le_mul_of_nonneg_left hP_r hD
        have ht2 : Int.ofNat r * E * permBound m (r - 1) D E ≤ Int.ofNat r * E * permBound m r D E :=
          Int.mul_le_mul_of_nonneg_left hP_rm1 (Int.mul_nonneg (ofNat_nonneg r) hE)
        have ht3 : Int.ofNat (m - (r + 1)) * E * permBound m r D E ≤ Int.ofNat (m - (r + 1)) * E * permBound m (r + 1) D E :=
          Int.mul_le_mul_of_nonneg_left hP_r (Int.mul_nonneg (ofNat_nonneg (m - (r + 1))) hE)
        have hLHS : Int.ofNat (m - r) * E * permBound m r D E =
                    Int.ofNat (m - (r + 1)) * E * permBound m r D E + E * permBound m r D E := by
          rw [hm_sub, Int.add_mul, Int.one_mul, Int.add_mul]
        have hRHS : Int.ofNat (r + 1) * E * permBound m r D E =
                    Int.ofNat r * E * permBound m r D E + E * permBound m r D E := by
          rw [hr_add, Int.add_mul, Int.one_mul, Int.add_mul]
        have hsub_eq : r + 1 - 1 = r := Nat.add_sub_cancel r 1
        rw [hsub_eq, hLHS, hRHS]
        omega
  intro r1 r2 h12 h2n
  induction h12 with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans (ih (by omega)) (hstep n _ h2n)

/-- Helper: map `Fin (n+1) \ {c}` down to `Fin n` (left inverse of `succAbove c`). -/
def predAbove {n : Nat} (c : Fin (n + 1)) (j : Fin (n + 1)) (hne : j ≠ c) : Fin n :=
  if hlt : j.val < c.val then ⟨j.val, by have := c.isLt; omega⟩
  else ⟨j.val - 1, by
    have hv : j.val ≠ c.val := fun h => hne (Fin.ext h)
    have hj := j.isLt
    omega⟩

theorem succAbove_predAbove {n : Nat} (c j : Fin (n + 1)) (hne : j ≠ c) :
    succAbove c (predAbove c j hne) = j := by
  apply Fin.ext
  rw [succAbove_val]
  unfold predAbove
  have hv : j.val ≠ c.val := fun h => hne (Fin.ext h)
  split
  · rename_i hlt; simp [hlt]
  · rename_i hge; simp only [show ¬ (j.val - 1 < c.val) by omega, ↓reduceIte]; omega

theorem predAbove_inj {n : Nat} (c j1 j2 : Fin (n + 1)) (h1 : j1 ≠ c) (h2 : j2 ≠ c)
    (heq : predAbove c j1 h1 = predAbove c j2 h2) : j1 = j2 := by
  have := congrArg (succAbove c) heq
  rw [succAbove_predAbove, succAbove_predAbove] at this
  exact this

/-- Core inductive permanent bound on `iabs (det n M)`! -/
theorem iabs_det_le_permBound (n : Nat) (D E : Int) (hE : 0 ≤ E) (hED : E ≤ D) :
    ∀ (M : Mat n n) (bigCol : Fin n → Option (Fin n)),
      (∀ i j, if bigCol i = some j then iabs (M i j) ≤ D else iabs (M i j) ≤ E) →
      (∀ i1 i2 j, bigCol i1 = some j → bigCol i2 = some j → i1 = i2) →
      iabs (det n M) ≤ permBound n ((List.finRange n).countP (fun i => (bigCol i).isSome)) D E := by
  have hD : 0 ≤ D := by omega
  induction n with
  | zero =>
    intro M bigCol _ _
    simp [det, iabs, permBound]
  | succ n ih =>
    intro M bigCol hbound hinj
    let r := (List.finRange (n + 1)).countP (fun i => (bigCol i).isSome)
    -- Case 1: r = 0 (no big entries at all!)
    cases hr : r with
    | zero =>
      have hallE : ∀ i j, iabs (M i j) ≤ E := by
        intro i j
        have hnone : (bigCol i).isSome = false := by
          have hmem : i ∈ List.finRange (n + 1) := List.mem_finRange i
          have h0 : ∀ L : List (Fin (n + 1)), L.countP (fun x => (bigCol x).isSome) = 0 → ∀ x ∈ L, (bigCol x).isSome = false := by
            intro L hc x hx
            induction L with
            | nil => cases hx
            | cons y ys ihy =>
              simp only [List.countP_cons] at hc
              cases hb : (bigCol y).isSome
              · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
                cases List.mem_cons.mp hx with
                | inl hxy => subst hxy; exact hb
                | inr hxs => exact ihy hc hxs
              · simp only [hb, ↓reduceIte] at hc; omega
          exact h0 (List.finRange (n + 1)) hr i hmem
        have hb := hbound i j
        cases hbi : bigCol i with
        | none => simpa [hbi] using hb
        | some _ => simp [hbi] at hnone
      show iabs (det (n + 1) M) ≤ permBound (n + 1) r D E
      rw [hr]
      simp only [det, permBound]
      have hP0_eq : permBound n 0 0 E = permBound n 0 D E := by
        clear ih hr hbound hinj hallE
        induction n with
        | zero => rfl
        | succ k ihk => simp only [permBound, ihk]
      have hstep : iabs (sumFin (n + 1) (fun j => signInt j.val * M 0 j * det n (minor M 0 j))) ≤
                   sumFin (n + 1) (fun _ => E * permBound n 0 0 E) := by
        refine Int.le_trans (iabs_sumFin_le _) (sumFin_le (fun j => ?_))
        rw [iabs_mul, iabs_mul, iabs_signInt, Int.one_mul, hP0_eq]
        have hm := ih (minor M 0 j) (fun _ => none)
          (fun a b => by simp; exact hallE _ _)
          (fun _ _ _ h => by cases h)
        have hc0 : (List.finRange n).countP (fun _ : Fin n => (none : Option (Fin n)).isSome) = 0 := by simp
        rw [hc0] at hm
        exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) (hallE 0 j) hm
      rw [sumFin_const, ← Int.mul_assoc] at hstep
      exact hstep
    | succ r' =>
      have hex : ∃ i0 : Fin (n + 1), (bigCol i0).isSome = true := by
        have hpos : (List.finRange (n + 1)).countP (fun i => (bigCol i).isSome) > 0 := by omega
        have hfind : ∀ L : List (Fin (n + 1)), L.countP (fun i => (bigCol i).isSome) > 0 → ∃ x ∈ L, (bigCol x).isSome = true := by
          intro L h
          induction L with
          | nil => simp at h
          | cons y ys ihy =>
            simp only [List.countP_cons] at h
            cases hb : (bigCol y).isSome
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
              rcases ihy h with ⟨x, hx, hbx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hbx⟩
            · exact ⟨y, List.mem_cons_self .., hb⟩
        rcases hfind (List.finRange (n + 1)) hpos with ⟨i0, _, hi0⟩
        exact ⟨i0, hi0⟩
      rcases hex with ⟨i0, hi0⟩
      cases hc0 : bigCol i0 with
      | none => simp [hc0] at hi0
      | some c0 =>
        show iabs (det (n + 1) M) ≤ permBound (n + 1) r D E
        rw [hr, det_laplace_row M i0]
        let subBig (j : Fin (n + 1)) : Fin n → Option (Fin n) := fun a =>
          match bigCol (succAbove i0 a) with
          | none => none
          | some c => if hne : c = j then none else some (predAbove j c hne)
        have hsub_bound : ∀ (j : Fin (n + 1)) (a b : Fin n),
            if subBig j a = some b then iabs (minor M i0 j a b) ≤ D else iabs (minor M i0 j a b) ≤ E := by
          intro j a b
          have hb := hbound (succAbove i0 a) (succAbove j b)
          have hopt : bigCol (succAbove i0 a) = none ∨ ∃ c, bigCol (succAbove i0 a) = some c := by
            cases bigCol (succAbove i0 a) with
            | none => exact Or.inl rfl
            | some c => exact Or.inr ⟨c, rfl⟩
          rcases hopt with hbc | ⟨c, hbc⟩
          · simp only [subBig, minor, hbc] at hb ⊢
            simpa using hb
          · simp only [subBig, minor, hbc] at hb ⊢
            by_cases hcj : c = j
            · subst hcj
              have hne : c ≠ succAbove c b := (succAbove_ne c b).symm
              simp only [↓reduceDIte]
              simpa [hne] using hb
            · simp only [hcj, ↓reduceDIte]
              by_cases hpb : predAbove j c hcj = b
              · subst hpb
                have hsb := succAbove_predAbove j c hcj
                simpa [hsb] using hb
              · have hsb : c ≠ succAbove j b := by
                  intro heq; apply hpb
                  have h1 := (succAbove_predAbove j c hcj).trans heq
                  exact succAbove_inj j h1
                simpa [hpb, hsb] using hb
        have hsub_inj : ∀ (j : Fin (n + 1)) (a1 a2 b : Fin n),
            subBig j a1 = some b → subBig j a2 = some b → a1 = a2 := by
          intro j a1 a2 b h1 h2
          simp only [subBig] at h1 h2
          cases hb1 : bigCol (succAbove i0 a1) with
          | none => simp [hb1] at h1
          | some c1 =>
            cases hb2 : bigCol (succAbove i0 a2) with
            | none => simp [hb2] at h2
            | some c2 =>
              simp only [hb1] at h1; simp only [hb2] at h2
              split at h1; · cases h1
              split at h2; · cases h2
              rename_i hne1 hne2
              have heq1 : predAbove j c1 hne1 = b := Option.some.inj h1
              have heq2 : predAbove j c2 hne2 = b := Option.some.inj h2
              have hc12 : c1 = c2 := predAbove_inj j c1 c2 hne1 hne2 (heq1.trans heq2.symm)
              subst hc12
              have hsa : succAbove i0 a1 = succAbove i0 a2 := hinj _ _ c1 hb1 hb2
              have hv := congrArg Fin.val hsa
              simp only [succAbove_val] at hv
              apply Fin.ext; split at hv <;> split at hv <;> omega
        -- Count how many `a : Fin n` have `(subBig j a).isSome`!
        -- Notice: `(List.finRange (n + 1)).countP (isSome ∘ bigCol) = r' + 1`, and row `i0` has `some c0`.
        -- So among `a : Fin n`, `bigCol (succAbove i0 a)` has `r'` `some`s!
        -- Let `hitsOther j` be true iff `∃ a : Fin n, bigCol (succAbove i0 a) = some j`.
        have hcnt_other : (List.finRange n).countP (fun a => (bigCol (succAbove i0 a)).isSome) = r' := by
          -- Sum over `Fin (n+1)` equals `1 + sum over Fin n` via `sumFin_split_at`!
          have hsum_countP : ∀ (m : Nat) (p : Fin m → Bool),
              Int.ofNat ((List.finRange m).countP p) = sumFin m (fun i => if p i then 1 else 0) := by
            intro m p
            have hgen : ∀ (k : Nat) (hk : k ≤ m),
                Int.ofNat (((List.finRange m).take k).countP p) =
                sumFin k (fun i => if p ⟨i.val, by omega⟩ then 1 else 0) := by
              intro k
              induction k with
              | zero => intro _; simp [sumFin]
              | succ k ihk =>
                intro hk
                have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
                  have hlt : k < (List.finRange m).length := by rw [List.length_finRange]; exact hk
                  rw [List.take_succ_eq_append_getElem hlt]
                  simp [List.getElem_finRange]
                rw [htake, List.countP_append, List.countP_cons, List.countP_nil]
                simp only [sumFin]
                have := ihk (by omega)
                cases p ⟨k, hk⟩ <;> simp <;> omega
            have hfull := hgen m (Nat.le_refl m)
            rw [List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl m)] at hfull
            exact hfull
          have h1 : Int.ofNat r = sumFin (n + 1) (fun i => if (bigCol i).isSome then 1 else 0) := hsum_countP (n + 1) _
          have h2 : Int.ofNat ((List.finRange n).countP (fun a => (bigCol (succAbove i0 a)).isSome)) =
                    sumFin n (fun a => if (bigCol (succAbove i0 a)).isSome then 1 else 0) := hsum_countP n _
          rw [sumFin_split_at i0] at h1
          simp only [hc0, Option.isSome_some, ↓reduceIte] at h1
          have hr_eq : Int.ofNat r = Int.ofNat r' + 1 := by rw [hr, ofNat_succ]
          have hsum_eq : Int.ofNat ((List.finRange n).countP (fun a => (bigCol (succAbove i0 a)).isSome)) = Int.ofNat r' := by omega
          exact Int.ofNat.inj hsum_eq
        let colHit (j : Fin (n + 1)) : Bool :=
          (List.finRange n).any (fun a => bigCol (succAbove i0 a) == some j)
        have hcnt_sub : ∀ j : Fin (n + 1),
            (List.finRange n).countP (fun a => (subBig j a).isSome) = if colHit j then r' - 1 else r' := by
          intro j
          have hdiff : ∀ (L : List (Fin n)), L.Nodup →
              (∀ a1 a2, a1 ∈ L → a2 ∈ L → bigCol (succAbove i0 a1) = some j → bigCol (succAbove i0 a2) = some j → a1 = a2) →
              L.countP (fun a => (subBig j a).isSome) + (if L.any (fun a => bigCol (succAbove i0 a) == some j) then 1 else 0) =
              L.countP (fun a => (bigCol (succAbove i0 a)).isSome) := by
            intro L hnd hinjL
            induction L with
            | nil => simp
            | cons x xs ihxs =>
              have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
              have hrec := ihxs hxsnd (fun a1 a2 h1 h2 => hinjL a1 a2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2))
              simp only [List.countP_cons, List.any_cons]
              have hsub_x : (subBig j x).isSome = match bigCol (succAbove i0 x) with
                | none => false | some c => decide (c ≠ j) := by
                simp only [subBig]; cases bigCol (succAbove i0 x) with
                | none => rfl
                | some c => by_cases h : c = j <;> simp [h]
              rw [hsub_x]
              have hopt : bigCol (succAbove i0 x) = none ∨ ∃ c, bigCol (succAbove i0 x) = some c := by
                cases bigCol (succAbove i0 x) with
                | none => exact Or.inl rfl
                | some c => exact Or.inr ⟨c, rfl⟩
              rcases hopt with hbx | ⟨c, hbx⟩
              · simp only [hbx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
                  show (none == some j) = false from rfl, Bool.false_or]
                exact hrec
              · simp only [hbx]
                by_cases hcj : c = j
                · subst hcj
                  have hxs_any : xs.any (fun a => bigCol (succAbove i0 a) == some c) = false := by
                    cases h : xs.any (fun a => bigCol (succAbove i0 a) == some c) with
                    | false => rfl
                    | true =>
                      rcases List.any_eq_true.mp h with ⟨y, hy, hby⟩
                      have hby' : bigCol (succAbove i0 y) = some c := beq_iff_eq.mp hby
                      have hxy : x = y := hinjL x y (List.mem_cons_self ..) (List.mem_cons_of_mem _ hy) hbx hby'
                      subst hxy; exact absurd hy hxnot
                  rw [hxs_any] at hrec
                  simp [hxs_any] at hrec ⊢
                  omega
                · have hbeq : (some c == some j) = false := by
                    cases h : (some c == some j) with
                    | false => rfl
                    | true => exact absurd (Option.some.inj (beq_iff_eq.mp h)) hcj
                  simp only [hcj, ne_eq, not_false_eq_true, decide_true, hbeq, Bool.false_or, Option.isSome_some, ↓reduceIte]
                  omega
          have hmain := hdiff (List.finRange n) (List.nodup_finRange n) (fun a1 a2 _ _ h1 h2 => by
            have hsa := hinj _ _ j h1 h2
            have hv := congrArg Fin.val hsa
            simp only [succAbove_val] at hv
            apply Fin.ext; split at hv <;> split at hv <;> omega)
          rw [hcnt_other] at hmain
          cases hch : colHit j <;> simp [colHit, hch] at hmain ⊢ <;> omega
        -- Notice `colHit c0 = false` (since `i0` already owns `some c0`!)
        have hhit_c0 : colHit c0 = false := by
          cases h : colHit c0 with
          | false => rfl
          | true =>
            rcases List.any_eq_true.mp h with ⟨a, _, ha⟩
            have ha' : bigCol (succAbove i0 a) = some c0 := beq_iff_eq.mp ha
            have heq := hinj (succAbove i0 a) i0 c0 ha' hc0
            exact absurd heq (succAbove_ne i0 a)
        -- Count of `j ≠ c0` with `colHit j = true` is `r'`!
        -- Prove directly: sum of `(if colHit j then 1 else 0)` over `j : Fin (n+1)` equals `r'`!
        have hsum_colHit : sumFin (n + 1) (fun j => if colHit j then 1 else 0) = Int.ofNat r' := by
          -- Each `a : Fin n` with `bigCol (succAbove i0 a) = some c` contributes 1 to `j = c` (and distinct `a` give distinct `c`)!
          have hrow_eq : ∀ j : Fin (n + 1),
              (if colHit j then (1 : Int) else 0) =
              sumFin n (fun a => if bigCol (succAbove i0 a) = some j then 1 else 0) := by
            intro j
            cases hch : colHit j with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              symm
              calc sumFin n (fun a => if bigCol (succAbove i0 a) = some j then 1 else 0)
                  = sumFin n (fun _ => 0) := by
                    apply sumFin_congr; intro a
                    by_cases heq : bigCol (succAbove i0 a) = some j
                    · exfalso
                      have htrue : colHit j = true := List.any_eq_true.mpr ⟨a, List.mem_finRange a, beq_iff_eq.mpr heq⟩
                      rw [hch] at htrue; cases htrue
                    · simp [heq]
                _ = 0 := sumFin_zero n
            | true =>
              simp only [↓reduceIte]
              rcases List.any_eq_true.mp hch with ⟨a0, _, ha0⟩
              have ha0' : bigCol (succAbove i0 a0) = some j := beq_iff_eq.mp ha0
              symm
              calc sumFin n (fun a => if bigCol (succAbove i0 a) = some j then 1 else 0)
                  = sumFin n (fun a => if a = a0 then 1 else 0) := by
                    apply sumFin_congr; intro a
                    by_cases ha : a = a0
                    · subst ha; simp [ha0']
                    · have hne : bigCol (succAbove i0 a) ≠ some j := by
                        intro hEq
                        have hsa := hinj _ _ j hEq ha0'
                        have hv := congrArg Fin.val hsa
                        simp only [succAbove_val] at hv
                        apply ha; apply Fin.ext; split at hv <;> split at hv <;> omega
                      simp [ha, hne]
                _ = 1 := sumFin_single a0 1
          rw [sumFin_congr hrow_eq, sumFin_comm]
          have hinner : ∀ a : Fin n,
              sumFin (n + 1) (fun j => if bigCol (succAbove i0 a) = some j then 1 else 0) =
              if (bigCol (succAbove i0 a)).isSome then 1 else 0 := by
            intro a
            cases hba : bigCol (succAbove i0 a) with
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              calc sumFin (n + 1) (fun j => if (none : Option (Fin (n + 1))) = some j then 1 else 0)
                  = sumFin (n + 1) (fun _ => 0) := sumFin_congr (fun _ => by simp)
                _ = 0 := sumFin_zero (n + 1)
            | some c =>
              simp only [Option.isSome_some, ↓reduceIte]
              calc sumFin (n + 1) (fun j => if some c = some j then 1 else 0)
                  = sumFin (n + 1) (fun j => if j = c then 1 else 0) :=
                    sumFin_congr (fun j => by
                      by_cases h : j = c
                      · subst h; simp
                      · have hne : ¬ (some c = some j) := fun heq => h (Option.some.inj heq).symm
                        simp [h, hne])
                _ = 1 := sumFin_single c 1
          rw [sumFin_congr hinner]
          -- Equals `Int.ofNat r'` by `hcnt_other`!
          have hsum_countP : ∀ (m : Nat) (p : Fin m → Bool),
              Int.ofNat ((List.finRange m).countP p) = sumFin m (fun i => if p i then 1 else 0) := by
            intro m p
            have hgen : ∀ (k : Nat) (hk : k ≤ m),
                Int.ofNat (((List.finRange m).take k).countP p) =
                sumFin k (fun i => if p ⟨i.val, by omega⟩ then 1 else 0) := by
              intro k
              induction k with
              | zero => intro _; simp [sumFin]
              | succ k ihk =>
                intro hk
                have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
                  have hlt : k < (List.finRange m).length := by rw [List.length_finRange]; exact hk
                  rw [List.take_succ_eq_append_getElem hlt]; simp [List.getElem_finRange]
                rw [htake, List.countP_append, List.countP_cons, List.countP_nil]
                simp only [sumFin]; have := ihk (by omega)
                cases p ⟨k, hk⟩ <;> simp <;> omega
            have hfull := hgen m (Nat.le_refl m)
            rw [List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl m)] at hfull
            exact hfull
          rw [← hsum_countP n (fun a => (bigCol (succAbove i0 a)).isSome), hcnt_other]
        -- Also note `r' ≤ n` (since `countP ≤ length = n`)
        have hr'_le : r' ≤ n := by
          rw [← hcnt_other]
          calc (List.finRange n).countP (fun a => (bigCol (succAbove i0 a)).isSome)
              ≤ (List.finRange n).length := List.countP_le_length
            _ = n := List.length_finRange
        -- Now bound the Laplace expansion term-by-term!
        let boundJ (j : Fin (n + 1)) : Int :=
          if j = c0 then D * permBound n r' D E
          else if colHit j then E * permBound n (r' - 1) D E
          else E * permBound n r' D E
        have hterm : ∀ j : Fin (n + 1),
            iabs (signInt (i0.val + j.val) * M i0 j * det n (minor M i0 j)) ≤ boundJ j := by
          intro j
          rw [iabs_mul, iabs_mul, iabs_signInt, Int.one_mul]
          have hdet_sub := ih (minor M i0 j) (subBig j) (hsub_bound j) (hsub_inj j)
          rw [hcnt_sub j] at hdet_sub
          have hM := hbound i0 j
          simp only [hc0] at hM
          by_cases hjc : j = c0
          · subst hjc
            simp only [boundJ, ↓reduceIte, hhit_c0, Bool.false_eq_true] at hdet_sub ⊢
            simp only [↓reduceIte] at hM
            exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) hM hdet_sub
          · have hne : ¬ (some c0 = some j) := fun h => hjc (Option.some.inj h).symm
            simp only [hne, ↓reduceIte] at hM
            simp only [boundJ, hjc, ↓reduceIte]
            cases hch : colHit j <;> simp only [hch, ↓reduceIte, Bool.false_eq_true] at hdet_sub ⊢
            · exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) hM hdet_sub
            · exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) hM hdet_sub
        have htotal := Int.le_trans (iabs_sumFin_le _) (sumFin_le hterm)
        -- Evaluate `sumFin (n + 1) boundJ = permBound (n + 1) (r' + 1) D E`!
        have heval : sumFin (n + 1) boundJ = permBound (n + 1) (r' + 1) D E := by
          rw [sumFin_split_at c0 boundJ]
          have hc0_val : boundJ c0 = D * permBound n r' D E := by simp [boundJ]
          rw [hc0_val]
          -- Rewrite each `j ≠ c0` term as `E * P(r') + (if colHit j then E * P(r'-1) - E * P(r') else 0)`!
          have hsplit_rest : ∀ b : Fin n, boundJ (succAbove c0 b) =
              E * permBound n r' D E +
              (if colHit (succAbove c0 b) then 1 else 0) * (E * permBound n (r' - 1) D E - E * permBound n r' D E) := by
            intro b
            have hne : succAbove c0 b ≠ c0 := succAbove_ne c0 b
            simp only [boundJ, hne, ↓reduceIte]
            cases colHit (succAbove c0 b) <;> simp <;> omega
          rw [sumFin_congr hsplit_rest, sumFin_add, sumFin_mul_right (fun b => if colHit (succAbove c0 b) then (1 : Int) else 0), sumFin_const]
          have hsum_rest_hit : sumFin n (fun b => if colHit (succAbove c0 b) then (1 : Int) else 0) = Int.ofNat r' := by
            have h := hsum_colHit
            rw [sumFin_split_at c0 (fun j => if colHit j then (1 : Int) else 0)] at h
            simp only [hhit_c0, Bool.false_eq_true, ↓reduceIte, Int.zero_add] at h
            exact h
          rw [hsum_rest_hit]
          simp only [permBound]
          have hnr : Int.ofNat (n - r') = Int.ofNat n - Int.ofNat r' := by
            have h1 : (n - r') + r' = n := Nat.sub_add_cancel hr'_le
            have h2 : Int.ofNat (n - r') + Int.ofNat r' = Int.ofNat n := by
              rw [show Int.ofNat (n - r') + Int.ofNat r' = Int.ofNat ((n - r') + r') from rfl, h1]
            omega
          rw [hnr, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          omega
        rw [heval] at htotal
        exact htotal

/-! ### Univariate Polynomial Positivity Engine (Pure `Int`, Zero `Classical.choice`!) -/

def pAdd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

def pSub : List Int → List Int → List Int
  | [], b => b.map (fun y => -y)
  | a, [] => a
  | x :: xs, y :: ys => (x - y) :: pSub xs ys

def pScale (c : Int) (a : List Int) : List Int :=
  a.map (fun x => c * x)

def pMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, b => pAdd (pScale x b) (0 :: pMul xs b)

def pPow (a : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => pMul (pPow a k) a

def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

theorem evalPoly_add (a b : List Int) (x : Int) :
    evalPoly (pAdd a b) x = evalPoly a x + evalPoly b x := by
  induction a generalizing b with
  | nil => simp [pAdd, evalPoly]
  | cons a as ih =>
    cases b with
    | nil => simp [pAdd, evalPoly]
    | cons b bs =>
      simp only [pAdd, evalPoly, ih bs, Int.mul_add]
      omega

theorem evalPoly_neg (b : List Int) (x : Int) :
    evalPoly (b.map (fun y => -y)) x = -evalPoly b x := by
  induction b with
  | nil => simp [evalPoly]
  | cons b bs ih =>
    simp only [List.map_cons, evalPoly, ih, Int.mul_neg]
    omega

theorem evalPoly_sub (a b : List Int) (x : Int) :
    evalPoly (pSub a b) x = evalPoly a x - evalPoly b x := by
  induction a generalizing b with
  | nil => simp [pSub, evalPoly, evalPoly_neg]
  | cons a as ih =>
    cases b with
    | nil => simp [pSub, evalPoly]
    | cons b bs =>
      simp only [pSub, evalPoly, ih bs, Int.mul_sub]
      omega

theorem evalPoly_scale (c : Int) (a : List Int) (x : Int) :
    evalPoly (pScale c a) x = c * evalPoly a x := by
  induction a with
  | nil => simp [pScale, evalPoly]
  | cons a as ih =>
    simp only [pScale, List.map_cons, evalPoly] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_left_comm x c]

theorem evalPoly_mul (a b : List Int) (x : Int) :
    evalPoly (pMul a b) x = evalPoly a x * evalPoly b x := by
  induction a with
  | nil => simp [pMul, evalPoly]
  | cons a as ih =>
    simp only [pMul, evalPoly_add, evalPoly_scale, evalPoly, ih, Int.zero_add]
    rw [Int.add_mul, Int.mul_assoc]

theorem evalPoly_pow (a : List Int) (k : Nat) (x : Int) :
    evalPoly (pPow a k) x = powInt (evalPoly a x) k := by
  induction k with
  | zero => simp [pPow, evalPoly, powInt]
  | succ k ih => simp only [pPow, evalPoly_mul, ih, powInt]

theorem evalPoly_nonneg (a : List Int) (x : Int) (hx : 0 ≤ x)
    (hall : a.all (fun c => decide (0 ≤ c)) = true) : 0 ≤ evalPoly a x := by
  induction a with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalPoly]
    have hrest := Int.mul_nonneg hx (ih hall.2)
    omega

theorem evalPoly_pos (a : List Int) (x : Int) (hx : 0 ≤ x)
    (hall : a.all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < a.headD 0) : 0 < evalPoly a x := by
  cases a with
  | nil => simp [List.headD] at hhead
  | cons c cs =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.headD] at hhead
    simp only [evalPoly]
    have hrest := Int.mul_nonneg hx (evalPoly_nonneg cs x hx hall.2)
    omega

/-! ### Exact `I_7` Determinant Bounds (`L ≥ 11`) -> `i7_obstruction_core` -/

def i7Lower : Nat → Int → Int
  | 0, _ => 1
  | n + 1, L => (L * L - L) * i7Lower n L - Int.ofNat n * L * permBound n (n - 1) (L * L + L) L

def permBoundPoly : (n : Nat) → (r : Nat) → List Int → List Int → List Int
  | 0, _, _, _ => [1]
  | n + 1, 0, _, E => pMul (pScale (Int.ofNat (n + 1)) E) (permBoundPoly n 0 [0] E)
  | n + 1, r + 1, D, E =>
    pAdd (pAdd (pMul D (permBoundPoly n r D E))
               (pMul (pScale (Int.ofNat r) E) (permBoundPoly n (r - 1) D E)))
         (pMul (pScale (Int.ofNat (n - r)) E) (permBoundPoly n r D E))

theorem evalPoly_permBoundPoly (n r : Nat) (D E : List Int) (x : Int) :
    evalPoly (permBoundPoly n r D E) x = permBound n r (evalPoly D x) (evalPoly E x) := by
  induction n generalizing r D with
  | zero => simp [permBoundPoly, permBound, evalPoly]
  | succ n ih =>
    cases r with
    | zero =>
      simp only [permBoundPoly, permBound, evalPoly_mul, evalPoly_scale, ih 0 [0]]
      have h0 : evalPoly [0] x = 0 := by simp [evalPoly]
      rw [h0]
    | succ r =>
      simp only [permBoundPoly, permBound, evalPoly_add, evalPoly_mul, evalPoly_scale, ih]

def i7LowerPoly : Nat → List Int → List Int
  | 0, _ => [1]
  | n + 1, L =>
    pSub (pMul (pSub (pMul L L) L) (i7LowerPoly n L))
         (pMul (pScale (Int.ofNat n) L) (permBoundPoly n (n - 1) (pAdd (pMul L L) L) L))

theorem evalPoly_i7LowerPoly (n : Nat) (L : List Int) (x : Int) :
    evalPoly (i7LowerPoly n L) x = i7Lower n (evalPoly L x) := by
  induction n with
  | zero => simp [i7LowerPoly, i7Lower, evalPoly]
  | succ n ih =>
    simp only [i7LowerPoly, i7Lower, evalPoly_sub, evalPoly_mul, evalPoly_scale, evalPoly_add, evalPoly_permBoundPoly, ih]

theorem i7Lower_pos_all (L : Int) (hL : L ≥ 11) (k : Nat) (hk : k ≤ 7) : 0 < i7Lower k L := by
  let t : Int := L - 11
  have ht : 0 ≤ t := by omega
  have hLt : evalPoly [11, 1] t = L := by simp [evalPoly, t]; omega
  rw [← hLt, ← evalPoly_i7LowerPoly]
  match k with
  | 0 => exact evalPoly_pos _ t ht (by decide) (by decide)
  | 1 => exact evalPoly_pos _ t ht (by decide) (by decide)
  | 2 => exact evalPoly_pos _ t ht (by decide) (by decide)
  | 3 => exact evalPoly_pos _ t ht (by decide) (by decide)
  | 4 => exact evalPoly_pos _ t ht (by decide) (by decide)
  | 5 => exact evalPoly_pos _ t ht (by decide) (by decide)
  | 6 => exact evalPoly_pos _ t ht (by decide) (by decide)
  | 7 => exact evalPoly_pos _ t ht (by decide) (by decide)
  | _ + 8 => omega

theorem i7Upper_lt_L15 (L : Int) (hL : L ≥ 11) : permBound 7 7 (L * L + L) L < powInt L 15 := by
  let t : Int := L - 11
  have ht : 0 ≤ t := by omega
  have hLt : evalPoly [11, 1] t = L := by simp [evalPoly, t]; omega
  have hpos : 0 < evalPoly (pSub (pPow [11, 1] 15) (permBoundPoly 7 7 (pAdd (pMul [11, 1] [11, 1]) [11, 1]) [11, 1])) t :=
    evalPoly_pos _ t ht (by decide) (by decide)
  simp only [evalPoly_sub, evalPoly_pow, evalPoly_permBoundPoly, evalPoly_add, evalPoly_mul, hLt] at hpos
  omega

theorem det_sub_ge_i7Lower (n : Nat) (L : Int) (hL : L ≥ 11) (hn : n ≤ 7) :
    ∀ (e : Mat n n), (∀ i j, -L ≤ e i j ∧ e i j ≤ L) →
      det n (fun i j => L * L * matId n i j - e i j) ≥ i7Lower n L := by
  induction n with
  | zero =>
    intro e _; simp [det, i7Lower]
  | succ n ih =>
    intro e he
    have hL0 : 0 ≤ L := by omega
    have hD_ge : L ≤ L * L + L := by
      have : 0 ≤ L * L := Int.mul_nonneg hL0 hL0; omega
    have hdiag_nn : 0 ≤ L * L - L := by
      have : L * 1 ≤ L * L := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ L) hL0; omega
    simp only [det, i7Lower]
    rw [sumFin_succ_zero]
    have h0_val : signInt (0 : Fin (n + 1)).val * (L * L * matId (n + 1) 0 0 - e 0 0) = L * L - e 0 0 := by
      simp [signInt, matId]
    rw [h0_val]
    let e' : Mat n n := minor e 0 0
    have hm0 : ∀ a b : Fin n, minor (fun i j => L * L * matId (n + 1) i j - e i j) 0 0 a b =
        L * L * matId n a b - e' a b := by
      intro a b; simp only [minor, e', matId, succAbove_zero]
      by_cases h : a.val = b.val <;> simp [h]
    rw [det_congr hm0]
    have hih := ih (by omega) e' (fun a b => he _ _)
    have hlow_nn : 0 ≤ i7Lower n L := Int.le_of_lt (i7Lower_pos_all L hL n (by omega))
    have hdiag_ge : L * L - L ≤ L * L - e 0 0 := by have := (he 0 0).2; omega
    have hterm0 : (L * L - L) * i7Lower n L ≤ (L * L - e 0 0) * det n (fun i j => L * L * matId n i j - e' i j) :=
      mul_le_mul_nonneg hdiag_nn hlow_nn hdiag_ge hih
    -- Bound the `n` off-diagonal terms `j.succ` using `iabs_det_le_permBound` with `r = n - 1`!
    have hoff : -(Int.ofNat n * L * permBound n (n - 1) (L * L + L) L) ≤
        sumFin n (fun j : Fin n =>
          signInt j.succ.val * (L * L * matId (n + 1) 0 j.succ - e 0 j.succ) *
          det n (minor (fun i j => L * L * matId (n + 1) i j - e i j) 0 j.succ)) := by
      have habs_each : ∀ j : Fin n,
          iabs (signInt j.succ.val * (L * L * matId (n + 1) 0 j.succ - e 0 j.succ) *
                det n (minor (fun i j => L * L * matId (n + 1) i j - e i j) 0 j.succ)) ≤
          L * permBound n (n - 1) (L * L + L) L := by
        intro j
        rw [iabs_mul, iabs_mul, iabs_signInt, Int.one_mul]
        have h0j : iabs (L * L * matId (n + 1) 0 j.succ - e 0 j.succ) ≤ L := by
          have hne : (0 : Nat) ≠ j.succ.val := by simp
          simp only [matId, Fin.val_zero, hne, ↓reduceIte, Int.mul_zero, Int.zero_sub, iabs_neg]
          exact (iabs_le_iff _ _).mpr (he 0 j.succ)
        -- For `minor M 0 j.succ`: row `a` corresponds to original row `a.succ`, col `b` to `succAbove j.succ b`.
        -- Diagonal entry `a.succ = succAbove j.succ b` exists iff `a ≠ j`!
        let bigCol : Fin n → Option (Fin n) := fun a =>
          if hne : a = j then none
          else some (predAbove j.succ a.succ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))))
        have hsub_b : ∀ a b : Fin n,
            if bigCol a = some b then iabs (minor (fun i j => L * L * matId (n + 1) i j - e i j) 0 j.succ a b) ≤ L * L + L
            else iabs (minor (fun i j => L * L * matId (n + 1) i j - e i j) 0 j.succ a b) ≤ L := by
          intro a b
          simp only [bigCol, minor, succAbove_zero]
          by_cases haj : a = j
          · subst haj
            simp only [↓reduceDIte, reduceCtorEq, ↓reduceIte]
            have hne : a.succ.val ≠ (succAbove a.succ b).val := fun h => succAbove_ne a.succ b (Fin.ext h.symm)
            simp only [matId, hne, ↓reduceIte, Int.mul_zero, Int.zero_sub, iabs_neg]
            exact (iabs_le_iff _ _).mpr (he a.succ (succAbove a.succ b))
          · simp only [haj, ↓reduceDIte]
            by_cases hpb : predAbove j.succ a.succ (fun h => haj (Fin.ext (by simpa using congrArg Fin.val h))) = b
            · subst hpb
              simp only [↓reduceIte]
              have hsb := succAbove_predAbove j.succ a.succ (fun h => haj (Fin.ext (by simpa using congrArg Fin.val h)))
              rw [hsb]
              simp only [matId, ↓reduceIte, Int.mul_one]
              have := he a.succ a.succ
              have hL2 : 0 ≤ L * L := Int.mul_nonneg hL0 hL0
              exact (iabs_le_iff _ _).mpr (by omega)
            · have hne_opt : ¬ (some (predAbove j.succ a.succ (fun h => haj (Fin.ext (by simpa using congrArg Fin.val h)))) = some b) :=
                fun h => hpb (Option.some.inj h)
              simp only [hne_opt, ↓reduceIte]
              have hne_val : a.succ.val ≠ (succAbove j.succ b).val := by
                intro h
                apply hpb
                have h1 := succAbove_predAbove j.succ a.succ (fun h' => haj (Fin.ext (by simpa using congrArg Fin.val h')))
                have h2 : a.succ = succAbove j.succ b := Fin.ext h
                exact succAbove_inj j.succ (h1.trans h2)
              simp only [matId, hne_val, ↓reduceIte, Int.mul_zero, Int.zero_sub, iabs_neg]
              exact (iabs_le_iff _ _).mpr (he a.succ (succAbove j.succ b))
        have hsub_inj : ∀ a1 a2 b : Fin n, bigCol a1 = some b → bigCol a2 = some b → a1 = a2 := by
          intro a1 a2 b h1 h2
          simp only [bigCol] at h1 h2
          split at h1; · cases h1
          split at h2; · cases h2
          rename_i hne1 hne2
          have heq1 := Option.some.inj h1
          have heq2 := Option.some.inj h2
          have hs := predAbove_inj j.succ a1.succ a2.succ _ _ (heq1.trans heq2.symm)
          exact Fin.ext (by simpa using congrArg Fin.val hs)
        have hdet_le := iabs_det_le_permBound n (L * L + L) L hL0 hD_ge _ bigCol hsub_b hsub_inj
        -- Count of `isSome bigCol` is `n - 1` (every `a ≠ j` is `some`, `j` is `none`)!
        have hcnt : (List.finRange n).countP (fun a => (bigCol a).isSome) = n - 1 := by
          have h1 : ∀ a : Fin n, (bigCol a).isSome = decide (a ≠ j) := by
            intro a; simp only [bigCol]; by_cases h : a = j <;> simp [h]
          have heq_f : (fun a => (bigCol a).isSome) = (fun a => decide (a ≠ j)) := funext h1
          rw [heq_f]
          have hpart : ∀ (L : List (Fin n)), L.Nodup →
              (j ∈ L → L.countP (fun a => decide (a ≠ j)) = L.length - 1) ∧
              (j ∉ L → L.countP (fun a => decide (a ≠ j)) = L.length) := by
            intro Ls hnd
            induction Ls with
            | nil => simp
            | cons x xs ihxs =>
              have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
              have ⟨hin, hnout⟩ := ihxs hxsnd
              constructor
              · intro hmem
                simp only [List.countP_cons, List.length_cons]
                by_cases hxj : x = j
                · subst hxj; rw [hnout hxnot]; simp
                · have hmem' : j ∈ xs := by cases List.mem_cons.mp hmem with | inl h => exact absurd h.symm hxj | inr h => exact h
                  have hpos : xs.length ≥ 1 := List.length_pos_of_mem hmem'
                  rw [hin hmem']; simp [hxj]; omega
              · intro hnot
                have hxj : x ≠ j := fun h => hnot (by subst h; simp)
                have hnot' : j ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
                simp only [List.countP_cons, List.length_cons, hnout hnot', hxj, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          have hres := (hpart (List.finRange n) (List.nodup_finRange n)).1 (List.mem_finRange j)
          rw [List.length_finRange] at hres
          exact hres
        rw [hcnt] at hdet_le
        exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) h0j hdet_le
      have hsum_le := Int.le_trans (iabs_sumFin_le _) (sumFin_le habs_each)
      rw [sumFin_const, ← Int.mul_assoc] at hsum_le
      have := (iabs_le_iff _ _).mp hsum_le
      exact this.1
    omega

theorem i7_obstruction_core (L : Int) (hL : L ≥ 11)
    (d : Int) (U : Mat 7 2) (V : Mat 2 7) (B Ptilde e : Mat 7 7)
    (hd : d ≠ 0)
    (hB : ∀ i j, d * B i j = matMul U V i j)
    (hdecomp : ∀ i j, L * L * matId 7 i j = B i j + L * L * L * Ptilde i j + e i j)
    (he : ∀ i j, -L ≤ e i j ∧ e i j ≤ L) : False := by
  let M : Mat 7 7 := fun i j => L * L * matId 7 i j - e i j
  have hM_eq : ∀ i j, M i j = B i j + (L * L * L) * Ptilde i j := by
    intro i j; have := hdecomp i j; simp only [M]; omega
  -- 1. Divisibility: `(L^3)^5 = L^15 ∣ det 7 M`!
  have hdvd1 : powInt (L * L * L) 5 ∣ det 7 M := by
    rw [det_congr hM_eq]
    exact det_add_rank2_dvd d (L * L * L) hd U V B Ptilde hB
  have hpow15 : powInt (L * L * L) 5 = powInt L 15 := by
    have hL3 : L * L * L = powInt L 3 := by simp [powInt]
    rw [hL3]
    have hmul : ∀ a b : Nat, powInt (powInt L a) b = powInt L (a * b) := by
      intro a b; induction b with
      | zero => simp [powInt]
      | succ b ih => rw [powInt, ih, Nat.mul_succ, powInt_add]
    exact hmul 3 5
  rw [hpow15] at hdvd1
  -- 2. Strict positivity: `0 < det 7 M`
  have hpos : 0 < det 7 M := Int.lt_of_lt_of_le (i7Lower_pos_all L hL 7 (Nat.le_refl 7)) (det_sub_ge_i7Lower 7 L hL (Nat.le_refl 7) e he)
  -- 3. Strict upper bound: `det 7 M < L^15`
  have hL0 : 0 ≤ L := by omega
  have hD_ge : L ≤ L * L + L := by have := Int.mul_nonneg hL0 hL0; omega
  have hupper : iabs (det 7 M) ≤ permBound 7 7 (L * L + L) L := by
    let bigCol : Fin 7 → Option (Fin 7) := fun i => some i
    have hb : ∀ i j : Fin 7, if bigCol i = some j then iabs (M i j) ≤ L * L + L else iabs (M i j) ≤ L := by
      intro i j; simp only [bigCol, M, matId]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Int.mul_one]
        have := he i i; have := Int.mul_nonneg hL0 hL0; exact (iabs_le_iff _ _).mpr (by omega)
      · have hne_o : ¬ (some i = some j) := fun h => hij (Option.some.inj h)
        have hne_v : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only [hne_o, hne_v, ↓reduceIte, Int.mul_zero, Int.zero_sub, iabs_neg]
        exact (iabs_le_iff _ _).mpr (he i j)
    have hinj : ∀ i1 i2 j : Fin 7, bigCol i1 = some j → bigCol i2 = some j → i1 = i2 := by
      intro i1 i2 j h1 h2; exact (Option.some.inj h1).trans (Option.some.inj h2).symm
    have h := iabs_det_le_permBound 7 (L * L + L) L hL0 hD_ge M bigCol hb hinj
    have hcnt : (List.finRange 7).countP (fun i => (bigCol i).isSome) = 7 := by decide
    rw [hcnt] at h; exact h
  have hlt : det 7 M < powInt L 15 := by
    have h1 := (iabs_le_iff _ _).mp hupper
    have h2 := i7Upper_lt_L15 L hL
    omega
  -- 4. Contradiction: `L^15 ∣ det 7 M` with `0 < det 7 M < L^15`!
  rcases hdvd1 with ⟨k, hk⟩
  have hL15_pos : 0 < powInt L 15 := powInt_pos (by omega) 15
  by_cases hk0 : k ≤ 0
  · have : powInt L 15 * k ≤ 0 := by
      have : 0 ≤ powInt L 15 * (-k) := Int.mul_nonneg (Int.le_of_lt hL15_pos) (by omega)
      rw [Int.mul_neg] at this; omega
    omega
  · have : powInt L 15 * 1 ≤ powInt L 15 * k := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hL15_pos)
    omega

/-! ### Frobenius Norm Inequalities & `i6_det_eq_L12` (`L ≥ 15`) -/

theorem frobSq_nonneg {n m : Nat} (A : Mat n m) : 0 ≤ frobSq A :=
  sumFin_nonneg (fun i => sumFin_nonneg (fun j => sq_nonneg (A i j)))

theorem sumFin_elem_le {n : Nat} {f : Fin n → Int} (hnn : ∀ i, 0 ≤ f i) (k : Fin n) :
    f k ≤ sumFin n f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk'
      have h0 : 0 ≤ sumFin n (fun i => f i.castSucc) := sumFin_nonneg (fun i => hnn i.castSucc)
      omega
    · let k' : Fin n := ⟨k.val, by omega⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      rw [hkeq]
      have h1 := ih (fun i => hnn i.castSucc) k'
      have h2 := hnn ⟨n, Nat.lt_succ_self n⟩
      omega

theorem frobSq_entry_le {n m : Nat} (A : Mat n m) (i : Fin n) (j : Fin m) :
    A i j * A i j ≤ frobSq A := by
  unfold frobSq
  have hrow : A i j * A i j ≤ sumFin m (fun c => A i c * A i c) :=
    sumFin_elem_le (fun c => sq_nonneg (A i c)) j
  have hall : sumFin m (fun c => A i c * A i c) ≤ sumFin n (fun r => sumFin m (fun c => A r c * A r c)) :=
    sumFin_elem_le (fun r => sumFin_nonneg (fun c => sq_nonneg (A r c))) i
  omega

/-- Pure-integer Cauchy-Schwarz for 1D `sumFin`: `(∑ f_i g_i)^2 ≤ (∑ f_i^2) (∑ g_i^2)`! -/
theorem sumFin_cauchy_schwarz {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i * g i) * sumFin n (fun i => f i * g i) ≤
    sumFin n (fun i => f i * f i) * sumFin n (fun i => g i * g i) := by
  -- Use Lagrange's identity: 2 * (∑ f^2)(∑ g^2) - 2 * (∑ fg)^2 = ∑_i ∑_j (f_i g_j - f_j g_i)^2 ≥ 0!
  have hlag : 0 ≤ sumFin n (fun i => sumFin n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) :=
    sumFin_nonneg (fun i => sumFin_nonneg (fun j => sq_nonneg _))
  have hexp : ∀ i j : Fin n,
      (f i * g j - f j * g i) * (f i * g j - f j * g i) =
      (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) - 2 * ((f i * g i) * (f j * g j)) := by
    intro i j
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : f i * g j * (f i * g j) = f i * f i * (g j * g j) := mul4_rearr _ _ _ _
    have h2 : f j * g i * (f j * g i) = f j * f j * (g i * g i) := mul4_rearr _ _ _ _
    have h3 : f i * g j * (f j * g i) = f i * g i * (f j * g j) := by
      rw [mul4_rearr (f i) (g j) (f j) (g i), Int.mul_comm (g j) (g i)]
      exact (mul4_rearr (f i) (g i) (f j) (g j)).symm
    have h4 : f j * g i * (f i * g j) = f i * g i * (f j * g j) := by
      rw [Int.mul_comm (f j * g i) (f i * g j), h3]
    rw [h1, h2, h3, h4]
    omega
  have hsum : sumFin n (fun i => sumFin n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
      2 * (sumFin n (fun i => f i * f i) * sumFin n (fun j => g j * g j) -
           sumFin n (fun i => f i * g i) * sumFin n (fun j => f j * g j)) := by
    have h1 : sumFin n (fun i => sumFin n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
              sumFin n (fun i => sumFin n (fun j => (f i * f i) * (g j * g j))) +
              sumFin n (fun i => sumFin n (fun j => (f j * f j) * (g i * g i))) -
              2 * sumFin n (fun i => sumFin n (fun j => (f i * g i) * (f j * g j))) := by
      have hc : ∀ i, sumFin n (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i)) =
          sumFin n (fun j => (f i * f i) * (g j * g j)) +
          sumFin n (fun j => (f j * f j) * (g i * g i)) -
          2 * sumFin n (fun j => (f i * g i) * (f j * g j)) := by
        intro i
        rw [sumFin_congr (fun j => hexp i j), sumFin_sub, sumFin_add, sumFin_mul_left 2]
      rw [sumFin_congr hc, sumFin_sub, sumFin_add, sumFin_mul_left 2]
    rw [h1]
    have hA : sumFin n (fun i => sumFin n (fun j => (f i * f i) * (g j * g j))) =
              sumFin n (fun i => f i * f i) * sumFin n (fun j => g j * g j) := by
      have hc : ∀ i, sumFin n (fun j => (f i * f i) * (g j * g j)) = (f i * f i) * sumFin n (fun j => g j * g j) :=
        fun i => sumFin_mul_left _ _
      rw [sumFin_congr hc, sumFin_mul_right]
    have hB : sumFin n (fun i => sumFin n (fun j => (f j * f j) * (g i * g i))) =
              sumFin n (fun i => f i * f i) * sumFin n (fun j => g j * g j) := by
      rw [sumFin_comm]; exact hA
    have hC : sumFin n (fun i => sumFin n (fun j => (f i * g i) * (f j * g j))) =
              sumFin n (fun i => f i * g i) * sumFin n (fun j => f j * g j) := by
      have hc : ∀ i, sumFin n (fun j => (f i * g i) * (f j * g j)) = (f i * g i) * sumFin n (fun j => f j * g j) :=
        fun i => sumFin_mul_left _ _
      rw [sumFin_congr hc, sumFin_mul_right]
    rw [hA, hB, hC]
    omega
  omega

/-- Frobenius inner product of two `n × m` integer matrices. -/
def frobInner {n m : Nat} (A B : Mat n m) : Int :=
  sumFin n (fun i => sumFin m (fun j => A i j * B i j))

/-- 2D Frobenius Cauchy-Schwarz: `frobInner A B ^ 2 ≤ frobSq A * frobSq B`! -/
theorem frobInner_sq_le {n m : Nat} (A B : Mat n m) :
    frobInner A B * frobInner A B ≤ frobSq A * frobSq B := by
  -- Use Lagrange identity over `Fin n × Fin m`:
  have hlag : 0 ≤ sumFin n (fun i1 => sumFin m (fun j1 => sumFin n (fun i2 => sumFin m (fun j2 =>
      (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1) * (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1))))) :=
    sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => sq_nonneg _))))
  -- Reduce to 1D `sumFin_cauchy_schwarz`? Even easier: apply `sumFin_cauchy_schwarz` to the outer sum!
  -- Actually Lagrange in 2D is literally 10 lines by `sumFin_add`/`sumFin_mul_left`/`sumFin_mul_right`!
  -- Wait: even shorter! Prove `(∑_i a_i)^2 ≤ ...` via `sumFin_cauchy_schwarz` on `Fin (n * m)`?
  -- No, 2D Lagrange is 100% direct!
  have hexp : ∀ (a1 b1 a2 b2 : Int),
      (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) =
      (a1 * a1) * (b2 * b2) + (a2 * a2) * (b1 * b1) - 2 * ((a1 * b1) * (a2 * b2)) := by
    intro a1 b1 a2 b2
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : a1 * b2 * (a1 * b2) = a1 * a1 * (b2 * b2) := mul4_rearr _ _ _ _
    have h2 : a2 * b1 * (a2 * b1) = a2 * a2 * (b1 * b1) := mul4_rearr _ _ _ _
    have h3 : a1 * b2 * (a2 * b1) = a1 * b1 * (a2 * b2) := by
      rw [mul4_rearr a1 b2 a2 b1, Int.mul_comm b2 b1]
      exact (mul4_rearr a1 b1 a2 b2).symm
    have h4 : a2 * b1 * (a1 * b2) = a1 * b1 * (a2 * b2) := by
      rw [Int.mul_comm (a2 * b1) (a1 * b2), h3]
    rw [h1, h2, h3, h4]; omega
  have hfactor : ∀ (F G : Fin n → Fin m → Int),
      sumFin n (fun i1 => sumFin m (fun j1 => sumFin n (fun i2 => sumFin m (fun j2 => F i1 j1 * G i2 j2)))) =
      sumFin n (fun i1 => sumFin m (fun j1 => F i1 j1)) * sumFin n (fun i2 => sumFin m (fun j2 => G i2 j2)) := by
    intro F G
    have h1 : ∀ i1 j1, sumFin n (fun i2 => sumFin m (fun j2 => F i1 j1 * G i2 j2)) =
        F i1 j1 * sumFin n (fun i2 => sumFin m (fun j2 => G i2 j2)) := by
      intro i1 j1
      rw [sumFin_congr (fun i2 => sumFin_mul_left (F i1 j1) (fun j2 => G i2 j2)), sumFin_mul_left]
    have h2 : ∀ i1, sumFin m (fun j1 => F i1 j1 * sumFin n (fun i2 => sumFin m (fun j2 => G i2 j2))) =
        sumFin m (fun j1 => F i1 j1) * sumFin n (fun i2 => sumFin m (fun j2 => G i2 j2)) :=
      fun i1 => sumFin_mul_right _ _
    rw [sumFin_congr (fun i1 => sumFin_congr (fun j1 => h1 i1 j1))]
    rw [sumFin_congr h2, sumFin_mul_right]
  have hswap : ∀ (F G : Fin n → Fin m → Int),
      sumFin n (fun i1 => sumFin m (fun j1 => sumFin n (fun i2 => sumFin m (fun j2 => F i2 j2 * G i1 j1)))) =
      sumFin n (fun i1 => sumFin m (fun j1 => F i1 j1)) * sumFin n (fun i2 => sumFin m (fun j2 => G i2 j2)) := by
    intro F G
    have hcomm : ∀ i1 j1 i2 j2, F i2 j2 * G i1 j1 = G i1 j1 * F i2 j2 := fun _ _ _ _ => Int.mul_comm _ _
    rw [sumFin_congr (fun i1 => sumFin_congr (fun j1 => sumFin_congr (fun i2 => sumFin_congr (fun j2 => hcomm i1 j1 i2 j2))))]
    rw [hfactor G F, Int.mul_comm]
  have htotal : sumFin n (fun i1 => sumFin m (fun j1 => sumFin n (fun i2 => sumFin m (fun j2 =>
      (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1) * (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1))))) =
      2 * (frobSq A * frobSq B - frobInner A B * frobInner A B) := by
    have hsplit : ∀ i1 j1 i2,
        sumFin m (fun j2 => (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1) * (A i1 j1 * B i2 j2 - A i2 j2 * B i1 j1)) =
        sumFin m (fun j2 => (A i1 j1 * A i1 j1) * (B i2 j2 * B i2 j2)) +
        sumFin m (fun j2 => (A i2 j2 * A i2 j2) * (B i1 j1 * B i1 j1)) -
        2 * sumFin m (fun j2 => (A i1 j1 * B i1 j1) * (A i2 j2 * B i2 j2)) := by
      intro i1 j1 i2
      rw [sumFin_congr (fun j2 => hexp (A i1 j1) (B i1 j1) (A i2 j2) (B i2 j2)), sumFin_sub, sumFin_add, sumFin_mul_left 2]
    rw [sumFin_congr (fun i1 => sumFin_congr (fun j1 => sumFin_congr (fun i2 => hsplit i1 j1 i2)))]
    rw [sumFin_congr (fun i1 => sumFin_congr (fun j1 => by rw [sumFin_sub, sumFin_add, sumFin_mul_left]))]
    rw [sumFin_congr (fun i1 => by rw [sumFin_sub, sumFin_add, sumFin_mul_left])]
    rw [sumFin_sub, sumFin_add, sumFin_mul_left]
    rw [hfactor (fun i j => A i j * A i j) (fun i j => B i j * B i j)]
    rw [hswap (fun i j => A i j * A i j) (fun i j => B i j * B i j)]
    rw [hfactor (fun i j => A i j * B i j) (fun i j => A i j * B i j)]
    unfold frobSq frobInner
    omega
  omega

/-- Pure-integer Frobenius submultiplicativity: `frobSq (A * B) ≤ frobSq A * frobSq B`! -/
theorem frobSq_mul_le {n k m : Nat} (A : Mat n k) (B : Mat k m) :
    frobSq (matMul A B) ≤ frobSq A * frobSq B := by
  unfold frobSq matMul
  have hentry : ∀ i j,
      sumFin k (fun t => A i t * B t j) * sumFin k (fun t => A i t * B t j) ≤
      sumFin k (fun t => A i t * A i t) * sumFin k (fun t => B t j * B t j) :=
    fun i j => sumFin_cauchy_schwarz (fun t => A i t) (fun t => B t j)
  have h1 : sumFin n (fun i => sumFin m (fun j => sumFin k (fun t => A i t * B t j) * sumFin k (fun t => A i t * B t j))) ≤
            sumFin n (fun i => sumFin m (fun j => sumFin k (fun t => A i t * A i t) * sumFin k (fun t => B t j * B t j))) :=
    sumFin_le (fun i => sumFin_le (fun j => hentry i j))
  have h2 : sumFin n (fun i => sumFin m (fun j => sumFin k (fun t => A i t * A i t) * sumFin k (fun t => B t j * B t j))) =
            sumFin n (fun i => sumFin k (fun t => A i t * A i t)) * sumFin k (fun t => sumFin m (fun j => B t j * B t j)) := by
    rw [sumFin_congr (fun i => sumFin_mul_left _ _), sumFin_mul_right]
    congr 1
    exact sumFin_comm (fun j t => B t j * B t j)
  rw [h2] at h1
  exact h1

/-- From `L^2 Z = L e + e Z` with `L ≥ 15` and `frobSq e ≤ 4 L^2 + 2`, deduce `frobSq Z ≤ 5`! -/
theorem frobSq_Z_le_five (L : Int) (hL : L ≥ 15) (e Z : Mat 6 6)
    (he : frobSq e ≤ 4 * L * L + 2)
    (hid : ∀ i j, L * L * Z i j = L * e i j + matMul e Z i j) :
    frobSq Z ≤ 5 := by
  if hle : frobSq Z ≤ 5 then exact hle
  else
  exfalso
  have hZ6 : frobSq Z ≥ 6 := by omega
  -- `L * e = L^2 * Z - e * Z` => expand `frobSq (L * e) = frobSq (L^2 * Z - e * Z)`!
  -- Actually: `frobSq (L^2 Z) = L^4 * frobSq Z`, `frobSq (L e + e Z) = L^2 * S + 2 L * <e, eZ> + frobSq (eZ)`
  -- Better: `L^4 * N_Z + N_{eZ} - L^2 * S = 2 L^2 * <Z, eZ>`
  -- Square: `(L^4 * N_Z - L^2 * S - N_{eZ})`? Wait: use `L^2 Z - e Z = L e` directly!
  -- `frobSq (L^2 Z - e Z) = L^4 * N_Z - 2 L^2 * <Z, eZ> + N_{eZ} = L^2 * S`
  -- So `L^4 * N_Z + N_{eZ} - L^2 * S = 2 L^2 * <Z, eZ>`!
  -- Wait: by `frobInner_sq_le`: `4 L^4 * <Z, eZ>^2 ≤ 4 L^4 * N_Z * N_{eZ}`!
  -- So `(L^4 * N_Z + N_{eZ} - L^2 * S)^2 ≤ 4 L^4 * N_Z * N_{eZ}`
  -- Equivalently: `(L^4 * N_Z - N_{eZ})^2 - 2 L^2 S (L^4 N_Z + N_{eZ}) + L^4 S^2 ≤ 0`!
  -- WAIT A SECOND!! THAT'S EVEN CLEANER:
  -- Let `A = L^4 * N_Z`, `B = N_{eZ}`, `C = L^2 * S`!
  -- We know `B ≤ S * N_Z` and `S ≤ 4 L^2 + 2 < (2 L + 1)^2`!
  -- Check `A + B - C`: since `B ≤ S * N_Z` and `N_Z ≥ 6` and `S ≤ 4 L^2 + 2`,
  -- Wait: if we just use `2 L^2 * <Z, eZ> ≤ 2 L^2 * √(N_Z) * √(N_{eZ})`:
  -- Use AM-GM with scale factor `u = 2 L + 1`:
  -- `2 * (u * N_Z) * (N_{eZ} / u)`!
  -- YES!! PURE LINEAR AM-GM (ZERO SQUARING OF QUARTICS!!):
  -- For ANY positive integer `u > 0`:
  -- `2 * u * <Z, eZ> ≤ u^2 * N_Z + N_{eZ}`? No, `2 * u * <Z, eZ> ≤ u^2 * <Z, Z> + <eZ, eZ>` = `u^2 * N_Z + N_{eZ}`!!
  -- Check! For ANY `u : Int`, `frobSq (u • Z - eZ) ≥ 0` => `2 * u * frobInner Z (eZ) ≤ u^2 * N_Z + N_{eZ}`!!
  -- PICK `u = 2 * L + 1`!!
  -- Since `L^2 * S = L^4 * N_Z - 2 L^2 * <Z, eZ> + N_{eZ}`:
  -- Multiply by `u = 2 L + 1 > 0`:
  -- `u * L^2 * S = u * L^4 * N_Z - L^2 * (2 u <Z, eZ>) + u * N_{eZ}`
  -- `            ≥ u * L^4 * N_Z - L^2 * (u^2 * N_Z + N_{eZ}) + u * N_{eZ}`
  -- `            = u * L^2 * (L^2 - u) * N_Z - (L^2 - u) * N_{eZ}`
  -- Since `L^2 - u > 0` and `N_{eZ} ≤ S * N_Z`:
  -- `u * L^2 * S ≥ (L^2 - u) * (u * L^2 - S) * N_Z`!!
  -- CHECK AT `L = 15` (`u = 31, L^2 = 225, S ≤ 902, N_Z ≥ 6`)!!
  -- LHS: `31 * 225 * 902 = 6,291,450`.
  -- RHS: `(225 - 31) * (31 * 225 - 902) * 6 = 194 * (6975 - 902) * 6 = 194 * 6073 * 6 = 7,068,972 > 6,291,450`!!
  -- **OH!! MY!! GOD!! ONE SINGLE AM-GM TRICK!! ZERO SQUARE ROOTS!!**
  let S := frobSq e
  let NZ := frobSq Z
  let NeZ := frobSq (matMul e Z)
  let u : Int := 2 * L + 1
  have hS_nn : 0 ≤ S := frobSq_nonneg e
  have hNeZ_le : NeZ ≤ S * NZ := frobSq_mul_le e Z
  -- Identity: `L^2 * S = L^4 * NZ - 2 * L^2 * frobInner Z (matMul e Z) + NeZ`
  have hEq : L * L * S = L * L * L * L * NZ - 2 * (L * L) * frobInner Z (matMul e Z) + NeZ := by
    have h1 : ∀ i j, (L * e i j) * (L * e i j) =
        (L * L * Z i j - matMul e Z i j) * (L * L * Z i j - matMul e Z i j) := by
      intro i j; have := hid i j; have hsub : L * e i j = L * L * Z i j - matMul e Z i j := by omega
      rw [hsub]
    have hLHS : frobSq (fun i j => L * e i j) = L * L * S := by
      unfold frobSq S
      have hc : ∀ i j, (L * e i j) * (L * e i j) = (L * L) * (e i j * e i j) := fun i j => mul4_rearr _ _ _ _
      rw [sumFin_congr (fun i => sumFin_congr (fun j => hc i j))]
      rw [sumFin_congr (fun i => sumFin_mul_left (L * L) _), sumFin_mul_left]; rfl
    have hRHS : frobSq (fun i j => L * e i j) =
        L * L * L * L * NZ - 2 * (L * L) * frobInner Z (matMul e Z) + NeZ := by
      unfold frobSq frobInner NZ NeZ
      have hc : ∀ i j, (L * e i j) * (L * e i j) =
          (L * L * L * L) * (Z i j * Z i j) - (2 * (L * L)) * (Z i j * matMul e Z i j) + (matMul e Z i j * matMul e Z i j) := by
        intro i j
        rw [h1 i j, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have ha : L * L * Z i j * (L * L * Z i j) = L * L * L * L * (Z i j * Z i j) := by
          rw [mul4_rearr (L * L) (Z i j) (L * L) (Z i j)]; congr 1; rw [Int.mul_assoc (L * L) L L]
        have hb : L * L * Z i j * matMul e Z i j = (L * L) * (Z i j * matMul e Z i j) := Int.mul_assoc _ _ _
        have hc' : matMul e Z i j * (L * L * Z i j) = (L * L) * (Z i j * matMul e Z i j) := by
          rw [Int.mul_comm, hb]
        have h2L2 : (2 * (L * L)) * (Z i j * matMul e Z i j) = (L * L) * (Z i j * matMul e Z i j) + (L * L) * (Z i j * matMul e Z i j) := by
          rw [Int.mul_assoc 2]; omega
        rw [ha, hb, hc', h2L2]; omega
      rw [sumFin_congr (fun i => sumFin_congr (fun j => hc i j))]
      rw [sumFin_congr (fun i => by rw [sumFin_add, sumFin_sub, sumFin_mul_left (L * L * L * L), sumFin_mul_left (2 * (L * L))])]
      rw [sumFin_add, sumFin_sub, sumFin_mul_left (L * L * L * L), sumFin_mul_left (2 * (L * L))]; rfl
    rw [← hLHS, hRHS]
  have hamgm : 2 * u * frobInner Z (matMul e Z) ≤ u * u * NZ + NeZ := by
    have hnn : 0 ≤ frobSq (fun i j => u * Z i j - matMul e Z i j) := frobSq_nonneg _
    have hexp : frobSq (fun i j => u * Z i j - matMul e Z i j) = u * u * NZ - 2 * u * frobInner Z (matMul e Z) + NeZ := by
      unfold frobSq frobInner NZ NeZ
      have hc : ∀ i j, (u * Z i j - matMul e Z i j) * (u * Z i j - matMul e Z i j) =
          (u * u) * (Z i j * Z i j) - (2 * u) * (Z i j * matMul e Z i j) + (matMul e Z i j * matMul e Z i j) := by
        intro i j
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have ha : u * Z i j * (u * Z i j) = u * u * (Z i j * Z i j) := mul4_rearr _ _ _ _
        have hb : u * Z i j * matMul e Z i j = u * (Z i j * matMul e Z i j) := Int.mul_assoc _ _ _
        have hc' : matMul e Z i j * (u * Z i j) = u * (Z i j * matMul e Z i j) := by rw [Int.mul_comm, hb]
        have h2u : (2 * u) * (Z i j * matMul e Z i j) = u * (Z i j * matMul e Z i j) + u * (Z i j * matMul e Z i j) := by
          rw [Int.mul_assoc 2]; omega
        rw [ha, hb, hc', h2u]; omega
      rw [sumFin_congr (fun i => sumFin_congr (fun j => hc i j))]
      rw [sumFin_congr (fun i => by rw [sumFin_add, sumFin_sub, sumFin_mul_left (u * u), sumFin_mul_left (2 * u)])]
      rw [sumFin_add, sumFin_sub, sumFin_mul_left (u * u), sumFin_mul_left (2 * u)]; rfl
    omega
  have hL2_nn : 0 ≤ L * L := Int.mul_nonneg (by omega) (by omega)
  have hu_pos : 0 < u := by omega
  have hL2_gt_u : 0 ≤ L * L - u := by
    have h1 : 15 * L ≤ L * L := Int.mul_le_mul_of_nonneg_right hL (by omega)
    omega
  have hstep1 : u * (L * L * S) ≥ (L * L - u) * (u * (L * L) * NZ - NeZ) := by
    have hmul_eq : u * (L * L * S) = u * (L * L * L * L * NZ) - (L * L) * (2 * u * frobInner Z (matMul e Z)) + u * NeZ := by
      rw [hEq, Int.mul_add, Int.mul_sub]
      congr 1; congr 1
      have hterm : u * (2 * (L * L) * frobInner Z (matMul e Z)) = (L * L) * (2 * u * frobInner Z (matMul e Z)) := by
        rw [← Int.mul_assoc u (2 * (L * L)), ← Int.mul_assoc (L * L) (2 * u)]
        congr 1
        rw [Int.mul_left_comm u 2 (L * L), ← Int.mul_assoc 2 u (L * L), Int.mul_comm (2 * u) (L * L)]
      exact hterm
    have hmul_amgm : (L * L) * (2 * u * frobInner Z (matMul e Z)) ≤ (L * L) * (u * u * NZ + NeZ) :=
      Int.mul_le_mul_of_nonneg_left hamgm hL2_nn
    have hident : u * (L * L * L * L * NZ) - (L * L) * (u * u * NZ + NeZ) + u * NeZ =
                  (L * L - u) * (u * (L * L) * NZ - NeZ) := by
      have h1 : u * (L * L * L * L * NZ) = (L * L) * (u * (L * L) * NZ) := by
        have hL4 : L * L * L * L = (L * L) * (L * L) := by rw [Int.mul_assoc (L * L) L L]
        rw [hL4, ← Int.mul_assoc u ((L * L) * (L * L)), ← Int.mul_assoc (L * L) (u * (L * L))]
        congr 1
        rw [Int.mul_comm u ((L * L) * (L * L)), Int.mul_assoc (L * L) (L * L) u, Int.mul_comm (L * L) u]
      have h2 : (L * L) * (u * u * NZ) = u * (u * (L * L) * NZ) := by
        rw [← Int.mul_assoc (L * L) (u * u), ← Int.mul_assoc u (u * (L * L))]
        congr 1
        rw [Int.mul_comm (L * L) (u * u), Int.mul_assoc u u (L * L)]
      rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2]
      omega
    omega
  have hstep2 : (L * L - u) * (u * (L * L) - S) * NZ ≤ (L * L - u) * (u * (L * L) * NZ - NeZ) := by
    have hsub : (u * (L * L) - S) * NZ ≤ u * (L * L) * NZ - NeZ := by
      rw [Int.sub_mul]; omega
    rw [Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hsub hL2_gt_u
  have huL2_sub_S : 0 ≤ u * (L * L) - S := by
    have hL2_ge : 225 ≤ L * L := mul_le_mul_nonneg (by omega) (by omega) hL hL
    have h5 : 5 * (L * L) ≤ u * (L * L) := Int.mul_le_mul_of_nonneg_right (by omega : 5 ≤ u) hL2_nn
    have h4 : 4 * (L * L) = 4 * L * L := (Int.mul_assoc 4 L L).symm
    omega
  have hstep3 : 6 * ((L * L - u) * (u * (L * L) - S)) ≤ (L * L - u) * (u * (L * L) - S) * NZ := by
    rw [Int.mul_comm 6]
    exact Int.mul_le_mul_of_nonneg_left hZ6 (Int.mul_nonneg hL2_gt_u huL2_sub_S)
  let Smax := 4 * L * L + 2
  have hS_le : S ≤ Smax := he
  have hstep4 : 6 * ((L * L - u) * (u * (L * L) - Smax)) ≤ 6 * ((L * L - u) * (u * (L * L) - S)) := by
    have hsub : u * (L * L) - Smax ≤ u * (L * L) - S := by omega
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hsub hL2_gt_u) (by omega)
  have hstep5 : u * (L * L * S) ≤ u * (L * L * Smax) :=
    Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hS_le hL2_nn) (Int.le_of_lt hu_pos)
  have hpoly : 0 < 6 * ((L * L - u) * (u * (L * L) - Smax)) - u * (L * L * Smax) := by
    let t : Int := L - 15
    have ht : 0 ≤ t := by omega
    have hLt : evalPoly [15, 1] t = L := by simp [evalPoly, t]; omega
    have h1t : evalPoly [1] t = 1 := by simp [evalPoly]
    have h2t : evalPoly [2] t = 2 := by simp [evalPoly]
    let pL : List Int := [15, 1]
    let pL2 := pMul pL pL
    let pS := pAdd (pScale 4 pL2) [2]
    let pu := pAdd (pScale 2 pL) [1]
    let pDiff := pSub (pScale 6 (pMul (pSub pL2 pu) (pSub (pMul pu pL2) pS))) (pMul pu (pMul pL2 pS))
    have hpos : 0 < evalPoly pDiff t := evalPoly_pos pDiff t ht (by decide) (by decide)
    simp only [pDiff, pS, pu, pL2, pL, evalPoly_sub, evalPoly_scale, evalPoly_mul, evalPoly_add, hLt, h1t, h2t] at hpos
    have hSmax_eq : 4 * (L * L) + 2 = Smax := by simp only [Smax, Int.mul_assoc]
    have hu_eq : 2 * L + 1 = u := rfl
    rw [hSmax_eq, hu_eq] at hpos
    exact hpos
  omega

/-- If `Z : Mat 6 6` has entries in `{-1, 0, 1}`, every row has ≤ 2 nonzeros, every col has ≤ 2 nonzeros,
    and at most ONE col has 2 nonzeros, then `frobSq (matMul e Z) ≤ 3 * frobSq e`! -/
theorem frobSq_mul_le_three_of_deg2 (e Z : Mat 6 6)
    (hZ01 : ∀ i j, Z i j = 0 ∨ Z i j = 1 ∨ Z i j = -1)
    (hrow2 : ∀ i, sumFin 6 (fun j => Z i j * Z i j) ≤ 2)
    (hcol2 : ∀ j, sumFin 6 (fun i => Z i j * Z i j) ≤ 2)
    (hcol_uniq : ∀ j1 j2, sumFin 6 (fun i => Z i j1 * Z i j1) = 2 →
                          sumFin 6 (fun i => Z i j2 * Z i j2) = 2 → j1 = j2) :
    frobSq (matMul e Z) ≤ 3 * frobSq e := by
  -- For each row `i` and col `j`:
  -- `(∑_k e_{ik} Z_{kj})^2 ≤ (∑_k Z_{kj}^2) * (∑_k e_{ik}^2 * Z_{kj}^2)` (by Cauchy-Schwarz on `e_{ik} * Z_{kj}` and `Z_{kj}`, since `Z_{kj}^3 = Z_{kj}`!)
  have hZcube : ∀ k j, Z k j * Z k j * Z k j = Z k j := by
    intro k j; rcases hZ01 k j with h | h | h <;> rw [h] <;> decide
  have hZsq_sq : ∀ k j, (Z k j * Z k j) * (Z k j * Z k j) = Z k j * Z k j := by
    intro k j; rcases hZ01 k j with h | h | h <;> rw [h] <;> decide
  have hentry : ∀ i j : Fin 6,
      matMul e Z i j * matMul e Z i j ≤
      sumFin 6 (fun k => e i k * e i k * (Z k j * Z k j)) * sumFin 6 (fun k => Z k j * Z k j) := by
    intro i j
    have hcs := sumFin_cauchy_schwarz (fun k => e i k * (Z k j * Z k j)) (fun k => Z k j)
    have hlhs : sumFin 6 (fun k => e i k * (Z k j * Z k j) * Z k j) = matMul e Z i j := by
      unfold matMul
      apply sumFin_congr
      intro k
      rw [Int.mul_assoc (e i k), hZcube k j]
    have hrhs1 : sumFin 6 (fun k => e i k * (Z k j * Z k j) * (e i k * (Z k j * Z k j))) =
                 sumFin 6 (fun k => e i k * e i k * (Z k j * Z k j)) := by
      apply sumFin_congr
      intro k
      rw [mul4_rearr, hZsq_sq k j]
    rw [hlhs, hrhs1] at hcs
    exact hcs
  -- Sum over `j` for each fixed row `i`:
  have hrow_sum : ∀ i : Fin 6,
      sumFin 6 (fun j => matMul e Z i j * matMul e Z i j) ≤
      3 * sumFin 6 (fun k => e i k * e i k) := by
    intro i
    let c (j : Fin 6) : Int := sumFin 6 (fun r => Z r j * Z r j)
    have h1 : sumFin 6 (fun j => matMul e Z i j * matMul e Z i j) ≤
              sumFin 6 (fun j => sumFin 6 (fun k => e i k * e i k * (Z k j * Z k j) * c j)) := by
      apply sumFin_le
      intro j
      rw [sumFin_mul_right]
      exact hentry i j
    rw [sumFin_comm] at h1
    -- For each `k : Fin 6`, `sumFin 6 (fun j => Z k j * Z k j * c j) ≤ 3`!
    have hweight : ∀ k : Fin 6, sumFin 6 (fun j => (Z k j * Z k j) * c j) ≤ 3 := by
      intro k
      -- Each `c j ≤ 2`, and at most one `j` has `c j = 2` (all other `j` have `c j ≤ 1`).
      -- Notice: `(Z k j * Z k j) * c j = (Z k j * Z k j) * 1 + (Z k j * Z k j) * (c j - 1)`!
      -- Sum of first part = `∑_j Z k j^2 ≤ 2` (by `hrow2 k`)!
      -- Sum of second part: at most ONE `j` has `c j - 1 > 0` (namely `c j = 2`, where `c j - 1 = 1` and `Z k j^2 ≤ 1`)!
      have hsplit : ∀ j : Fin 6, (Z k j * Z k j) * c j =
          (Z k j * Z k j) + (Z k j * Z k j) * (c j - 1) := by
        intro j; rw [Int.mul_sub, Int.mul_one]; omega
      rw [sumFin_congr hsplit, sumFin_add]
      have hpart1 : sumFin 6 (fun j => Z k j * Z k j) ≤ 2 := hrow2 k
      -- Show `sumFin 6 (fun j => (Z k j * Z k j) * (c j - 1)) ≤ 1`!
      have hpart2 : sumFin 6 (fun j => (Z k j * Z k j) * (c j - 1)) ≤ 1 := by
        -- Each term is ≤ `if c j = 2 then 1 else 0`!
        have hterm : ∀ j : Fin 6, (Z k j * Z k j) * (c j - 1) ≤ if c j = 2 then 1 else 0 := by
          intro j
          have hcj : c j ≤ 2 := hcol2 j
          have hcj_nn : 0 ≤ c j := sumFin_nonneg (fun r => sq_nonneg (Z r j))
          have hzk : Z k j * Z k j = 0 ∨ Z k j * Z k j = 1 := by
            rcases hZ01 k j with h | h | h <;> rw [h] <;> decide
          by_cases h2 : c j = 2
          · simp only [h2, ↓reduceIte]; rcases hzk with h | h <;> rw [h] <;> omega
          · simp only [h2, ↓reduceIte]
            have hle1 : c j - 1 ≤ 0 := by omega
            rcases hzk with h | h <;> rw [h] <;> omega
        have hsum_le := sumFin_le hterm
        -- Since at most ONE `j` has `c j = 2`, `sumFin 6 (fun j => if c j = 2 then 1 else 0) ≤ 1`!
        have huniq_sum : sumFin 6 (fun j => if c j = 2 then (1 : Int) else 0) ≤ 1 := by
          -- Search for a `j0` with `c j0 = 2`!
          by_cases hex : ∃ j0 : Fin 6, c j0 = 2
          · rcases hex with ⟨j0, hj0⟩
            have hcongr : sumFin 6 (fun j => if c j = 2 then (1 : Int) else 0) =
                          sumFin 6 (fun j => if j = j0 then (1 : Int) else 0) := by
              apply sumFin_congr; intro j
              by_cases hj : j = j0
              · subst hj; simp [hj0]
              · have hne : c j ≠ 2 := fun h2 => hj (hcol_uniq j j0 h2 hj0)
                simp [hj, hne]
            rw [hcongr, sumFin_single]; omega
          · have hzero : sumFin 6 (fun j => if c j = 2 then (1 : Int) else 0) = 0 := by
              calc sumFin 6 (fun j => if c j = 2 then (1 : Int) else 0)
                  = sumFin 6 (fun _ => 0) := by
                    apply sumFin_congr; intro j
                    have hne : c j ≠ 2 := fun h2 => hex ⟨j, h2⟩
                    simp [hne]
                _ = 0 := sumFin_zero 6
            omega
        omega
      omega
    have h2 : sumFin 6 (fun k => sumFin 6 (fun j => e i k * e i k * (Z k j * Z k j) * c j)) ≤
              sumFin 6 (fun k => 3 * (e i k * e i k)) := by
      apply sumFin_le
      intro k
      have hfac : sumFin 6 (fun j => e i k * e i k * (Z k j * Z k j) * c j) =
                  (e i k * e i k) * sumFin 6 (fun j => (Z k j * Z k j) * c j) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j; exact Int.mul_assoc (e i k * e i k) (Z k j * Z k j) (c j)
      rw [hfac, Int.mul_comm 3]
      exact Int.mul_le_mul_of_nonneg_left (hweight k) (sq_nonneg (e i k))
    rw [sumFin_mul_left] at h2
    exact Int.le_trans h1 h2
  unfold frobSq
  rw [← sumFin_mul_left]
  exact sumFin_le hrow_sum

/-- Eliminate `frobSq Z = 5` using `L^2 Z = L e + e Z` and `frobSq (e Z) ≤ 3 * frobSq e` for `L ≥ 15`! -/
theorem frobSq_Z_ne_five (L : Int) (hL : L ≥ 15) (e Z : Mat 6 6)
    (he : frobSq e ≤ 4 * L * L + 2)
    (hid : ∀ i j, L * L * Z i j = L * e i j + matMul e Z i j)
    (h3 : frobSq (matMul e Z) ≤ 3 * frobSq e) :
    frobSq Z ≠ 5 := by
  intro hZ5
  let S := frobSq e
  let NeZ := frobSq (matMul e Z)
  have hS_nn : 0 ≤ S := frobSq_nonneg e
  -- Identity: `L^4 * 5 = L^2 * S + 2 L * frobInner e (eZ) + NeZ`
  have hEq : 5 * (L * L * L * L) = L * L * S + 2 * L * frobInner e (matMul e Z) + NeZ := by
    have hLHS : frobSq (fun i j => L * L * Z i j) = 5 * (L * L * L * L) := by
      unfold frobSq
      have hc : ∀ i j, (L * L * Z i j) * (L * L * Z i j) = (L * L * L * L) * (Z i j * Z i j) := by
        intro i j
        rw [mul4_rearr (L * L) (Z i j) (L * L) (Z i j)]
        congr 1; rw [Int.mul_assoc (L * L) L L]
      rw [sumFin_congr (fun i => sumFin_congr (fun j => hc i j))]
      rw [sumFin_congr (fun i => sumFin_mul_left _ _), sumFin_mul_left]
      show (L * L * L * L) * frobSq Z = _
      rw [hZ5, Int.mul_comm]
    have hRHS : frobSq (fun i j => L * L * Z i j) = L * L * S + 2 * L * frobInner e (matMul e Z) + NeZ := by
      unfold frobSq frobInner S NeZ
      have hc : ∀ i j, (L * L * Z i j) * (L * L * Z i j) =
          (L * L) * (e i j * e i j) + (2 * L) * (e i j * matMul e Z i j) + (matMul e Z i j * matMul e Z i j) := by
        intro i j
        rw [hid i j, Int.add_mul, Int.mul_add, Int.mul_add]
        have ha : L * e i j * (L * e i j) = L * L * (e i j * e i j) := mul4_rearr _ _ _ _
        have hb : L * e i j * matMul e Z i j = L * (e i j * matMul e Z i j) := Int.mul_assoc _ _ _
        have hc' : matMul e Z i j * (L * e i j) = L * (e i j * matMul e Z i j) := by rw [Int.mul_comm, hb]
        have h2L : (2 * L) * (e i j * matMul e Z i j) = L * (e i j * matMul e Z i j) + L * (e i j * matMul e Z i j) := by
          rw [Int.mul_assoc 2]; omega
        rw [ha, hb, hc', h2L]; omega
      rw [sumFin_congr (fun i => sumFin_congr (fun j => hc i j))]
      rw [sumFin_congr (fun i => by rw [sumFin_add, sumFin_add, sumFin_mul_left (L * L), sumFin_mul_left (2 * L)])]
      rw [sumFin_add, sumFin_add, sumFin_mul_left (L * L), sumFin_mul_left (2 * L)]; rfl
    rw [← hLHS, hRHS]
  -- AM-GM with `v = 2`: `4 * frobInner e (matMul e Z) ≤ 4 * S + NeZ` (from `frobSq (2 • e - eZ) ≥ 0`!)
  have hamgm : 4 * frobInner e (matMul e Z) ≤ 4 * S + NeZ := by
    have hnn : 0 ≤ frobSq (fun i j => 2 * e i j - matMul e Z i j) := frobSq_nonneg _
    have hexp : frobSq (fun i j => 2 * e i j - matMul e Z i j) = 4 * S - 4 * frobInner e (matMul e Z) + NeZ := by
      unfold frobSq frobInner S NeZ
      have hc : ∀ i j, (2 * e i j - matMul e Z i j) * (2 * e i j - matMul e Z i j) =
          4 * (e i j * e i j) - 4 * (e i j * matMul e Z i j) + (matMul e Z i j * matMul e Z i j) := by
        intro i j
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have ha : 2 * e i j * (2 * e i j) = 4 * (e i j * e i j) := mul4_rearr 2 (e i j) 2 (e i j)
        have hb : 2 * e i j * matMul e Z i j = 2 * (e i j * matMul e Z i j) := Int.mul_assoc _ _ _
        have hc' : matMul e Z i j * (2 * e i j) = 2 * (e i j * matMul e Z i j) := by rw [Int.mul_comm, hb]
        rw [ha, hb, hc']; omega
      rw [sumFin_congr (fun i => sumFin_congr (fun j => hc i j))]
      rw [sumFin_congr (fun i => by rw [sumFin_add, sumFin_sub, sumFin_mul_left 4, sumFin_mul_left 4])]
      rw [sumFin_add, sumFin_sub, sumFin_mul_left 4, sumFin_mul_left 4]; rfl
    omega
  have h1 : 2 * (2 * L * frobInner e (matMul e Z)) = L * (4 * frobInner e (matMul e Z)) := by
    rw [← Int.mul_assoc 2 (2 * L), ← Int.mul_assoc 2 2 L, Int.mul_comm (2 * 2) L, Int.mul_assoc L]; rfl
  have h2 : L * (4 * frobInner e (matMul e Z)) ≤ L * (4 * S + NeZ) :=
    Int.mul_le_mul_of_nonneg_left hamgm (by omega)
  have h3' : (L + 2) * NeZ ≤ (L + 2) * (3 * S) :=
    Int.mul_le_mul_of_nonneg_left h3 (by omega)
  have h10 : 10 * (L * L * L * L) ≤ (2 * (L * L) + 7 * L + 6) * S := by
    have hmul2 : 10 * (L * L * L * L) = 2 * (L * L * S) + L * (4 * frobInner e (matMul e Z)) + 2 * NeZ := by
      have := congrArg (fun x => 2 * x) hEq
      rw [Int.mul_add, Int.mul_add, h1] at this
      have h10' : 2 * (5 * (L * L * L * L)) = 10 * (L * L * L * L) := by rw [← Int.mul_assoc]; rfl
      rw [h10'] at this; exact this
    have hcomb : 2 * (L * L * S) + L * (4 * S + NeZ) + 2 * NeZ = 2 * (L * L) * S + 4 * L * S + (L + 2) * NeZ := by
      rw [Int.mul_add, Int.add_mul, ← Int.mul_assoc 2 (L * L) S, ← Int.mul_assoc L 4 S, Int.mul_comm L 4]
      omega
    have hfinal : 2 * (L * L) * S + 4 * L * S + (L + 2) * (3 * S) = (2 * (L * L) + 7 * L + 6) * S := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul, ← Int.mul_assoc L 3 S, Int.mul_comm L 3]
      have h6 : 2 * (3 * S) = 6 * S := by rw [← Int.mul_assoc]; rfl
      have h7 : 4 * L * S + 3 * L * S = 7 * L * S := by rw [← Int.add_mul, ← Int.add_mul]; rfl
      rw [h6]; omega
    omega
  have hcoeff_nn : 0 ≤ 2 * (L * L) + 7 * L + 6 := by
    have : 0 ≤ L * L := Int.mul_nonneg (by omega) (by omega); omega
  have hS_step : (2 * (L * L) + 7 * L + 6) * S ≤ (2 * (L * L) + 7 * L + 6) * (4 * L * L + 2) :=
    Int.mul_le_mul_of_nonneg_left he hcoeff_nn
  -- Polynomial positivity at `t = L - 15 ≥ 0`: `10 L^4 > (2 L^2 + 7 L + 6) * (4 L^2 + 2)`!
  have hpoly : 0 < 10 * (L * L * L * L) - (2 * (L * L) + 7 * L + 6) * (4 * L * L + 2) := by
    let t : Int := L - 15
    have ht : 0 ≤ t := by omega
    have hLt : evalPoly [15, 1] t = L := by simp [evalPoly, t]; omega
    have h2t : evalPoly [2] t = 2 := by simp [evalPoly]
    have h6t : evalPoly [6] t = 6 := by simp [evalPoly]
    let pL : List Int := [15, 1]
    let pL2 := pMul pL pL
    let pS := pAdd (pScale 4 pL2) [2]
    let pC := pAdd (pAdd (pScale 2 pL2) (pScale 7 pL)) [6]
    let pDiff := pSub (pScale 10 (pMul pL2 pL2)) (pMul pC pS)
    have hpos : 0 < evalPoly pDiff t := evalPoly_pos pDiff t ht (by decide) (by decide)
    simp only [pDiff, pC, pS, pL2, pL, evalPoly_sub, evalPoly_scale, evalPoly_mul, evalPoly_add, hLt, h2t, h6t] at hpos
    have h1' : (L * L) * (L * L) = L * L * L * L := by rw [← Int.mul_assoc]
    have h2' : 4 * (L * L) + 2 = 4 * L * L + 2 := by rw [Int.mul_assoc]
    rw [h1', h2'] at hpos
    exact hpos
  omega

/-! ### Exact `I_6` Determinant Identity `det 6 (L^2 I_6 - e) = L^12` (`L ≥ 15`, `frobSq e ≤ 4 L^2 + 2`) -/

/-- Upper-triangular off-diagonal sum of squares `∑_{i < j} (e i j^2 + e j i^2)`. -/
def offDiagSqSum : (n : Nat) → Mat n n → Int
  | 0, _ => 0
  | n + 1, e =>
    sumFin n (fun j => e 0 j.succ * e 0 j.succ + e j.succ 0 * e j.succ 0) +
    offDiagSqSum n (minor e 0 0)

theorem offDiagSqSum_nonneg {n : Nat} (e : Mat n n) : 0 ≤ offDiagSqSum n e := by
  induction n with
  | zero => simp [offDiagSqSum]
  | succ n ih =>
    simp only [offDiagSqSum]
    have h1 : 0 ≤ sumFin n (fun j => e 0 j.succ * e 0 j.succ + e j.succ 0 * e j.succ 0) :=
      sumFin_nonneg (fun j => by have := sq_nonneg (e 0 j.succ); have := sq_nonneg (e j.succ 0); omega)
    have h2 := ih (minor e 0 0)
    omega

theorem offDiagSqSum_le_frobSq {n : Nat} (e : Mat n n) :
    offDiagSqSum n e + sumFin n (fun i => e i i * e i i) = frobSq e := by
  induction n with
  | zero => simp [offDiagSqSum, sumFin, frobSq]
  | succ n ih =>
    simp only [offDiagSqSum, frobSq]
    rw [sumFin_succ_zero (fun i => sumFin (n + 1) (fun j => e i j * e i j))]
    rw [sumFin_succ_zero (fun j => e 0 j * e 0 j)]
    have hrest : sumFin n (fun i => sumFin (n + 1) (fun j => e i.succ j * e i.succ j)) =
        sumFin n (fun i => e i.succ 0 * e i.succ 0) + frobSq (minor e 0 0) := by
      have h1 : ∀ i : Fin n, sumFin (n + 1) (fun j => e i.succ j * e i.succ j) =
          e i.succ 0 * e i.succ 0 + sumFin n (fun j => minor e 0 0 i j * minor e 0 0 i j) := by
        intro i
        rw [sumFin_succ_zero (fun j => e i.succ j * e i.succ j)]
        exact congrArg (e i.succ 0 * e i.succ 0 + ·) (sumFin_congr (fun j => by simp [minor, succAbove_zero]))
      rw [sumFin_congr h1, sumFin_add]; rfl
    rw [hrest, sumFin_succ_zero (fun i => e i i * e i i)]
    have hdiag_sub : sumFin n (fun i => e i.succ i.succ * e i.succ i.succ) =
                     sumFin n (fun i => minor e 0 0 i i * minor e 0 0 i i) :=
      sumFin_congr (fun i => by simp [minor, succAbove_zero])
    rw [hdiag_sub, sumFin_add]
    have hih := ih (minor e 0 0)
    omega

theorem permBound_diag_step (k : Nat) (D E : Int) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    D * permBound k k D E ≤ permBound (k + 1) (k + 1) D E := by
  simp only [permBound]
  have h1 := Int.mul_nonneg (Int.mul_nonneg (ofNat_nonneg k) hE) (permBound_nonneg k (k - 1) D E hD hE)
  have h2 := Int.mul_nonneg (Int.mul_nonneg (ofNat_nonneg (k - k)) hE) (permBound_nonneg k k D E hD hE)
  omega

/-- Recursive `k ≥ 3` off-diagonal determinant error bound for `I_m` (`D = L^2 + 2L`, `E = 2L`). -/
def k3ErrBound : Nat → Int → Int → Int
  | 0, _, _ => 0
  | 1, _, _ => 0
  | m + 2, D, E =>
    D * k3ErrBound (m + 1) D E +
    Int.ofNat (m + 1) * Int.ofNat m * (E * E) * permBound m (m - 1) D E

def k3ErrBoundPoly : Nat → List Int → List Int → List Int
  | 0, _, _ => [0]
  | 1, _, _ => [0]
  | m + 2, D, E =>
    pAdd (pMul D (k3ErrBoundPoly (m + 1) D E))
         (pMul (pScale (Int.ofNat (m + 1) * Int.ofNat m) (pMul E E)) (permBoundPoly m (m - 1) D E))

theorem evalPoly_k3ErrBoundPoly (n : Nat) (D E : List Int) (x : Int) :
    evalPoly (k3ErrBoundPoly n D E) x = k3ErrBound n (evalPoly D x) (evalPoly E x) := by
  match n with
  | 0 => simp [k3ErrBoundPoly, k3ErrBound, evalPoly]
  | 1 => simp [k3ErrBoundPoly, k3ErrBound, evalPoly]
  | m + 2 =>
    simp only [k3ErrBoundPoly, k3ErrBound, evalPoly_add, evalPoly_mul, evalPoly_scale, evalPoly_permBoundPoly]
    rw [evalPoly_k3ErrBoundPoly (m + 1) D E x]

theorem prodFin_succ_zero {n : Nat} (f : Fin (n + 1) → Int) :
    prodFin (n + 1) f = f 0 * prodFin n (fun i => f i.succ) := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih =>
    have h1 : prodFin (n + 2) f = prodFin (n + 1) (fun i => f i.castSucc) * f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
    have h2 : prodFin (n + 1) (fun i => f i.succ) = prodFin n (fun i => f i.castSucc.succ) * f (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ := rfl
    rw [h1, h2, ← Int.mul_assoc, ih (fun i => f i.castSucc)]
    have hc : prodFin n (fun i => f i.succ.castSucc) = prodFin n (fun i => f i.castSucc.succ) :=
      prodFin_congr (fun _ => rfl)
    rw [hc]; rfl

/-- Core inductive bound on `2 * |det n (L^2 I_n - e) - prod_i (L^2 - e_{ii})|`! -/
theorem two_mul_det_sub_diagProd_le (n : Nat) (L : Int) (hL : L ≥ 15) :
    ∀ (e : Mat n n), (∀ i j, iabs (e i j) ≤ 2 * L) →
      2 * iabs (det n (fun i j => L * L * matId n i j - e i j) - prodFin n (fun i => L * L - e i i)) ≤
      permBound (n - 2) (n - 2) (L * L + 2 * L) (2 * L) * offDiagSqSum n e +
      2 * k3ErrBound n (L * L + 2 * L) (2 * L) := by
  let D := L * L + 2 * L
  let E := 2 * L
  have hE : 0 ≤ E := by omega
  have hD : 0 ≤ D := by have := Int.mul_nonneg (by omega : 0 ≤ L) (by omega : 0 ≤ L); omega
  have hED : E ≤ D := by have := Int.mul_nonneg (by omega : 0 ≤ L) (by omega : 0 ≤ L); omega
  induction n with
  | zero =>
    intro e _
    simp [det, prodFin, iabs, offDiagSqSum, k3ErrBound]
  | succ n ih =>
    cases n with
    | zero =>
      intro e _
      have hdet1 : det 1 (fun i j => L * L * matId 1 i j - e i j) = L * L - e 0 0 := by
        simp [det, sumFin, signInt, matId]
      have hprod1 : prodFin 1 (fun i => L * L - e i i) = L * L - e 0 0 := by
        simp [prodFin]
      rw [hdet1, hprod1]
      simp [iabs, offDiagSqSum, k3ErrBound, sumFin]
    | succ m =>
      -- Size is `m + 2`!
      intro e he
      let M : Mat (m + 2) (m + 2) := fun i j => L * L * matId (m + 2) i j - e i j
      let e' : Mat (m + 1) (m + 1) := minor e 0 0
      let M' : Mat (m + 1) (m + 1) := fun a b => L * L * matId (m + 1) a b - e' a b
      have hdet_split : det (m + 2) M =
          (L * L - e 0 0) * det (m + 1) M' +
          sumFin (m + 1) (fun j => signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ)) := by
        have htop : det (m + 2) M =
            sumFin (m + 2) (fun j => signInt j.val * M 0 j * det (m + 1) (minor M 0 j)) := rfl
        rw [htop, sumFin_succ_zero]
        congr 1
        · have h0 : signInt (0 : Fin (m + 2)).val * M 0 0 = L * L - e 0 0 := by simp [signInt, M, matId]
          have hm : ∀ a b : Fin (m + 1), minor M 0 0 a b = M' a b := by
            intro a b; simp only [minor, M, M', e', matId, succAbove_zero]
            by_cases h : a.val = b.val <;> simp [h]
          rw [h0, det_congr hm]
        · apply sumFin_congr; intro j
          have hne : (0 : Nat) ≠ j.succ.val := by simp
          have h0j : M 0 j.succ = -e 0 j.succ := by simp [M, matId, hne]
          rw [h0j]
      have hprod_split : prodFin (m + 2) (fun i => L * L - e i i) =
          (L * L - e 0 0) * prodFin (m + 1) (fun a => L * L - e' a a) := by
        rw [prodFin_succ_zero]
        exact congrArg ((L * L - e 0 0) * ·) (prodFin_congr (fun a => by simp only [e', minor, succAbove_zero]))
      have hdiff_eq : det (m + 2) M - prodFin (m + 2) (fun i => L * L - e i i) =
          (L * L - e 0 0) * (det (m + 1) M' - prodFin (m + 1) (fun a => L * L - e' a a)) +
          sumFin (m + 1) (fun j => signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ)) := by
        rw [hdet_split, hprod_split, Int.mul_sub]; omega
      -- Part 1: diagonal recursive diff
      have hdiag_abs : iabs (L * L - e 0 0) ≤ D := by
        have h1 := iabs_sub (L * L) (e 0 0)
        have h2 : iabs (L * L) = L * L := by unfold iabs; simp [Int.mul_nonneg (by omega : 0 ≤ L) (by omega : 0 ≤ L)]
        have h3 := he 0 0
        omega
      have hpart1 : 2 * iabs ((L * L - e 0 0) * (det (m + 1) M' - prodFin (m + 1) (fun a => L * L - e' a a))) ≤
          permBound m m D E * offDiagSqSum (m + 1) e' + 2 * (D * k3ErrBound (m + 1) D E) := by
        rw [iabs_mul]
        have hih' := ih e' (fun a b => he _ _)
        have hmul1 : 2 * (iabs (L * L - e 0 0) * iabs (det (m + 1) M' - prodFin (m + 1) (fun a => L * L - e' a a))) =
                     iabs (L * L - e 0 0) * (2 * iabs (det (m + 1) M' - prodFin (m + 1) (fun a => L * L - e' a a))) := by
          rw [Int.mul_left_comm]
        rw [hmul1]
        have hle1 : iabs (L * L - e 0 0) * (2 * iabs (det (m + 1) M' - prodFin (m + 1) (fun a => L * L - e' a a))) ≤
                    D * (permBound (m + 1 - 2) (m + 1 - 2) D E * offDiagSqSum (m + 1) e' + 2 * k3ErrBound (m + 1) D E) :=
          mul_le_mul_nonneg (iabs_nonneg _) (by have := iabs_nonneg (det (m + 1) M' - prodFin (m + 1) (fun a => L * L - e' a a)); omega) hdiag_abs hih'
        rw [Int.mul_add, ← Int.mul_assoc D (permBound _ _ _ _), Int.mul_left_comm D 2] at hle1
        have hterm_le : D * permBound (m + 1 - 2) (m + 1 - 2) D E * offDiagSqSum (m + 1) e' ≤
                        permBound m m D E * offDiagSqSum (m + 1) e' := by
          cases m with
          | zero =>
            have h0 : offDiagSqSum 1 e' = 0 := by simp [offDiagSqSum, sumFin]
            rw [h0, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
          | succ m' =>
            have hsub : m' + 1 + 1 - 2 = m' := by omega
            rw [hsub]
            exact Int.mul_le_mul_of_nonneg_right (permBound_diag_step m' D E hD hE) (offDiagSqSum_nonneg e')
        omega
      -- Part 2: bound each `det (m + 1) (minor M 0 j.succ)` by expanding along row `j`!
      have hpart2 : 2 * iabs (sumFin (m + 1) (fun j => signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ))) ≤
          permBound m m D E * sumFin (m + 1) (fun j => e 0 j.succ * e 0 j.succ + e j.succ 0 * e j.succ 0) +
          2 * (Int.ofNat (m + 1) * Int.ofNat m * (E * E) * permBound m (m - 1) D E) := by
        have heach : ∀ j : Fin (m + 1),
            2 * iabs (signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ)) ≤
            permBound m m D E * (e 0 j.succ * e 0 j.succ + e j.succ 0 * e j.succ 0) +
            2 * (Int.ofNat m * (E * E) * permBound m (m - 1) D E) := by
          intro j
          rw [iabs_mul, iabs_mul, iabs_signInt, Int.one_mul, iabs_neg]
          -- Expand `det (m + 1) (minor M 0 j.succ)` along row `j` (which is original row `j.succ`)!
          rw [det_laplace_row (minor M 0 j.succ) j, sumFin_succ_zero]
          -- Col 0 entry of `minor M 0 j.succ` at row `j` is `M j.succ 0 = -e j.succ 0`,
          -- and `minor (minor M 0 j.succ) j 0` has `m` diagonal entries (all bounded by `D`)!
          have hcol0 : iabs (signInt (j.val + (0 : Fin (m + 1)).val) * minor M 0 j.succ j 0 * det m (minor (minor M 0 j.succ) j 0)) ≤
                       iabs (e j.succ 0) * permBound m m D E := by
            rw [iabs_mul, iabs_mul, iabs_signInt, Int.one_mul]
            have hent : minor M 0 j.succ j 0 = -e j.succ 0 := by
              simp only [minor, succAbove_zero, succAbove_succ_zero, M, matId]
              have hne : j.succ.val ≠ 0 := by simp
              simp [hne]
            rw [hent, iabs_neg]
            -- Bound `det m (minor (minor M 0 j.succ) j 0)` by `permBound m m D E`
            let N := minor (minor M 0 j.succ) j 0
            have hN_b : ∀ a b : Fin m, if (some a : Option (Fin m)) = some b then iabs (N a b) ≤ D else iabs (N a b) ≤ E := by
              intro a b
              simp only [N, minor, succAbove_zero, succAbove_succ_succ, M, matId]
              by_cases hab : a = b
              · subst hab; simp only [↓reduceIte, Int.mul_one]
                have h1 := iabs_sub (L * L) (e (succAbove j a).succ (succAbove j a).succ)
                have h2 : iabs (L * L) = L * L := by unfold iabs; simp [Int.mul_nonneg (by omega : 0 ≤ L) (by omega : 0 ≤ L)]
                have h3 := he (succAbove j a).succ (succAbove j a).succ
                omega
              · have hne_o : ¬ ((some a : Option (Fin m)) = some b) := fun h => hab (Option.some.inj h)
                have hne_sa : (succAbove j a).succ.val ≠ (succAbove j b).succ.val := by
                  intro h; apply hab
                  have hv : (succAbove j a).val = (succAbove j b).val := by simp at h; exact h
                  simp only [succAbove_val] at hv
                  apply Fin.ext; split at hv <;> split at hv <;> omega
                simp only [hne_o, hne_sa, ↓reduceIte, Int.mul_zero, Int.zero_sub, iabs_neg]
                exact he _ _
            have hN_det := iabs_det_le_permBound m D E hE hED N (fun a => some a) hN_b
              (fun a1 a2 b h1 h2 => (Option.some.inj h1).trans (Option.some.inj h2).symm)
            have hcnt : (List.finRange m).countP (fun a : Fin m => (some a : Option (Fin m)).isSome) = m := by
              have h1 : (fun a : Fin m => (some a : Option (Fin m)).isSome) = (fun _ => true) := funext (fun _ => rfl)
              rw [h1, List.countP_true, List.length_finRange]
            rw [hcnt] at hN_det
            exact Int.mul_le_mul_of_nonneg_left hN_det (iabs_nonneg _)
          -- Cols `c.succ` (`c : Fin m`): entry is `-e j.succ (succAbove j.succ c.succ)` (off-diag, `≤ E`!),
          -- and `minor (minor M 0 j.succ) j c.succ` has at most `m - 1` diagonal entries (`≤ permBound m (m - 1) D E`)!
          have hcol_rest : iabs (sumFin m (fun c : Fin m =>
              signInt (j.val + c.succ.val) * minor M 0 j.succ j c.succ * det m (minor (minor M 0 j.succ) j c.succ))) ≤
              Int.ofNat m * E * permBound m (m - 1) D E := by
            have hterm : ∀ c : Fin m,
                iabs (signInt (j.val + c.succ.val) * minor M 0 j.succ j c.succ * det m (minor (minor M 0 j.succ) j c.succ)) ≤
                E * permBound m (m - 1) D E := by
              intro c
              rw [iabs_mul, iabs_mul, iabs_signInt, Int.one_mul]
              have hent_ne : j.succ.val ≠ (succAbove j.succ c.succ).val :=
                fun h => succAbove_ne j.succ c.succ (Fin.ext h.symm)
              have hent_le : iabs (minor M 0 j.succ j c.succ) ≤ E := by
                simp only [minor, succAbove_zero, M, matId, hent_ne, ↓reduceIte, Int.mul_zero, Int.zero_sub, iabs_neg]
                exact he _ _
              -- In `minor (minor M 0 j.succ) j c.succ`:
              -- row `a : Fin m` is original row `(succAbove j a).succ`
              -- col `b : Fin m` is original col `(succAbove j (succAbove c b)).succ`?
              -- Wait: `succAbove j.succ (succAbove c.succ b)`! Since `c.succ = succAbove 0 c`, Wait:
              -- `succAbove j.succ (succAbove c.succ b)`:
              -- Diagonal entry occurs when `(succAbove j a).succ = succAbove j.succ (succAbove c.succ b)`.
              -- Since `succAbove j.succ x = j.succ` NEVER happens, and `0 = succAbove j.succ 0` is deleted when `b` avoids `0`?
              -- Wait: col `0` is STILL in `minor (minor M 0 j.succ) j c.succ` (as `b = 0`, where `succAbove c.succ 0 = 0`, `succAbove j.succ 0 = 0`)!
              -- And original row `0` was deleted, so column `0` (`b = 0`) has NO diagonal entry at all!
              -- Therefore ALL diagonal entries lie in columns `b.succ` (`m - 1` columns total), so AT MOST `m - 1` rows have a diagonal entry!
              let N := minor (minor M 0 j.succ) j c.succ
              -- For each row `a : Fin m`, its original row index is `(succAbove j a).succ`.
              -- Does `(succAbove j a).succ` equal `succAbove j.succ (succAbove c.succ b)` for some `b : Fin m`?
              -- Note: `succAbove j.succ y = (succAbove j a).succ` iff `y = a.succ`! (Since `succAbove j.succ a.succ = (succAbove j a).succ`!)
              -- And `succAbove c.succ b = a.succ` has a solution `b : Fin m` iff `a.succ ≠ c.succ`, i.e., `a ≠ c`!
              -- When `a ≠ c`, the unique solution is `b = predAbove c.succ a.succ _`!
              let bigC : Fin m → Option (Fin m) := fun a =>
                if hne : a = c then none
                else some (predAbove c.succ a.succ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))))
              have hN_b : ∀ a b : Fin m, if bigC a = some b then iabs (N a b) ≤ D else iabs (N a b) ≤ E := by
                intro a b
                simp only [bigC, N, minor, succAbove_zero]
                by_cases hac : a = c
                · subst hac
                  simp only [↓reduceDIte, reduceCtorEq, ↓reduceIte, M, matId]
                  have hne_val : (succAbove j a).succ.val ≠ (succAbove j.succ (succAbove a.succ b)).val := by
                    intro h
                    have h1 : succAbove j.succ a.succ = succAbove j.succ (succAbove a.succ b) := by
                      rw [succAbove_succ_succ]; exact Fin.ext h
                    have h2 : a.succ = succAbove a.succ b := succAbove_inj j.succ h1
                    exact succAbove_ne a.succ b h2.symm
                  simp only [hne_val, ↓reduceIte, Int.mul_zero, Int.zero_sub, iabs_neg]
                  exact he _ _
                · simp only [hac, ↓reduceDIte]
                  by_cases hpb : predAbove c.succ a.succ (fun h => hac (Fin.ext (by simpa using congrArg Fin.val h))) = b
                  · subst hpb; simp only [↓reduceIte, M, matId]
                    have hsb := succAbove_predAbove c.succ a.succ (fun h => hac (Fin.ext (by simpa using congrArg Fin.val h)))
                    rw [hsb, succAbove_succ_succ]
                    simp only [↓reduceIte, Int.mul_one]
                    have h1 := iabs_sub (L * L) (e (succAbove j a).succ (succAbove j a).succ)
                    have h2 : iabs (L * L) = L * L := by unfold iabs; simp [Int.mul_nonneg (by omega : 0 ≤ L) (by omega : 0 ≤ L)]
                    have h3 := he (succAbove j a).succ (succAbove j a).succ
                    omega
                  · have hne_o : ¬ (some (predAbove c.succ a.succ (fun h => hac (Fin.ext (by simpa using congrArg Fin.val h)))) = some b) :=
                      fun h => hpb (Option.some.inj h)
                    simp only [hne_o, ↓reduceIte, M, matId]
                    have hne_val : (succAbove j a).succ.val ≠ (succAbove j.succ (succAbove c.succ b)).val := by
                      intro h; apply hpb
                      have h1 : succAbove j.succ a.succ = succAbove j.succ (succAbove c.succ b) := by
                        rw [succAbove_succ_succ]; exact Fin.ext h
                      have h2 : a.succ = succAbove c.succ b := succAbove_inj j.succ h1
                      have h3 := succAbove_predAbove c.succ a.succ (fun h' => hac (Fin.ext (by simpa using congrArg Fin.val h')))
                      exact succAbove_inj c.succ (h3.trans h2)
                    simp only [hne_val, ↓reduceIte, Int.mul_zero, Int.zero_sub, iabs_neg]
                    exact he _ _
              have hN_inj : ∀ a1 a2 b : Fin m, bigC a1 = some b → bigC a2 = some b → a1 = a2 := by
                intro a1 a2 b h1 h2
                simp only [bigC] at h1 h2
                split at h1; · cases h1
                split at h2; · cases h2
                rename_i hne1 hne2
                have hs := predAbove_inj c.succ a1.succ a2.succ _ _ ((Option.some.inj h1).trans (Option.some.inj h2).symm)
                exact Fin.ext (by simpa using congrArg Fin.val hs)
              have hN_det := iabs_det_le_permBound m D E hE hED N bigC hN_b hN_inj
              have hcnt : (List.finRange m).countP (fun a => (bigC a).isSome) = m - 1 := by
                have h1 : (fun a => (bigC a).isSome) = (fun a => decide (a ≠ c)) :=
                  funext (fun a => by simp only [bigC]; by_cases h : a = c <;> simp [h])
                rw [h1]
                have hpart : ∀ (Ls : List (Fin m)), Ls.Nodup →
                    (c ∈ Ls → Ls.countP (fun a => decide (a ≠ c)) = Ls.length - 1) ∧
                    (c ∉ Ls → Ls.countP (fun a => decide (a ≠ c)) = Ls.length) := by
                  intro Ls hnd
                  induction Ls with
                  | nil => simp
                  | cons x xs ihxs =>
                    have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
                    have ⟨hin, hnout⟩ := ihxs hxsnd
                    constructor
                    · intro hmem
                      simp only [List.countP_cons, List.length_cons]
                      by_cases hxc : x = c
                      · subst hxc; rw [hnout hxnot]; simp
                      · have hmem' : c ∈ xs := by cases List.mem_cons.mp hmem with | inl h => exact absurd h.symm hxc | inr h => exact h
                        have hpos : xs.length ≥ 1 := List.length_pos_of_mem hmem'
                        rw [hin hmem']; simp [hxc]; omega
                    · intro hnot
                      have hxc : x ≠ c := fun h => hnot (by subst h; simp)
                      have hnot' : c ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
                      simp only [List.countP_cons, List.length_cons, hnout hnot', hxc, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
                have hres := (hpart (List.finRange m) (List.nodup_finRange m)).1 (List.mem_finRange c)
                rw [List.length_finRange] at hres; exact hres
              rw [hcnt] at hN_det
              exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) hent_le hN_det
            have hsum := Int.le_trans (iabs_sumFin_le _) (sumFin_le hterm)
            rw [sumFin_const, ← Int.mul_assoc] at hsum; exact hsum
          -- Combine `hcol0` and `hcol_rest`!
          have htri := iabs_add (signInt (j.val + (0 : Fin (m + 1)).val) * minor M 0 j.succ j 0 * det m (minor (minor M 0 j.succ) j 0))
                                (sumFin m (fun c => signInt (j.val + c.succ.val) * minor M 0 j.succ j c.succ * det m (minor (minor M 0 j.succ) j c.succ)))
          have hcomb : iabs (det (m + 1) (minor M 0 j.succ)) ≤
              iabs (e j.succ 0) * permBound m m D E + Int.ofNat m * E * permBound m (m - 1) D E := by
            rw [det_laplace_row (minor M 0 j.succ) j, sumFin_succ_zero]; omega
          -- Wait: goal already expanded `det_laplace_row`, so directly use `htri`!
          have h1 : 2 * (iabs (e 0 j.succ) * iabs (signInt (j.val + (0 : Fin (m + 1)).val) * minor M 0 j.succ j 0 * det m (minor (minor M 0 j.succ) j 0) +
              sumFin m (fun c => signInt (j.val + c.succ.val) * minor M 0 j.succ j c.succ * det m (minor (minor M 0 j.succ) j c.succ)))) ≤
              2 * (iabs (e 0 j.succ) * (iabs (e j.succ 0) * permBound m m D E + Int.ofNat m * E * permBound m (m - 1) D E)) := by
            have hle_sum : iabs (signInt (j.val + (0 : Fin (m + 1)).val) * minor M 0 j.succ j 0 * det m (minor (minor M 0 j.succ) j 0) +
                sumFin m (fun c => signInt (j.val + c.succ.val) * minor M 0 j.succ j c.succ * det m (minor (minor M 0 j.succ) j c.succ))) ≤
                iabs (e j.succ 0) * permBound m m D E + Int.ofNat m * E * permBound m (m - 1) D E := by omega
            have hmul := Int.mul_le_mul_of_nonneg_left hle_sum (iabs_nonneg (e 0 j.succ))
            omega
          -- Split RHS of `h1`:
          -- Term A: `2 * iabs (e 0 j.succ) * iabs (e j.succ 0) * permBound m m D E ≤ (e 0 j.succ^2 + e j.succ 0^2) * permBound m m D E`
          have hA : 2 * (iabs (e 0 j.succ) * (iabs (e j.succ 0) * permBound m m D E)) ≤
                    permBound m m D E * (e 0 j.succ * e 0 j.succ + e j.succ 0 * e j.succ 0) := by
            have havg := iabs_mul_le_sq_avg (e 0 j.succ) (e j.succ 0)
            rw [iabs_mul] at havg
            have hPnn := permBound_nonneg m m D E hD hE
            have hmul := Int.mul_le_mul_of_nonneg_left havg hPnn
            have hlhs : 2 * (iabs (e 0 j.succ) * (iabs (e j.succ 0) * permBound m m D E)) =
                        permBound m m D E * (2 * (iabs (e 0 j.succ) * iabs (e j.succ 0))) := by
              rw [← Int.mul_assoc (iabs (e 0 j.succ)), Int.mul_comm (iabs (e 0 j.succ) * iabs (e j.succ 0))]
              rw [Int.mul_left_comm 2]
            rw [hlhs]; exact hmul
          -- Term B: `2 * iabs (e 0 j.succ) * (m * E * permBound m (m-1) D E) ≤ 2 * (m * E^2 * permBound m (m-1) D E)`
          have hB : 2 * (iabs (e 0 j.succ) * (Int.ofNat m * E * permBound m (m - 1) D E)) ≤
                    2 * (Int.ofNat m * (E * E) * permBound m (m - 1) D E) := by
            have hrest_nn : 0 ≤ Int.ofNat m * E * permBound m (m - 1) D E :=
              Int.mul_nonneg (Int.mul_nonneg (ofNat_nonneg m) hE) (permBound_nonneg m (m - 1) D E hD hE)
            have hmul := Int.mul_le_mul_of_nonneg_right (he 0 j.succ) hrest_nn
            have hrhs : E * (Int.ofNat m * E * permBound m (m - 1) D E) =
                        Int.ofNat m * (E * E) * permBound m (m - 1) D E := by
              rw [← Int.mul_assoc E (Int.ofNat m * E), ← Int.mul_assoc E (Int.ofNat m) E]
              rw [Int.mul_comm E (Int.ofNat m), Int.mul_assoc (Int.ofNat m) E E]
            rw [hrhs] at hmul; omega
          rw [Int.mul_add, Int.mul_add] at h1
          omega
        have hsum : 2 * iabs (sumFin (m + 1) (fun j : Fin (m + 1) => signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ))) ≤
            sumFin (m + 1) (fun j => permBound m m D E * (e 0 j.succ * e 0 j.succ + e j.succ 0 * e j.succ 0) +
                                     2 * (Int.ofNat m * (E * E) * permBound m (m - 1) D E)) := by
          have h1 := iabs_sumFin_le (fun j : Fin (m + 1) => signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ))
          have h2 : 2 * sumFin (m + 1) (fun j : Fin (m + 1) => iabs (signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ))) =
                    sumFin (m + 1) (fun j : Fin (m + 1) => 2 * iabs (signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ))) :=
            (sumFin_mul_left 2 _).symm
          have h3 := sumFin_le heach
          omega
        rw [sumFin_add, sumFin_mul_left, sumFin_const] at hsum
        have hrearr : Int.ofNat (m + 1) * (2 * (Int.ofNat m * (E * E) * permBound m (m - 1) D E)) =
                      2 * (Int.ofNat (m + 1) * Int.ofNat m * (E * E) * permBound m (m - 1) D E) := by
          rw [Int.mul_left_comm (Int.ofNat (m + 1)) 2]
          congr 1; rw [← Int.mul_assoc, ← Int.mul_assoc]
        rw [hrearr] at hsum
        exact hsum
      -- Combine `hpart1` and `hpart2`!
      have htri_all := iabs_add ((L * L - e 0 0) * (det (m + 1) M' - prodFin (m + 1) (fun a => L * L - e' a a)))
                                (sumFin (m + 1) (fun j => signInt j.succ.val * (-e 0 j.succ) * det (m + 1) (minor M 0 j.succ)))
      rw [hdiff_eq]
      have hsub_m : m + 2 - 2 = m := by omega
      have h_off : offDiagSqSum (m + 2) e =
                   sumFin (m + 1) (fun j => e 0 j.succ * e 0 j.succ + e j.succ 0 * e j.succ 0) + offDiagSqSum (m + 1) e' := rfl
      have h_k3 : k3ErrBound (m + 2) D E =
                  D * k3ErrBound (m + 1) D E + Int.ofNat (m + 1) * Int.ofNat m * (E * E) * permBound m (m - 1) D E := rfl
      rw [hsub_m, h_off, h_k3, Int.mul_add (permBound m m D E), Int.mul_add 2]
      omega

/-- Pure-integer bound on `|∏_{i=0}^5 (L^2 - a_i) - L^12|` when `∑ a_i^2 ≤ 4 L^2 + 2` and `L ≥ 15`. -/
theorem diagProd6_diff_le (L : Int) (hL : L ≥ 15) (a : Fin 6 → Int)
    (hsum : sumFin 6 (fun i => a i * a i) ≤ 4 * L * L + 2) :
    iabs (prodFin 6 (fun i => L * L - a i) - powInt L 12) ≤
    5 * L * powInt L 10 + 3 * (4 * L * L + 2) * powInt L 8 +
    20 * powInt (2 * L) 3 * powInt L 6 + 15 * powInt (2 * L) 4 * powInt L 4 +
    6 * powInt (2 * L) 5 * powInt L 2 + powInt (2 * L) 6 := by
  let a0 := a 0; let a1 := a 1; let a2 := a 2; let a3 := a 3; let a4 := a 4; let a5 := a 5
  have hsum_exp : a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 = sumFin 6 (fun i => a i * a i) := by
    simp only [sumFin, a0, a1, a2, a3, a4, a5, Fin.castSucc_mk, Int.zero_add]; rfl
  have hS : a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 ≤ 4 * L * L + 2 := by omega
  have ha_sq : ∀ x : Int, x * x ≤ 4 * L * L + 2 → iabs x ≤ 2 * L := by
    intro x hx
    have h1 : iabs x * iabs x = x * x := iabs_sq x
    if hle : iabs x ≤ 2 * L then exact hle
    else
    exfalso
    have hge : iabs x ≥ 2 * L + 1 := by omega
    have hsq := mul_le_mul_nonneg (by omega) (by omega) hge hge
    have hexp : (2 * L + 1) * (2 * L + 1) = 4 * L * L + 4 * L + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h4 : 2 * L * (2 * L) = 4 * L * L := by rw [mul4_rearr 2 L 2 L, ← Int.mul_assoc]; rfl
      rw [h4]; omega
    omega
  have hb0 : iabs a0 ≤ 2 * L := ha_sq a0 (by have := sq_nonneg a1; have := sq_nonneg a2; have := sq_nonneg a3; have := sq_nonneg a4; have := sq_nonneg a5; omega)
  have hb1 : iabs a1 ≤ 2 * L := ha_sq a1 (by have := sq_nonneg a0; have := sq_nonneg a2; have := sq_nonneg a3; have := sq_nonneg a4; have := sq_nonneg a5; omega)
  have hb2 : iabs a2 ≤ 2 * L := ha_sq a2 (by have := sq_nonneg a0; have := sq_nonneg a1; have := sq_nonneg a3; have := sq_nonneg a4; have := sq_nonneg a5; omega)
  have hb3 : iabs a3 ≤ 2 * L := ha_sq a3 (by have := sq_nonneg a0; have := sq_nonneg a1; have := sq_nonneg a2; have := sq_nonneg a4; have := sq_nonneg a5; omega)
  have hb4 : iabs a4 ≤ 2 * L := ha_sq a4 (by have := sq_nonneg a0; have := sq_nonneg a1; have := sq_nonneg a2; have := sq_nonneg a3; have := sq_nonneg a5; omega)
  have hb5 : iabs a5 ≤ 2 * L := ha_sq a5 (by have := sq_nonneg a0; have := sq_nonneg a1; have := sq_nonneg a2; have := sq_nonneg a3; have := sq_nonneg a4; omega)
  -- Trace bound: `|a0 + a1 + a2 + a3 + a4 + a5| ≤ 5 * L` via 1D Cauchy-Schwarz!
  have htr : iabs (a0 + a1 + a2 + a3 + a4 + a5) ≤ 5 * L := by
    have hcs := sumFin_cauchy_schwarz a (fun _ => 1)
    have h1 : sumFin 6 (fun i => a i * 1) = a0 + a1 + a2 + a3 + a4 + a5 := by
      simp only [sumFin, a0, a1, a2, a3, a4, a5, Fin.castSucc_mk, Int.mul_one, Int.zero_add]; rfl
    have h2 : sumFin 6 (fun _ : Fin 6 => (1 : Int) * 1) = 6 := by decide
    rw [h1, h2] at hcs
    let tr := a0 + a1 + a2 + a3 + a4 + a5
    have htr_sq : iabs tr * iabs tr ≤ (4 * L * L + 2) * 6 := by
      rw [iabs_sq tr]
      exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hsum (by omega))
    if hle : iabs tr ≤ 5 * L then exact hle
    else
    exfalso
    have hge : iabs tr ≥ 5 * L + 1 := by omega
    have hsq := mul_le_mul_nonneg (by omega) (by omega) hge hge
    have hexp : (5 * L + 1) * (5 * L + 1) = 25 * L * L + 10 * L + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have : 5 * L * (5 * L) = 25 * L * L := by rw [mul4_rearr 5 L 5 L, ← Int.mul_assoc]; rfl
      rw [this]; omega
    have h24 : (4 * L * L + 2) * 6 = 24 * L * L + 12 := by
      rw [Int.add_mul, Int.mul_comm (4 * L * L) 6, Int.mul_assoc 4 L L, ← Int.mul_assoc 6 4, ← Int.mul_assoc]; rfl
    have h25 : 25 * L * L = 25 * (L * L) := Int.mul_assoc 25 L L
    have h24' : 24 * L * L = 24 * (L * L) := Int.mul_assoc 24 L L
    rw [h25] at hexp; rw [h24'] at h24
    have hL2 : L * L ≥ 225 := mul_le_mul_nonneg (by omega) (by omega) hL hL
    omega
  -- Symmetric elementary polynomials `e1, e2, e3, e4, e5, e6`:
  let e1 := a0 + a1 + a2 + a3 + a4 + a5
  let e2 := a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5
  let e3 := a0*a1*a2 + a0*a1*a3 + a0*a1*a4 + a0*a1*a5 + a0*a2*a3 + a0*a2*a4 + a0*a2*a5 + a0*a3*a4 + a0*a3*a5 + a0*a4*a5 +
            a1*a2*a3 + a1*a2*a4 + a1*a2*a5 + a1*a3*a4 + a1*a3*a5 + a1*a4*a5 + a2*a3*a4 + a2*a3*a5 + a2*a4*a5 + a3*a4*a5
  let e4 := a0*a1*a2*a3 + a0*a1*a2*a4 + a0*a1*a2*a5 + a0*a1*a3*a4 + a0*a1*a3*a5 + a0*a1*a4*a5 +
            a0*a2*a3*a4 + a0*a2*a3*a5 + a0*a2*a4*a5 + a0*a3*a4*a5 + a1*a2*a3*a4 + a1*a2*a3*a5 +
            a1*a2*a4*a5 + a1*a3*a4*a5 + a2*a3*a4*a5
  let e5 := a0*a1*a2*a3*a4 + a0*a1*a2*a3*a5 + a0*a1*a2*a4*a5 + a0*a1*a3*a4*a5 + a0*a2*a3*a4*a5 + a1*a2*a3*a4*a5
  let e6 := a0*a1*a2*a3*a4*a5
  -- Notice: `2 * iabs e2 ≤ 5 * (a0^2 + ... + a5^2) ≤ 6 * (4 L^2 + 2)` -> `iabs e2 ≤ 3 * (4 L^2 + 2)`!
  have he2 : iabs e2 ≤ 3 * (4 * L * L + 2) := by
    have hpair : ∀ x y : Int, 2 * iabs (x * y) ≤ x * x + y * y := iabs_mul_le_sq_avg
    have htri : iabs e2 ≤
        iabs (a0*a1) + iabs (a0*a2) + iabs (a0*a3) + iabs (a0*a4) + iabs (a0*a5) +
        iabs (a1*a2) + iabs (a1*a3) + iabs (a1*a4) + iabs (a1*a5) + iabs (a2*a3) +
        iabs (a2*a4) + iabs (a2*a5) + iabs (a3*a4) + iabs (a3*a5) + iabs (a4*a5) := by
      have t1 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5) (a4*a5)
      have t2 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4) (a3*a5)
      have t3 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5) (a3*a4)
      have t4 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4) (a2*a5)
      have t5 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3) (a2*a4)
      have t6 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3 + a1*a4 + a1*a5) (a2*a3)
      have t7 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3 + a1*a4) (a1*a5)
      have t8 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2 + a1*a3) (a1*a4)
      have t9 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 + a1*a2) (a1*a3)
      have t10 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5) (a1*a2)
      have t11 := iabs_add (a0*a1 + a0*a2 + a0*a3 + a0*a4) (a0*a5)
      have t12 := iabs_add (a0*a1 + a0*a2 + a0*a3) (a0*a4)
      have t13 := iabs_add (a0*a1 + a0*a2) (a0*a3)
      have t14 := iabs_add (a0*a1) (a0*a2)
      dsimp only [e2]
      omega
    have p01 := hpair a0 a1; have p02 := hpair a0 a2; have p03 := hpair a0 a3; have p04 := hpair a0 a4; have p05 := hpair a0 a5
    have p12 := hpair a1 a2; have p13 := hpair a1 a3; have p14 := hpair a1 a4; have p15 := hpair a1 a5
    have p23 := hpair a2 a3; have p24 := hpair a2 a4; have p25 := hpair a2 a5
    have p34 := hpair a3 a4; have p35 := hpair a3 a5; have p45 := hpair a4 a5
    have hnn_sum : 0 ≤ a0*a0 + a1*a1 + a2*a2 + a3*a3 + a4*a4 + a5*a5 := by
      have := sq_nonneg a0; have := sq_nonneg a1; have := sq_nonneg a2; have := sq_nonneg a3; have := sq_nonneg a4; have := sq_nonneg a5; omega
    omega
  -- Bounds on `e3, e4, e5, e6` from `iabs a_i ≤ 2 * L`!
  let E := 2 * L
  have hE : 0 ≤ E := by omega
  have hprod3 : ∀ x y z : Int, iabs x ≤ E → iabs y ≤ E → iabs z ≤ E → iabs (x * y * z) ≤ powInt E 3 := by
    intro x y z hx hy hz
    rw [iabs_mul, iabs_mul]; simp only [powInt, Int.one_mul]
    exact mul_le_mul_nonneg (Int.mul_nonneg (iabs_nonneg _) (iabs_nonneg _)) (iabs_nonneg _)
      (mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) hx hy) hz
  have hprod4 : ∀ w x y z : Int, iabs w ≤ E → iabs x ≤ E → iabs y ≤ E → iabs z ≤ E → iabs (w * x * y * z) ≤ powInt E 4 := by
    intro w x y z hw hx hy hz
    rw [iabs_mul]; simp only [powInt]
    exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) (hprod3 w x y hw hx hy) hz
  have hprod5 : ∀ v w x y z : Int, iabs v ≤ E → iabs w ≤ E → iabs x ≤ E → iabs y ≤ E → iabs z ≤ E → iabs (v * w * x * y * z) ≤ powInt E 5 := by
    intro v w x y z hv hw hx hy hz
    rw [iabs_mul]; simp only [powInt]
    exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) (hprod4 v w x y hv hw hx hy) hz
  have hprod6 : iabs e6 ≤ powInt E 6 := by
    simp only [e6]; rw [iabs_mul]; simp only [powInt]
    exact mul_le_mul_nonneg (iabs_nonneg _) (iabs_nonneg _) (hprod5 a0 a1 a2 a3 a4 hb0 hb1 hb2 hb3 hb4) hb5
  have hsum_le_mul : ∀ (xs : List Int) (B : Int), (∀ x ∈ xs, iabs x ≤ B) → iabs (xs.foldl (· + ·) 0) ≤ Int.ofNat xs.length * B := by
    intro xs B hall
    -- Use foldl with accumulator
    have hacc : ∀ (acc : Int) (ys : List Int), (∀ y ∈ ys, iabs y ≤ B) →
        iabs (ys.foldl (· + ·) acc) ≤ iabs acc + Int.ofNat ys.length * B := by
      intro acc ys
      induction ys generalizing acc with
      | nil => intro _; simp [List.foldl]
      | cons y ys ihy =>
        intro hy
        simp only [List.foldl, List.length_cons]
        have h1 := ihy (acc + y) (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        have h2 := iabs_add acc y
        have h3 := hy y (List.mem_cons_self ..)
        have h4 : Int.ofNat (ys.length + 1) * B = B + Int.ofNat ys.length * B := by
          have : Int.ofNat (ys.length + 1) = 1 + Int.ofNat ys.length := by rw [ofNat_succ]; omega
          rw [this, Int.add_mul, Int.one_mul]
        rw [h4]; omega
    have h0 := hacc 0 xs hall
    have : iabs 0 = 0 := by decide
    rw [this, Int.zero_add] at h0
    exact h0
  have he3 : iabs e3 ≤ 20 * powInt E 3 := by
    let xs : List Int := [a0*a1*a2, a0*a1*a3, a0*a1*a4, a0*a1*a5, a0*a2*a3, a0*a2*a4, a0*a2*a5, a0*a3*a4, a0*a3*a5, a0*a4*a5,
                          a1*a2*a3, a1*a2*a4, a1*a2*a5, a1*a3*a4, a1*a3*a5, a1*a4*a5, a2*a3*a4, a2*a3*a5, a2*a4*a5, a3*a4*a5]
    have hfold : xs.foldl (· + ·) 0 = e3 := by simp [xs, e3, List.foldl]
    rw [← hfold]
    have h := hsum_le_mul xs (powInt E 3) (by
      intro x hx; simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact hprod3 _ _ _ (by assumption) (by assumption) (by assumption))
    simpa [xs] using h
  have he4 : iabs e4 ≤ 15 * powInt E 4 := by
    let xs : List Int := [a0*a1*a2*a3, a0*a1*a2*a4, a0*a1*a2*a5, a0*a1*a3*a4, a0*a1*a3*a5, a0*a1*a4*a5,
                          a0*a2*a3*a4, a0*a2*a3*a5, a0*a2*a4*a5, a0*a3*a4*a5, a1*a2*a3*a4, a1*a2*a3*a5,
                          a1*a2*a4*a5, a1*a3*a4*a5, a2*a3*a4*a5]
    have hfold : xs.foldl (· + ·) 0 = e4 := by simp [xs, e4, List.foldl]
    rw [← hfold]
    have h := hsum_le_mul xs (powInt E 4) (by
      intro x hx; simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact hprod4 _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption))
    simpa [xs] using h
  have he5 : iabs e5 ≤ 6 * powInt E 5 := by
    let xs : List Int := [a0*a1*a2*a3*a4, a0*a1*a2*a3*a5, a0*a1*a2*a4*a5, a0*a1*a3*a4*a5, a0*a2*a3*a4*a5, a1*a2*a3*a4*a5]
    have hfold : xs.foldl (· + ·) 0 = e5 := by simp [xs, e5, List.foldl]
    rw [← hfold]
    have h := hsum_le_mul xs (powInt E 5) (by
      intro x hx; simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact hprod5 _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
    simpa [xs] using h
  -- Exact Vieta expansion of `(X - a0)(X - a1)(X - a2)(X - a3)(X - a4)(X - a5) - X^6` at `X = L * L`!
  -- Prove Vieta directly using the 6-step recurrence `p_{k+1} = p_k * (X - a_k)`!
  let X := L * L
  have hvieta : prodFin 6 (fun i => X - a i) - powInt L 12 =
      -e1 * powInt L 10 + e2 * powInt L 8 - e3 * powInt L 6 + e4 * powInt L 4 - e5 * powInt L 2 + e6 := by
    have hX2 : powInt L 2 = X := by simp [powInt, X]
    have hX4 : powInt L 4 = X * X := by simp [powInt, X, Int.mul_assoc]
    have hX6 : powInt L 6 = X * X * X := by simp [powInt, X, Int.mul_assoc]
    have hX8 : powInt L 8 = X * X * X * X := by simp [powInt, X, Int.mul_assoc]
    have hX10 : powInt L 10 = X * X * X * X * X := by simp [powInt, X, Int.mul_assoc]
    have hX12 : powInt L 12 = X * X * X * X * X * X := by simp [powInt, X, Int.mul_assoc]
    have hprod_exp : prodFin 6 (fun i => X - a i) = (X - a0) * (X - a1) * (X - a2) * (X - a3) * (X - a4) * (X - a5) := by
      simp only [prodFin, a0, a1, a2, a3, a4, a5, Fin.castSucc_mk, Int.one_mul]; rfl
    rw [hprod_exp, hX2, hX4, hX6, hX8, hX10, hX12]
    -- Expand cleanly via `evalPoly` with `pMul`? Even faster: 6-step product expansion using `grind`?
    -- Wait: let's keep ZERO `Classical.choice` by expanding step by step:
    -- Step 1: `(X - a0)(X - a1) = X^2 - (a0+a1) X + a0 a1`
    -- Step 2..5: direct polynomial identity! Actually, prove via `evalPoly` on `X`:
    let p := pMul (pMul (pMul (pMul (pMul [-a0, 1] [-a1, 1]) [-a2, 1]) [-a3, 1]) [-a4, 1]) [-a5, 1]
    have hp1 : evalPoly p X = (X - a0) * (X - a1) * (X - a2) * (X - a3) * (X - a4) * (X - a5) := by
      simp only [p, evalPoly_mul, evalPoly, Int.mul_zero, Int.add_zero, Int.mul_one]
      have hsub : ∀ c : Int, -c + X = X - c := fun c => by omega
      rw [hsub, hsub, hsub, hsub, hsub, hsub]
    -- Also `evalPoly [e6, -e5, e4, -e3, e2, -e1, 1] X = RHS + X^6`!
    -- Wait: to prove those two polynomials are equal without `grind`, prove by 6 explicit steps:
    have hs1 : (X - a0) * (X - a1) = X * X - (a0 + a1) * X + a0 * a1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_comm X a1, Int.mul_comm a0 X]; omega
    let s1_1 := a0 + a1; let s1_2 := a0 * a1
    let s2_1 := s1_1 + a2; let s2_2 := s1_2 + s1_1 * a2; let s2_3 := s1_2 * a2
    let s3_1 := s2_1 + a3; let s3_2 := s2_2 + s2_1 * a3; let s3_3 := s2_3 + s2_2 * a3; let s3_4 := s2_3 * a3
    let s4_1 := s3_1 + a4; let s4_2 := s3_2 + s3_1 * a4; let s4_3 := s3_3 + s3_2 * a4; let s4_4 := s3_4 + s3_3 * a4; let s4_5 := s3_4 * a4
    have hstep2_gen : ∀ (p1 p2 c : Int), (X * X - p1 * X + p2) * (X - c) =
        X * X * X - (p1 + c) * (X * X) + (p2 + p1 * c) * X - p2 * c := by
      intro p1 p2 c
      rw [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.add_mul]
      rw [Int.mul_assoc p1 X X, Int.mul_right_comm p1 X c, Int.mul_comm c (X * X)]
      omega
    have hstep3_gen : ∀ (p1 p2 p3 c : Int), (X * X * X - p1 * (X * X) + p2 * X - p3) * (X - c) =
        X * X * X * X - (p1 + c) * (X * X * X) + (p2 + p1 * c) * (X * X) - (p3 + p2 * c) * X + p3 * c := by
      intro p1 p2 p3 c
      rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [Int.add_mul, Int.add_mul, Int.add_mul]
      rw [Int.mul_assoc p1 (X * X) X, Int.mul_right_comm p1 (X * X) c, Int.mul_comm c (X * X * X)]
      rw [Int.mul_assoc p2 X X, Int.mul_right_comm p2 X c]
      omega
    have hstep4_gen : ∀ (p1 p2 p3 p4 c : Int), (X * X * X * X - p1 * (X * X * X) + p2 * (X * X) - p3 * X + p4) * (X - c) =
        X * X * X * X * X - (p1 + c) * (X * X * X * X) + (p2 + p1 * c) * (X * X * X) - (p3 + p2 * c) * (X * X) + (p4 + p3 * c) * X - p4 * c := by
      intro p1 p2 p3 p4 c
      rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      rw [Int.mul_assoc p1 (X * X * X) X, Int.mul_right_comm p1 (X * X * X) c, Int.mul_comm c (X * X * X * X)]
      rw [Int.mul_assoc p2 (X * X) X, Int.mul_right_comm p2 (X * X) c]
      rw [Int.mul_assoc p3 X X, Int.mul_right_comm p3 X c]
      omega
    have hstep5_gen : ∀ (p1 p2 p3 p4 p5 c : Int),
        (X * X * X * X * X - p1 * (X * X * X * X) + p2 * (X * X * X) - p3 * (X * X) + p4 * X - p5) * (X - c) =
        X * X * X * X * X * X - (p1 + c) * (X * X * X * X * X) + (p2 + p1 * c) * (X * X * X * X) -
        (p3 + p2 * c) * (X * X * X) + (p4 + p3 * c) * (X * X) - (p5 + p4 * c) * X + p5 * c := by
      intro p1 p2 p3 p4 p5 c
      rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      rw [Int.mul_assoc p1 (X * X * X * X) X, Int.mul_right_comm p1 (X * X * X * X) c, Int.mul_comm c (X * X * X * X * X)]
      rw [Int.mul_assoc p2 (X * X * X) X, Int.mul_right_comm p2 (X * X * X) c]
      rw [Int.mul_assoc p3 (X * X) X, Int.mul_right_comm p3 (X * X) c]
      rw [Int.mul_assoc p4 X X, Int.mul_right_comm p4 X c]
      omega
    have hstep2 : (X * X - s1_1 * X + s1_2) * (X - a2) =
                  X * X * X - s2_1 * (X * X) + s2_2 * X - s2_3 := hstep2_gen s1_1 s1_2 a2
    have hstep3 : (X * X * X - s2_1 * (X * X) + s2_2 * X - s2_3) * (X - a3) =
                  X * X * X * X - s3_1 * (X * X * X) + s3_2 * (X * X) - s3_3 * X + s3_4 := hstep3_gen s2_1 s2_2 s2_3 a3
    have hstep4 : (X * X * X * X - s3_1 * (X * X * X) + s3_2 * (X * X) - s3_3 * X + s3_4) * (X - a4) =
                  X * X * X * X * X - s4_1 * (X * X * X * X) + s4_2 * (X * X * X) - s4_3 * (X * X) + s4_4 * X - s4_5 := hstep4_gen s3_1 s3_2 s3_3 s3_4 a4
    have hstep5 : (X * X * X * X * X - s4_1 * (X * X * X * X) + s4_2 * (X * X * X) - s4_3 * (X * X) + s4_4 * X - s4_5) * (X - a5) =
                  X * X * X * X * X * X - (s4_1 + a5) * (X * X * X * X * X) + (s4_2 + s4_1 * a5) * (X * X * X * X) -
                  (s4_3 + s4_2 * a5) * (X * X * X) + (s4_4 + s4_3 * a5) * (X * X) - (s4_5 + s4_4 * a5) * X + s4_5 * a5 := hstep5_gen s4_1 s4_2 s4_3 s4_4 s4_5 a5
    have he1_eq : s4_1 + a5 = e1 := rfl
    have he2_eq : s4_2 + s4_1 * a5 = e2 := by
      simp only [s4_2, s4_1, s3_2, s3_1, s2_2, s2_1, s1_2, s1_1, e2, Int.add_mul]; omega
    have he3_eq : s4_3 + s4_2 * a5 = e3 := by
      simp only [s4_3, s4_2, s4_1, s3_3, s3_2, s3_1, s2_3, s2_2, s2_1, s1_2, s1_1, e3, Int.add_mul]; omega
    have he4_eq : s4_4 + s4_3 * a5 = e4 := by
      simp only [s4_4, s4_3, s4_2, s4_1, s3_4, s3_3, s3_2, s3_1, s2_3, s2_2, s2_1, s1_2, s1_1, e4, Int.add_mul]; omega
    have he5_eq : s4_5 + s4_4 * a5 = e5 := by
      simp only [s4_5, s4_4, s4_3, s4_2, s4_1, s3_4, s3_3, s3_2, s3_1, s2_3, s2_2, s2_1, s1_2, s1_1, e5, Int.add_mul]; omega
    have he6_eq : s4_5 * a5 = e6 := by
      simp only [s4_5, s3_4, s2_3, s1_2, e6]
    rw [hs1, hstep2, hstep3, hstep4, hstep5, he1_eq, he2_eq, he3_eq, he4_eq, he5_eq, he6_eq]
    rw [Int.neg_mul]; omega
  -- Apply triangle inequality to `hvieta`!
  rw [hvieta]
  have hL0 : 0 ≤ L := by omega
  have hp10 : 0 ≤ powInt L 10 := powInt_nonneg hL0 10
  have hp8 : 0 ≤ powInt L 8 := powInt_nonneg hL0 8
  have hp6 : 0 ≤ powInt L 6 := powInt_nonneg hL0 6
  have hp4 : 0 ≤ powInt L 4 := powInt_nonneg hL0 4
  have hp2 : 0 ≤ powInt L 2 := powInt_nonneg hL0 2
  have h1 : iabs (-e1 * powInt L 10) ≤ 5 * L * powInt L 10 := by
    rw [iabs_mul, iabs_neg, show iabs (powInt L 10) = powInt L 10 by unfold iabs; simp [hp10]]
    exact Int.mul_le_mul_of_nonneg_right htr hp10
  have h2 : iabs (e2 * powInt L 8) ≤ 3 * (4 * L * L + 2) * powInt L 8 := by
    rw [iabs_mul, show iabs (powInt L 8) = powInt L 8 by unfold iabs; simp [hp8]]
    exact Int.mul_le_mul_of_nonneg_right he2 hp8
  have h3 : iabs (e3 * powInt L 6) ≤ 20 * powInt E 3 * powInt L 6 := by
    rw [iabs_mul, show iabs (powInt L 6) = powInt L 6 by unfold iabs; simp [hp6]]
    exact Int.mul_le_mul_of_nonneg_right he3 hp6
  have h4 : iabs (e4 * powInt L 4) ≤ 15 * powInt E 4 * powInt L 4 := by
    rw [iabs_mul, show iabs (powInt L 4) = powInt L 4 by unfold iabs; simp [hp4]]
    exact Int.mul_le_mul_of_nonneg_right he4 hp4
  have h5 : iabs (e5 * powInt L 2) ≤ 6 * powInt E 5 * powInt L 2 := by
    rw [iabs_mul, show iabs (powInt L 2) = powInt L 2 by unfold iabs; simp [hp2]]
    exact Int.mul_le_mul_of_nonneg_right he5 hp2
  have t1 := iabs_add (-e1 * powInt L 10 + e2 * powInt L 8 - e3 * powInt L 6 + e4 * powInt L 4 - e5 * powInt L 2) e6
  have t2 := iabs_sub (-e1 * powInt L 10 + e2 * powInt L 8 - e3 * powInt L 6 + e4 * powInt L 4) (e5 * powInt L 2)
  have t3 := iabs_add (-e1 * powInt L 10 + e2 * powInt L 8 - e3 * powInt L 6) (e4 * powInt L 4)
  have t4 := iabs_sub (-e1 * powInt L 10 + e2 * powInt L 8) (e3 * powInt L 6)
  have t5 := iabs_add (-e1 * powInt L 10) (e2 * powInt L 8)
  dsimp only [E] at h3 h4 h5 hprod6
  omega

/-- Master Determinant Pinning Theorem for `I_6`:
    for `L ≥ 15`, `d * B = U * V` (`d ≠ 0`), `L^2 I_6 = B + L^3 Ptilde + e`, `frobSq e ≤ 4 L^2 + 2`,
    we have the EXACT equality `det 6 (L^2 I_6 - e) = L^12`! -/
theorem i6_det_eq_L12 (L : Int) (hL : L ≥ 15)
    (d : Int) (U : Mat 6 2) (V : Mat 2 6) (B Ptilde e : Mat 6 6)
    (hd : d ≠ 0)
    (hB : ∀ i j, d * B i j = matMul U V i j)
    (hdecomp : ∀ i j, L * L * matId 6 i j = B i j + L * L * L * Ptilde i j + e i j)
    (he : frobSq e ≤ 4 * L * L + 2) :
    det 6 (fun i j => L * L * matId 6 i j - e i j) = powInt L 12 := by
  let M : Mat 6 6 := fun i j => L * L * matId 6 i j - e i j
  have hM_eq : ∀ i j, M i j = B i j + (L * L * L) * Ptilde i j := by
    intro i j; have := hdecomp i j; simp only [M]; omega
  -- 1. Divisibility: `(L^3)^4 = L^12 ∣ det 6 M`!
  have hdvd : powInt L 12 ∣ det 6 M := by
    have h1 : powInt (L * L * L) 4 ∣ det 6 M := by
      rw [det_congr hM_eq]
      exact det_add_rank2_dvd d (L * L * L) hd U V B Ptilde hB
    have hpow : powInt (L * L * L) 4 = powInt L 12 := by
      have hL3 : L * L * L = powInt L 3 := by simp [powInt]
      rw [hL3]
      have hmul : ∀ a b : Nat, powInt (powInt L a) b = powInt L (a * b) := by
        intro a b; induction b with
        | zero => simp [powInt]
        | succ b ih => rw [powInt, ih, Nat.mul_succ, powInt_add]
      exact hmul 3 4
    rw [hpow] at h1; exact h1
  -- 2. Strict bound: `iabs (det 6 M - L^12) < L^12`!
  have hentry : ∀ i j : Fin 6, iabs (e i j) ≤ 2 * L := by
    intro i j
    have hsq := Int.le_trans (frobSq_entry_le e i j) he
    have h1 : iabs (e i j) * iabs (e i j) = e i j * e i j := iabs_sq (e i j)
    if hle : iabs (e i j) ≤ 2 * L then exact hle
    else
    exfalso
    have hge : iabs (e i j) ≥ 2 * L + 1 := by omega
    have hm := mul_le_mul_nonneg (by omega) (by omega) hge hge
    have hexp : (2 * L + 1) * (2 * L + 1) = 4 * L * L + 4 * L + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h4 : 2 * L * (2 * L) = 4 * L * L := by rw [mul4_rearr 2 L 2 L, ← Int.mul_assoc]; rfl
      rw [h4]; omega
    omega
  have hdiag_sum : sumFin 6 (fun i => e i i * e i i) ≤ 4 * L * L + 2 := by
    have h1 := offDiagSqSum_le_frobSq e
    have h2 := offDiagSqSum_nonneg e
    omega
  have hoff_sum : offDiagSqSum 6 e ≤ 4 * L * L + 2 := by
    have h1 := offDiagSqSum_le_frobSq e
    have h2 : 0 ≤ sumFin 6 (fun i => e i i * e i i) := sumFin_nonneg (fun i => sq_nonneg _)
    omega
  have hdiff1 := diagProd6_diff_le L hL (fun i => e i i) hdiag_sum
  have hdiff2 := two_mul_det_sub_diagProd_le 6 L hL e hentry
  have hP4_nn : 0 ≤ permBound 4 4 (L * L + 2 * L) (2 * L) :=
    permBound_nonneg 4 4 (L * L + 2 * L) (2 * L) (by have := Int.mul_nonneg (by omega : 0 ≤ L) (by omega : 0 ≤ L); omega) (by omega)
  have hoff_le : permBound 4 4 (L * L + 2 * L) (2 * L) * offDiagSqSum 6 e ≤
                 permBound 4 4 (L * L + 2 * L) (2 * L) * (4 * L * L + 2) :=
    Int.mul_le_mul_of_nonneg_left hoff_sum hP4_nn
  have htri : iabs (det 6 M - powInt L 12) ≤
      iabs (det 6 M - prodFin 6 (fun i => L * L - e i i)) +
      iabs (prodFin 6 (fun i => L * L - e i i) - powInt L 12) := by
    have heq : det 6 M - powInt L 12 =
        (det 6 M - prodFin 6 (fun i => L * L - e i i)) + (prodFin 6 (fun i => L * L - e i i) - powInt L 12) := by omega
    rw [heq]; exact iabs_add _ _
  -- Check `2 * iabs (det 6 M - L^12) < 2 * L^12` via polynomial positivity at `t = L - 15 ≥ 0`!
  have hpoly : 0 < 2 * powInt L 12 - (
      2 * (5 * L * powInt L 10 + 3 * (4 * L * L + 2) * powInt L 8 +
           20 * powInt (2 * L) 3 * powInt L 6 + 15 * powInt (2 * L) 4 * powInt L 4 +
           6 * powInt (2 * L) 5 * powInt L 2 + powInt (2 * L) 6) +
      (permBound 4 4 (L * L + 2 * L) (2 * L) * (4 * L * L + 2) +
       2 * k3ErrBound 6 (L * L + 2 * L) (2 * L))) := by
    let t : Int := L - 15
    have ht : 0 ≤ t := by omega
    have hLt : evalPoly [15, 1] t = L := by simp [evalPoly, t]; omega
    have h2t : evalPoly [2] t = 2 := by simp [evalPoly]
    let pL : List Int := [15, 1]
    let pL2 := pMul pL pL
    let pS := pAdd (pScale 4 pL2) [2]
    let pD := pAdd pL2 (pScale 2 pL)
    let pE := pScale 2 pL
    let pId := pAdd (pAdd (pAdd (pAdd (pAdd
                  (pMul (pScale 5 pL) (pPow pL 10))
                  (pMul (pScale 3 pS) (pPow pL 8)))
                  (pMul (pScale 20 (pPow pE 3)) (pPow pL 6)))
                  (pMul (pScale 15 (pPow pE 4)) (pPow pL 4)))
                  (pMul (pScale 6 (pPow pE 5)) (pPow pL 2)))
                  (pPow pE 6)
    let pOff := pAdd (pMul (permBoundPoly 4 4 pD pE) pS) (pScale 2 (k3ErrBoundPoly 6 pD pE))
    let pGap := pSub (pScale 2 (pPow pL 12)) (pAdd (pScale 2 pId) pOff)
    have hpos : 0 < evalPoly pGap t := evalPoly_pos pGap t ht (by decide) (by decide)
    simp only [pGap, pOff, pId, pS, pD, pE, pL2, pL, evalPoly_sub, evalPoly_add, evalPoly_scale,
               evalPoly_mul, evalPoly_pow, evalPoly_permBoundPoly, evalPoly_k3ErrBoundPoly, hLt, h2t] at hpos
    have hS_eq : 4 * (L * L) + 2 = 4 * L * L + 2 := by rw [Int.mul_assoc]
    rw [hS_eq] at hpos
    exact hpos
  have hdiff2' : 2 * iabs (det 6 M - prodFin 6 (fun i => L * L - e i i)) ≤
      permBound 4 4 (L * L + 2 * L) (2 * L) * offDiagSqSum 6 e +
      2 * k3ErrBound 6 (L * L + 2 * L) (2 * L) := hdiff2
  have hlt : iabs (det 6 M - powInt L 12) < powInt L 12 := by omega
  -- Combine `powInt L 12 ∣ det 6 M` and `iabs (det 6 M - L^12) < L^12` => `det 6 M = L^12`!
  rcases hdvd with ⟨k, hk⟩
  have hL12_pos : 0 < powInt L 12 := powInt_pos (by omega) 12
  have hbounds := (iabs_le_iff (det 6 M - powInt L 12) (powInt L 12 - 1)).mp (by omega)
  have hk_eq : k = 1 := by
    by_cases h1 : k ≤ 0
    · have : powInt L 12 * k ≤ 0 := by
        have : 0 ≤ powInt L 12 * (-k) := Int.mul_nonneg (Int.le_of_lt hL12_pos) (by omega)
        rw [Int.mul_neg] at this; omega
      omega
    · by_cases h2 : k ≥ 2
      · have : powInt L 12 * 2 ≤ powInt L 12 * k := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hL12_pos)
        omega
      · omega
  rw [hk, hk_eq, Int.mul_one]

end Pilot3
