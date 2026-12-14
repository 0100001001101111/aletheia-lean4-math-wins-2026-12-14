import Spec

open AletheiaSpec

namespace Pilot5Core

/-! ### Constructive zero-axiom Int, Nat & Fin 4 helpers -/

theorem fin4_elim {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, h⟩ => False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right h))

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg _

theorem sq_eq_zero_iff (x : Int) : x * x = 0 → x = 0 := by
  intro h
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      have hpos : (m + 1) * (m + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.succ_ne_zero m)
      exact False.elim (hpos (Int.ofNat.inj h))
  | negSucc n =>
    have h1 : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h1] at h
    have hpos : (n + 1) * (n + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero n) (Nat.succ_ne_zero n)
    exact False.elim (hpos (Int.ofNat.inj h))

theorem sum3_sq_eq_zero {a b c : Int} (h : a * a + b * b + c * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : 0 ≤ a * a := sq_nonneg a
  have hb : 0 ≤ b * b := sq_nonneg b
  have hc : 0 ≤ c * c := sq_nonneg c
  have hab : 0 ≤ a * a + b * b := Int.add_nonneg ha hb
  have hc0 : c * c = 0 := Int.le_antisymm (by
    have h2 := Int.add_le_add_right hab (c * c)
    rw [Int.zero_add, h] at h2
    exact h2) hc
  have hab0 : a * a + b * b = 0 := by
    rw [hc0, Int.add_zero] at h
    exact h
  have hb0 : b * b = 0 := Int.le_antisymm (by
    have h2 := Int.add_le_add_right ha (b * b)
    rw [Int.zero_add, hab0] at h2
    exact h2) hb
  have ha0 : a * a = 0 := by
    rw [hb0, Int.add_zero] at hab0
    exact hab0
  exact ⟨sq_eq_zero_iff a ha0, sq_eq_zero_iff b hb0, sq_eq_zero_iff c hc0⟩

theorem natAbs_sq_eq (x : Int) : Int.ofNat (x.natAbs * x.natAbs) = x * x := by
  cases x with
  | ofNat n => rfl
  | negSucc n => rfl

theorem sqNorm_eq_ofNat_sqNormNat (v : Vec4) :
    sqNorm v = Int.ofNat (sqNormNat v) := by
  unfold sqNorm dot sqNormNat
  rw [← natAbs_sq_eq v.x0, ← natAbs_sq_eq v.x1, ← natAbs_sq_eq v.x2, ← natAbs_sq_eq v.x3]
  rfl

/-! ### Theorem 1: Unrestricted Born-Rule Uniqueness (ZERO axioms `[]`!) -/

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_recurrence_alg (n : Nat) :
    (n + 2) * (n + 2) + n * n = 2 * ((n + 1) * (n + 1)) + 2 := by
  have h1 : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
    rw [nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm n 2]
    have h22 : (2 : Nat) * 2 = 4 := rfl
    rw [h22]
    have h4n : 2 * n + 2 * n = 4 * n := (nat_add_mul 2 2 n).symm
    rw [← Nat.add_assoc (n * n + 2 * n) (2 * n) 4, Nat.add_assoc (n * n) (2 * n) (2 * n), h4n]
  have h2 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    rw [nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have h2n : n + n = 2 * n := (Nat.two_mul n).symm
    rw [← Nat.add_assoc (n * n + n) n 1, Nat.add_assoc (n * n) n n, h2n]
  rw [h1, h2, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.two_mul (n * n)]
  have h22n : 2 * (2 * n) = 4 * n := by rw [← nat_mul_assoc]
  rw [h22n]
  have h4 : (4 : Nat) = 2 + 2 := rfl
  rw [h4]
  calc
    n * n + 4 * n + (2 + 2) + n * n
      = (n * n + 4 * n) + ((2 + 2) + n * n) := Nat.add_assoc _ _ _
    _ = (n * n + 4 * n) + (n * n + (2 + 2)) := by rw [Nat.add_comm (2 + 2) (n * n)]
    _ = (n * n + 4 * n + n * n) + (2 + 2) := (Nat.add_assoc _ _ _).symm
    _ = (n * n + (4 * n + n * n)) + (2 + 2) := by rw [Nat.add_assoc (n * n) (4 * n) (n * n)]
    _ = (n * n + (n * n + 4 * n)) + (2 + 2) := by rw [Nat.add_comm (4 * n) (n * n)]
    _ = (n * n + n * n + 4 * n) + (2 + 2) := by rw [← Nat.add_assoc (n * n) (n * n) (4 * n)]
    _ = n * n + n * n + 4 * n + 2 + 2 := (Nat.add_assoc _ 2 2).symm

theorem born_recurrence_nat (f : Nat → Nat) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (step : ∀ n, f (n + 2) + f n = 2 * f (n + 1) + 2) :
    ∀ n, f n = n * n := by
  have pair : ∀ n, f n = n * n ∧ f (n + 1) = (n + 1) * (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := step n
      rw [ih.1, ih.2] at h
      exact nat_add_right_cancel (h.trans (nat_recurrence_alg n).symm)
  exact fun n => (pair n).1

theorem born_unrestricted_nat (f : Nat → Nat) (p q t : Nat) (overlap : 0 < p + q)
    (pos : 0 < f 2) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (plus : p * f 2 = 2 * (p + q)) (minus : q * f 2 = 2 * (p + q))
    (free : p = q → ∀ n, p * (f (n + 2) + f n) + t * (f (n + 1) + 1) =
                          (2 * p + t) * (f (n + 1) + 1)) :
    p = q ∧ f 2 = 4 ∧ ∀ n, f n = n * n := by
  have eq : p = q := Nat.eq_of_mul_eq_mul_right pos (plus.trans minus.symm)
  have hp : 0 < p := by
    cases p with
    | zero =>
      rw [← eq] at overlap
      exact False.elim (Nat.lt_irrefl 0 overlap)
    | succ k => exact Nat.succ_pos k
  have sq := born_recurrence_nat f h0 h1 (by
    intro n
    have h := free eq n
    rw [nat_add_mul] at h
    have hc := nat_add_right_cancel h
    rw [Nat.mul_comm 2 p, nat_mul_assoc] at hc
    have hh := Nat.eq_of_mul_eq_mul_left hp hc
    rw [Nat.mul_add, Nat.mul_one] at hh
    exact hh)
  exact ⟨eq, sq 2, sq⟩

theorem born_recurrence_weights {A : Type} (add : A → A → A) (nat : Nat → A)
    (mapadd : ∀ i j, add (nat i) (nat j) = nat (i + j))
    (cancel : ∀ a b c, add a c = add b c → a = b) (f : Nat → A)
    (h0 : f 0 = nat 0) (h1 : f 1 = nat 1)
    (step : ∀ n, add (f (n + 2)) (f n) =
        add (add (f (n + 1)) (f (n + 1))) (nat 2)) :
    ∀ n, f n = nat (n * n) := by
  have pair : ∀ n, f n = nat (n * n) ∧ f (n + 1) = nat ((n + 1) * (n + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change f (n + 2) = nat ((n + 2) * (n + 2))
      apply cancel _ _ (f n)
      rw [step n, ih.2, ih.1, mapadd, mapadd, mapadd]
      apply congrArg nat
      have h2 : (n + 1) * (n + 1) + (n + 1) * (n + 1) = 2 * ((n + 1) * (n + 1)) :=
        (Nat.two_mul _).symm
      rw [h2]
      exact (nat_recurrence_alg n).symm
  exact fun n => (pair n).1

theorem unrestricted_born_uniqueness : UnrestrictedBornUniquenessProp :=
  ⟨born_unrestricted_nat, fun add nat mapadd cancel f h0 h1 step =>
    born_recurrence_weights add nat mapadd cancel f h0 h1 step⟩

/-! ### Prime-stripping & Born Weight Identity (zero axioms) -/

theorem ite_false_eq {α : Type} (a b : α) : (if (false = true) then a else b) = b := rfl
theorem ite_true_eq {α : Type} (a b : α) : (if (true = true) then a else b) = a := rfl

theorem stripPrimeAux_spec (p : Nat) (hp : 2 ≤ p) :
    ∀ (fuel n : Nat), 0 < n → n ≤ fuel →
      let res := stripPrimeAux p fuel n
      n = p ^ res.1 * res.2 ∧ 0 < res.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hpos hle
    exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos hle))
  | succ f ih =>
    intro n hpos hle
    unfold stripPrimeAux
    cases hmod : (n % p == 0) with
    | false =>
      rw [ite_false_eq]
      dsimp only
      rw [Nat.pow_zero, Nat.one_mul]
      exact ⟨rfl, hpos⟩
    | true =>
      rw [ite_true_eq]
      dsimp only
      have hmod0 : n % p = 0 := beq_iff_eq.mp hmod
      have hdiv_mul : p * (n / p) = n := by
        have hdm := Nat.div_add_mod n p
        rw [hmod0, Nat.add_zero] at hdm
        exact hdm
      have hq_pos : 0 < n / p := by
        cases hq : n / p with
        | zero =>
          rw [hq, Nat.mul_zero] at hdiv_mul
          rw [← hdiv_mul] at hpos
          exact False.elim (Nat.lt_irrefl 0 hpos)
        | succ m => exact Nat.succ_pos m
      have hq_lt : n / p < n := Nat.div_lt_self hpos (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp)
      have hq_le : n / p ≤ f := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hq_lt hle)
      have hrec := ih (n / p) hq_pos hq_le
      dsimp only at hrec
      refine ⟨?_, hrec.2⟩
      rw [Nat.pow_succ, Nat.mul_comm (p ^ _) p, Nat.mul_assoc, ← hrec.1, hdiv_mul]

theorem stripPrime_spec (p : Nat) (hp : 2 ≤ p) (n : Nat) (hn : 0 < n) :
    let res := stripPrime p n
    n = p ^ res.1 * res.2 ∧ 0 < res.2 := by
  unfold stripPrime
  have hne : (n == 0) = false := by
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl 0 hn)
    | succ _ => rfl
  rw [hne, ite_false_eq]
  exact stripPrimeAux_spec p hp n n hn (Nat.le_refl n)

theorem mul_sq_distrib (x y : Nat) : (x * y) * (x * y) = (x * x) * (y * y) := by
  ac_rfl

theorem pow_two_mul_eq_sq (p k : Nat) : p ^ (2 * k) = p ^ k * p ^ k := by
  rw [Nat.two_mul, Nat.pow_add]

theorem prod5_sq (a2 a3 a5 a7 r4 : Nat) :
    a2 * a2 * (a3 * a3) * (a5 * a5) * (a7 * a7) * (r4 * r4) =
    (a2 * (a3 * (a5 * (a7 * r4)))) * (a2 * (a3 * (a5 * (a7 * r4)))) := by
  calc
    a2 * a2 * (a3 * a3) * (a5 * a5) * (a7 * a7) * (r4 * r4)
      = (a2 * a2) * ((a3 * a3) * ((a5 * a5) * ((a7 * a7) * (r4 * r4)))) := by ac_rfl
    _ = (a2 * (a3 * (a5 * (a7 * r4)))) * (a2 * (a3 * (a5 * (a7 * r4)))) := by
          rw [← mul_sq_distrib, ← mul_sq_distrib, ← mul_sq_distrib, ← mul_sq_distrib]

theorem lawWeightNat_born (a : Nat) : lawWeightNat bornLaw a = a * a := by
  cases a with
  | zero => rfl
  | succ m =>
    let n := m + 1
    have hn : 0 < n := Nat.succ_pos m
    have h2 := stripPrime_spec 2 (by decide) n hn
    have h3 := stripPrime_spec 3 (by decide) (stripPrime 2 n).2 h2.2
    have h5 := stripPrime_spec 5 (by decide) (stripPrime 3 (stripPrime 2 n).2).2 h3.2
    have h7 := stripPrime_spec 7 (by decide) (stripPrime 5 (stripPrime 3 (stripPrime 2 n).2).2).2 h5.2
    change lawWeightNat bornLaw n = n * n
    unfold lawWeightNat bornLaw
    have hne : (n == 0) = false := rfl
    rw [hne, ite_false_eq]
    dsimp only
    rw [pow_two_mul_eq_sq 2, pow_two_mul_eq_sq 3, pow_two_mul_eq_sq 5, pow_two_mul_eq_sq 7]
    rw [prod5_sq]
    have ha : 2 ^ (stripPrime 2 n).1 *
        (3 ^ (stripPrime 3 (stripPrime 2 n).2).1 *
        (5 ^ (stripPrime 5 (stripPrime 3 (stripPrime 2 n).2).2).1 *
        (7 ^ (stripPrime 7 (stripPrime 5 (stripPrime 3 (stripPrime 2 n).2).2).2).1 *
         (stripPrime 7 (stripPrime 5 (stripPrime 3 (stripPrime 2 n).2).2).2).2))) = n := by
      rw [← h7.1, ← h5.1, ← h3.1, ← h2.1]
    rw [ha]

theorem vecMass_born_eq_sqNormNat (v : Vec4) :
    vecMass bornLaw v = sqNormNat v := by
  unfold vecMass lawWeight sqNormNat
  rw [lawWeightNat_born, lawWeightNat_born, lawWeightNat_born, lawWeightNat_born]

/-! ### 4x4 Matrix Algebra: Adjoint, Composition, and Orthogonality (zero axioms) -/

theorem int_dot_rearrange
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : Int)
    (v0 v1 v2 v3 w0 w1 w2 w3 : Int) :
    (a0 * v0 + a1 * v1 + a2 * v2 + a3 * v3) * w0 +
    (b0 * v0 + b1 * v1 + b2 * v2 + b3 * v3) * w1 +
    (c0 * v0 + c1 * v1 + c2 * v2 + c3 * v3) * w2 +
    (d0 * v0 + d1 * v1 + d2 * v2 + d3 * v3) * w3
    =
    v0 * (a0 * w0 + b0 * w1 + c0 * w2 + d0 * w3) +
    v1 * (a1 * w0 + b1 * w1 + c1 * w2 + d1 * w3) +
    v2 * (a2 * w0 + b2 * w1 + c2 * w2 + d2 * w3) +
    v3 * (a3 * w0 + b3 * w1 + c3 * w2 + d3 * w3) := by
  simp only [Int.add_mul, Int.mul_add]
  have swap (p q r : Int) : p * q * r = q * (p * r) := by ac_rfl
  rw [swap a0 v0 w0, swap a1 v1 w0, swap a2 v2 w0, swap a3 v3 w0]
  rw [swap b0 v0 w1, swap b1 v1 w1, swap b2 v2 w1, swap b3 v3 w1]
  rw [swap c0 v0 w2, swap c1 v1 w2, swap c2 v2 w2, swap c3 v3 w2]
  rw [swap d0 v0 w3, swap d1 v1 w3, swap d2 v2 w3, swap d3 v3 w3]
  ac_rfl

theorem dot_matVec_eq_dot_transpose (M : Mat4) (v w : Vec4) :
    dot (matVec M v) w = dot v (matVec (transpose M) w) := by
  unfold dot matVec transpose
  exact int_dot_rearrange
    M.r0.x0 M.r0.x1 M.r0.x2 M.r0.x3
    M.r1.x0 M.r1.x1 M.r1.x2 M.r1.x3
    M.r2.x0 M.r2.x1 M.r2.x2 M.r2.x3
    M.r3.x0 M.r3.x1 M.r3.x2 M.r3.x3
    v.x0 v.x1 v.x2 v.x3 w.x0 w.x1 w.x2 w.x3

theorem dot_comm (u v : Vec4) : dot u v = dot v u := by
  unfold dot
  rw [Int.mul_comm u.x0 v.x0, Int.mul_comm u.x1 v.x1, Int.mul_comm u.x2 v.x2, Int.mul_comm u.x3 v.x3]

theorem dot_row_matVec (a : Vec4) (B : Mat4) (v : Vec4) :
    dot a (matVec B v) =
    dot ⟨dot a (transpose B).r0, dot a (transpose B).r1,
         dot a (transpose B).r2, dot a (transpose B).r3⟩ v := by
  rw [dot_comm a (matVec B v), dot_matVec_eq_dot_transpose B v a, dot_comm v]
  unfold matVec
  rw [dot_comm (transpose B).r0 a, dot_comm (transpose B).r1 a,
      dot_comm (transpose B).r2 a, dot_comm (transpose B).r3 a]

theorem matVec_matMul (A B : Mat4) (v : Vec4) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  unfold matVec matMul
  dsimp only
  rw [← dot_row_matVec A.r0 B v, ← dot_row_matVec A.r1 B v,
      ← dot_row_matVec A.r2 B v, ← dot_row_matVec A.r3 B v]
  rfl

theorem matVec_scaleId (k : Int) (v : Vec4) :
    matVec (scaleId k) v = ⟨k * v.x0, k * v.x1, k * v.x2, k * v.x3⟩ := by
  unfold matVec scaleId dot
  simp only [Int.zero_mul, Int.add_zero, Int.zero_add]

theorem sqNorm_of_gramId (M : Mat4) (k : Int) (h : matMul (transpose M) M = scaleId k) (v : Vec4) :
    sqNorm (matVec M v) = k * sqNorm v := by
  unfold sqNorm
  rw [dot_matVec_eq_dot_transpose M v (matVec M v), ← matVec_matMul (transpose M) M v, h,
      matVec_scaleId]
  unfold dot
  simp only [Int.mul_add]
  have sc (a : Int) : a * (k * a) = k * (a * a) := by ac_rfl
  rw [sc v.x0, sc v.x1, sc v.x2, sc v.x3]

theorem bothGram_sqNorm (M : Mat4) (k : Int) (h : BothGramId M k) (v : Vec4) :
    sqNorm (matVec M v) = k * sqNorm v ∧ sqNorm (matVec (transpose M) v) = k * sqNorm v := by
  refine ⟨sqNorm_of_gramId M k h.1 v, ?_⟩
  have ht : transpose (transpose M) = M := rfl
  have h2 : matMul (transpose (transpose M)) (transpose M) = scaleId k := by
    rw [ht]
    exact h.2
  exact sqNorm_of_gramId (transpose M) k h2 v

theorem matVec_e0 (G : Mat4) : matVec G e0 = (transpose G).r0 := by
  unfold matVec e0 transpose dot
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero]

theorem matVec_e1 (G : Mat4) : matVec G e1 = (transpose G).r1 := by
  unfold matVec e1 transpose dot
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

theorem matVec_e2 (G : Mat4) : matVec G e2 = (transpose G).r2 := by
  unfold matVec e2 transpose dot
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

theorem matVec_e3 (G : Mat4) : matVec G e3 = (transpose G).r3 := by
  unfold matVec e3 transpose dot
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

theorem col_sqNorm_from_diag (c0 c1 c2 c3 k : Int) (hd : c0 = k)
    (hsq : c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 = k * k) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  rw [hd] at hsq
  have h1 : k * k + (c1 * c1 + c2 * c2 + c3 * c3) = k * k + 0 := by
    rw [Int.add_zero]
    have ha : k * k + (c1 * c1 + c2 * c2 + c3 * c3) = k * k + c1 * c1 + c2 * c2 + c3 * c3 := by ac_rfl
    rw [ha]
    exact hsq
  have h2 : c1 * c1 + c2 * c2 + c3 * c3 = 0 := Int.add_left_cancel h1
  exact sum3_sq_eq_zero h2

theorem born_flag_conservation_iff_orthogonal : BornFlagConservationIffOrthogonalProp := by
  refine ⟨lawWeightNat_born, ?_, bothGram_sqNorm⟩
  intro M k _hk h0 h1 h2 h3 _hr0
  constructor
  · intro hflags
    have hg0 : sqNorm (matVec (matMul (transpose M) M) e0) = k * k := by
      rw [matVec_matMul]; exact hflags ⟨0, by decide⟩
    have hg1 : sqNorm (matVec (matMul (transpose M) M) e1) = k * k := by
      rw [matVec_matMul]; exact hflags ⟨1, by decide⟩
    have hg2 : sqNorm (matVec (matMul (transpose M) M) e2) = k * k := by
      rw [matVec_matMul]; exact hflags ⟨2, by decide⟩
    have hg3 : sqNorm (matVec (matMul (transpose M) M) e3) = k * k := by
      rw [matVec_matMul]; exact hflags ⟨3, by decide⟩
    rw [matVec_e0] at hg0
    rw [matVec_e1] at hg1
    rw [matVec_e2] at hg2
    rw [matVec_e3] at hg3
    have hd0 : (matMul (transpose M) M).r0.x0 = k := by
      change dot (transpose M).r0 (transpose M).r0 = k
      rw [← matVec_e0 M]; exact h0
    have hd1 : (matMul (transpose M) M).r1.x1 = k := by
      change dot (transpose M).r1 (transpose M).r1 = k
      rw [← matVec_e1 M]; exact h1
    have hd2 : (matMul (transpose M) M).r2.x2 = k := by
      change dot (transpose M).r2 (transpose M).r2 = k
      rw [← matVec_e2 M]; exact h2
    have hd3 : (matMul (transpose M) M).r3.x3 = k := by
      change dot (transpose M).r3 (transpose M).r3 = k
      rw [← matVec_e3 M]; exact h3
    generalize matMul (transpose M) M = G at hg0 hg1 hg2 hg3 hd0 hd1 hd2 hd3 ⊢
    cases G with
    | mk r0 r1 r2 r3 =>
      cases r0 with | mk a0 a1 a2 a3 =>
      cases r1 with | mk b0 b1 b2 b3 =>
      cases r2 with | mk d0 d1 d2 d3 =>
      cases r3 with | mk f0 f1 f2 f3 =>
      unfold sqNorm dot transpose at hg0 hg1 hg2 hg3
      dsimp only at hg0 hg1 hg2 hg3 hd0 hd1 hd2 hd3
      have c0z := col_sqNorm_from_diag a0 b0 d0 f0 k hd0 hg0
      have hg1' : b1 * b1 + a1 * a1 + d1 * d1 + f1 * f1 = k * k := by
        have r : b1 * b1 + a1 * a1 + d1 * d1 + f1 * f1 = a1 * a1 + b1 * b1 + d1 * d1 + f1 * f1 := by ac_rfl
        rw [r]; exact hg1
      have c1z := col_sqNorm_from_diag b1 a1 d1 f1 k hd1 hg1'
      have hg2' : d2 * d2 + a2 * a2 + b2 * b2 + f2 * f2 = k * k := by
        have r : d2 * d2 + a2 * a2 + b2 * b2 + f2 * f2 = a2 * a2 + b2 * b2 + d2 * d2 + f2 * f2 := by ac_rfl
        rw [r]; exact hg2
      have c2z := col_sqNorm_from_diag d2 a2 b2 f2 k hd2 hg2'
      have hg3' : f3 * f3 + a3 * a3 + b3 * b3 + d3 * d3 = k * k := by
        have r : f3 * f3 + a3 * a3 + b3 * b3 + d3 * d3 = a3 * a3 + b3 * b3 + d3 * d3 + f3 * f3 := by ac_rfl
        rw [r]; exact hg3
      have c3z := col_sqNorm_from_diag f3 a3 b3 d3 k hd3 hg3'
      rw [hd0, hd1, hd2, hd3,
          c0z.1, c0z.2.1, c0z.2.2,
          c1z.1, c1z.2.1, c1z.2.2,
          c2z.1, c2z.2.1, c2z.2.2,
          c3z.1, c3z.2.1, c3z.2.2]
      rfl
  · intro hgram j
    have hgj : matVec (transpose M) (matVec M (basisVec j)) = matVec (scaleId k) (basisVec j) := by
      rw [← matVec_matMul, hgram]
    rw [hgj, matVec_scaleId]
    induction j using fin4_elim with
    | h0 => unfold basisVec e0 sqNorm dot; simp only [Int.mul_one, Int.mul_zero, Int.add_zero]
    | h1 => unfold basisVec e1 sqNorm dot; simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
    | h2 => unfold basisVec e2 sqNorm dot; simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
    | h3 => unfold basisVec e3 sqNorm dot; simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

/-! ### Theorem 3: Signed Permutations & Non-Mixing k=1 Total Blindness (zero axioms) -/

theorem natAbs_signOfBool (b : Bool) (x : Int) : (signOfBool b x).natAbs = x.natAbs := by
  cases b with
  | false => rfl
  | true => exact Int.natAbs_neg x

theorem sum4_perm_fin4 (g : Fin 4 → Nat) (p0 p1 p2 p3 : Fin 4) :
    ((p0 != p1) && (p0 != p2) && (p0 != p3) &&
     (p1 != p2) && (p1 != p3) && (p2 != p3)) = true →
    g p0 + g p1 + g p2 + g p3 = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ := by
  induction p0 using fin4_elim <;>
  induction p1 using fin4_elim <;>
  induction p2 using fin4_elim <;>
  induction p3 using fin4_elim <;>
  (intro hvalid; first | ac_rfl | cases hvalid)

theorem sum4_applySignedPerm (f : Nat → Nat) (sp : SignedPerm) (hsp : sp.isValid = true) (v : Vec4) :
    let u := applySignedPerm sp v
    f u.x0.natAbs + f u.x1.natAbs + f u.x2.natAbs + f u.x3.natAbs =
    f v.x0.natAbs + f v.x1.natAbs + f v.x2.natAbs + f v.x3.natAbs := by
  dsimp only [applySignedPerm]
  rw [natAbs_signOfBool, natAbs_signOfBool, natAbs_signOfBool, natAbs_signOfBool]
  exact sum4_perm_fin4 (fun i => f (v.get i).natAbs) sp.p0 sp.p1 sp.p2 sp.p3 hsp

theorem vecMass_applySignedPerm (L : DetectorLaw) (sp : SignedPerm) (hsp : sp.isValid = true) (v : Vec4) :
    vecMass L (applySignedPerm sp v) = vecMass L v :=
  sum4_applySignedPerm (lawWeightNat L) sp hsp v

theorem sqNormNat_applySignedPerm (sp : SignedPerm) (hsp : sp.isValid = true) (v : Vec4) :
    sqNormNat (applySignedPerm sp v) = sqNormNat v :=
  sum4_applySignedPerm (fun n => n * n) sp hsp v

theorem dot_rowVec (idx : Fin 4) (neg : Bool) (v : Vec4) :
    dot (SignedPerm.rowVec idx neg) v = signOfBool neg (v.get idx) := by
  cases neg with
  | false =>
    induction idx using fin4_elim with
    | h0 => unfold SignedPerm.rowVec dot signOfBool Vec4.get; rw [ite_false_eq, ite_false_eq]; simp only [Int.one_mul, Int.zero_mul, Int.add_zero]
    | h1 => unfold SignedPerm.rowVec dot signOfBool Vec4.get; rw [ite_false_eq, ite_false_eq]; simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
    | h2 => unfold SignedPerm.rowVec dot signOfBool Vec4.get; rw [ite_false_eq, ite_false_eq]; simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
    | h3 => unfold SignedPerm.rowVec dot signOfBool Vec4.get; rw [ite_false_eq, ite_false_eq]; simp only [Int.one_mul, Int.zero_mul, Int.zero_add]
  | true =>
    induction idx using fin4_elim with
    | h0 => unfold SignedPerm.rowVec dot signOfBool Vec4.get; rw [ite_true_eq, ite_true_eq]; simp only [Int.neg_mul, Int.one_mul, Int.zero_mul, Int.add_zero]
    | h1 => unfold SignedPerm.rowVec dot signOfBool Vec4.get; rw [ite_true_eq, ite_true_eq]; simp only [Int.neg_mul, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
    | h2 => unfold SignedPerm.rowVec dot signOfBool Vec4.get; rw [ite_true_eq, ite_true_eq]; simp only [Int.neg_mul, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
    | h3 => unfold SignedPerm.rowVec dot signOfBool Vec4.get; rw [ite_true_eq, ite_true_eq]; simp only [Int.neg_mul, Int.one_mul, Int.zero_mul, Int.zero_add]

theorem matVec_signedPerm_toMat (sp : SignedPerm) (v : Vec4) :
    matVec sp.toMat v = applySignedPerm sp v := by
  unfold matVec SignedPerm.toMat applySignedPerm
  rw [dot_rowVec, dot_rowVec, dot_rowVec, dot_rowVec]

theorem lawWeightNat_one (L : DetectorLaw) : lawWeightNat L 1 = 1 := by
  unfold lawWeightNat stripPrime stripPrimeAux
  rfl

theorem vecMass_e0 (L : DetectorLaw) : vecMass L e0 = 1 := by
  unfold vecMass lawWeight e0
  change lawWeightNat L 1 + lawWeightNat L 0 + lawWeightNat L 0 + lawWeightNat L 0 = 1
  rw [lawWeightNat_one]
  rfl

theorem nonmixing_k1_total_blindness : NonmixingK1TotalBlindnessProp := by
  constructor
  · intro sp L v hsp
    have hm := vecMass_applySignedPerm L sp hsp v
    have hre0 : vecMass L (applySignedPerm sp e0) = 1 := by
      rw [vecMass_applySignedPerm L sp hsp e0, vecMass_e0]
    refine ⟨hm, hre0, ?_⟩
    unfold FlagConserved
    rw [matVec_signedPerm_toMat, matVec_signedPerm_toMat, hm, hre0, Nat.mul_one]
  · intro L v
    let sp890 : SignedPerm := ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩,
                               false, false, false, false⟩
    have hmat : sp890.toMat = M_890 := rfl
    have htr : transpose M_890 = M_890 := rfl
    have hsp : sp890.isValid = true := rfl
    have hflag : FlagConserved M_890 L v := by
      unfold FlagConserved
      rw [← hmat, matVec_signedPerm_toMat, matVec_signedPerm_toMat,
          vecMass_applySignedPerm L sp890 hsp v, vecMass_applySignedPerm L sp890 hsp e0,
          vecMass_e0, Nat.mul_one]
    exact ⟨hflag, by rw [htr]; exact hflag⟩

end Pilot5Core

theorem warmup_born_smoke :
    AletheiaSpec.lawWeightNat AletheiaSpec.bornLaw 0 = 0 ∧
    AletheiaSpec.lawWeightNat AletheiaSpec.bornLaw 1 = 1 ∧
    AletheiaSpec.lawWeightNat AletheiaSpec.bornLaw 2 = 4 ∧
    AletheiaSpec.lawWeightNat AletheiaSpec.bornLaw 3 = 9 ∧
    AletheiaSpec.sqNorm AletheiaSpec.e0 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem born_flag_conservation_iff_orthogonal : AletheiaSpec.BornFlagConservationIffOrthogonalProp :=
  Pilot5Core.born_flag_conservation_iff_orthogonal

theorem nonmixing_k1_total_blindness : AletheiaSpec.NonmixingK1TotalBlindnessProp :=
  Pilot5Core.nonmixing_k1_total_blindness
