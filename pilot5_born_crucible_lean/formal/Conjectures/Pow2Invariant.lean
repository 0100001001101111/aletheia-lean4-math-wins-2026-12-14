import Spec
import Conjectures.Core

open AletheiaSpec
open Pilot5Core

namespace Pilot5Pow2

/-! ### Part A: Four Squares Modulo 8 Descent & Power-of-Two Entry Classification -/

theorem sq_mod8_cases (n : Nat) :
    (n % 2 = 0 ∧ ((n * n) % 8 = 0 ∨ (n * n) % 8 = 4)) ∨
    (n % 2 = 1 ∧ (n * n) % 8 = 1) := by
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  generalize n / 4 = q at hdiv
  generalize n % 4 = r at hdiv hlt
  have h16 : (4 * q) * (4 * q) = 8 * (2 * (q * q)) := by
    calc (4 * q) * (4 * q) = (4 * 4) * (q * q) := by ac_rfl
      _ = (8 * 2) * (q * q) := rfl
      _ = 8 * (2 * (q * q)) := Nat.mul_assoc 8 2 (q * q)
  match r with
  | 0 =>
    left
    rw [← hdiv, Nat.add_zero]
    refine ⟨by omega, Or.inl ?_⟩
    rw [h16]
    omega
  | 1 =>
    right
    rw [← hdiv]
    constructor
    · omega
    · have hexp : (4 * q + 1) * (4 * q + 1) = 8 * (2 * (q * q) + q) + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        rw [h16]
        omega
      rw [hexp]
      omega
  | 2 =>
    left
    rw [← hdiv]
    constructor
    · omega
    · right
      have hexp : (4 * q + 2) * (4 * q + 2) = 8 * (2 * (q * q) + 2 * q) + 4 := by
        simp only [Nat.add_mul, Nat.mul_add]
        rw [h16]
        omega
      rw [hexp]
      omega
  | 3 =>
    right
    rw [← hdiv]
    constructor
    · omega
    · have hexp : (4 * q + 3) * (4 * q + 3) = 8 * (2 * (q * q) + 3 * q + 1) + 1 := by
        simp only [Nat.add_mul, Nat.mul_add]
        rw [h16]
        omega
      rw [hexp]
      omega
  | r + 4 =>
    exact False.elim (by omega)

theorem four_squares_mod8_all_even (a b c d : Nat)
    (h : (a * a + b * b + c * c + d * d) % 8 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  have ha := sq_mod8_cases a
  have hb := sq_mod8_cases b
  have hc := sq_mod8_cases c
  have hd := sq_mod8_cases d
  have hsum : (a * a % 8 + b * b % 8 + c * c % 8 + d * d % 8) % 8 = 0 := by omega
  rcases ha with ⟨ha0, ha8⟩ | ⟨_, ha8⟩ <;>
  rcases hb with ⟨hb0, hb8⟩ | ⟨_, hb8⟩ <;>
  rcases hc with ⟨hc0, hc8⟩ | ⟨_, hc8⟩ <;>
  rcases hd with ⟨hd0, hd8⟩ | ⟨_, hd8⟩
  · exact ⟨ha0, hb0, hc0, hd0⟩
  all_goals
    (try rcases ha8 with ha8 | ha8) <;>
    (try rcases hb8 with hb8 | hb8) <;>
    (try rcases hc8 with hc8 | hc8) <;>
    (try rcases hd8 with hd8 | hd8) <;>
    omega

theorem isZeroOrPow2_of_le_two {x : Nat} (hx : x ≤ 2) : IsZeroOrPow2 x := by
  match x with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr ⟨0, rfl⟩
  | 2 => exact Or.inr ⟨1, rfl⟩
  | _ + 3 => exact False.elim (by omega)

theorem isZeroOrPow2_mul_two {x : Nat} (hx : IsZeroOrPow2 x) : IsZeroOrPow2 (2 * x) := by
  rcases hx with rfl | ⟨m, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m + 1, by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem le_two_of_sq_le_four {x : Nat} (h : x * x ≤ 4) : x ≤ 2 := by
  match x with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | k + 3 =>
    have hge : (k + 3) * (k + 3) ≥ 9 := by
      have : k + 3 ≥ 3 := by omega
      exact Nat.mul_le_mul this this
    omega

theorem four_squares_pow2_aux :
    ∀ (bound e a b c d : Nat), e ≤ bound →
      a * a + b * b + c * c + d * d = 2 ^ e →
      IsZeroOrPow2 a ∧ IsZeroOrPow2 b ∧ IsZeroOrPow2 c ∧ IsZeroOrPow2 d := by
  intro bound
  induction bound with
  | zero =>
    intro e a b c d hle hsum
    have he0 : e = 0 := by omega
    rw [he0] at hsum
    have h4 : a * a + b * b + c * c + d * d ≤ 4 := by omega
    exact ⟨isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
           isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
           isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
           isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega))⟩
  | succ bd ih =>
    intro e a b c d hle hsum
    match e with
    | 0 =>
      exact ⟨isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega))⟩
    | 1 =>
      exact ⟨isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega))⟩
    | 2 =>
      exact ⟨isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega)),
             isZeroOrPow2_of_le_two (le_two_of_sq_le_four (by omega))⟩
    | m + 3 =>
      have hpow8 : 2 ^ (m + 3) = 8 * 2 ^ m := by
        rw [Nat.pow_add, Nat.mul_comm]
      have hmod8 : (a * a + b * b + c * c + d * d) % 8 = 0 := by
        rw [hsum, hpow8]
        omega
      have heven := four_squares_mod8_all_even a b c d hmod8
      have ha : a = 2 * (a / 2) := by omega
      have hb : b = 2 * (b / 2) := by omega
      have hc : c = 2 * (c / 2) := by omega
      have hd : d = 2 * (d / 2) := by omega
      have hpow4 : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by
        have h1 : m + 3 = (m + 1) + 2 := by omega
        rw [h1, Nat.pow_add, Nat.mul_comm]
      have hsub : (a / 2) * (a / 2) + (b / 2) * (b / 2) +
                  (c / 2) * (c / 2) + (d / 2) * (d / 2) = 2 ^ (m + 1) := by
        have h4eq : 4 * ((a / 2) * (a / 2) + (b / 2) * (b / 2) +
                         (c / 2) * (c / 2) + (d / 2) * (d / 2)) = 4 * 2 ^ (m + 1) := by
          rw [← hpow4, ← hsum]
          conv => rhs; rw [ha, hb, hc, hd]
          have h2sq (x : Nat) : (2 * x) * (2 * x) = 4 * (x * x) := by
            have : 2 * x * (2 * x) = 2 * 2 * (x * x) := by ac_rfl
            exact this
          rw [h2sq (a / 2), h2sq (b / 2), h2sq (c / 2), h2sq (d / 2)]
          omega
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4eq
      have hrec := ih (m + 1) (a / 2) (b / 2) (c / 2) (d / 2) (by omega) hsub
      rw [ha, hb, hc, hd]
      exact ⟨isZeroOrPow2_mul_two hrec.1, isZeroOrPow2_mul_two hrec.2.1,
             isZeroOrPow2_mul_two hrec.2.2.1, isZeroOrPow2_mul_two hrec.2.2.2⟩

theorem four_squares_pow2_entries (e a b c d : Nat)
    (h : a * a + b * b + c * c + d * d = 2 ^ e) :
    IsZeroOrPow2 a ∧ IsZeroOrPow2 b ∧ IsZeroOrPow2 c ∧ IsZeroOrPow2 d :=
  four_squares_pow2_aux e e a b c d (Nat.le_refl e) h

/-! ### Part B: Exact Law Weight on Powers of Two when e2 = 2 -/

theorem stripPrimeAux_pow2 :
    ∀ (m fuel : Nat), 2 ^ m ≤ fuel → stripPrimeAux 2 fuel (2 ^ m) = (m, 1) := by
  intro m
  induction m with
  | zero =>
    intro fuel hf
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f => rfl
  | succ k ih =>
    intro fuel hf
    cases fuel with
    | zero =>
      have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide : 0 < 2)
      exact False.elim (by omega)
    | succ f =>
      unfold stripPrimeAux
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmod : (2 ^ (k + 1) % 2 == 0) = true := by
        rw [hpow]
        have : (2 * 2 ^ k) % 2 = 0 := by omega
        exact beq_iff_eq.mpr this
      rw [hmod, ite_true_eq]
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [hpow]
        exact Nat.mul_div_right (2 ^ k) (by decide : 0 < 2)
      rw [hdiv]
      have hlt : 2 ^ k < 2 ^ (k + 1) := by
        rw [hpow]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
        omega
      have hle : 2 ^ k ≤ f := by omega
      rw [ih f hle]

theorem stripPrime_two_pow2 (m : Nat) : stripPrime 2 (2 ^ m) = (m, 1) := by
  unfold stripPrime
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  have hne : (2 ^ m == 0) = false := by
    cases h : 2 ^ m with
    | zero => rw [h] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
    | succ _ => rfl
  rw [hne, ite_false_eq]
  exact stripPrimeAux_pow2 m (2 ^ m) (Nat.le_refl _)

theorem lawWeightNat_pow2_of_e2_two (L : DetectorLaw) (he2 : L.e2 = 2) (m : Nat) :
    lawWeightNat L (2 ^ m) = 2 ^ m * 2 ^ m := by
  unfold lawWeightNat
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  have hne : (2 ^ m == 0) = false := by
    cases h : 2 ^ m with
    | zero => rw [h] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
    | succ _ => rfl
  rw [hne, ite_false_eq, stripPrime_two_pow2 m]
  dsimp only
  have s3 : stripPrime 3 1 = (0, 1) := rfl
  have s5 : stripPrime 5 1 = (0, 1) := rfl
  have s7 : stripPrime 7 1 = (0, 1) := rfl
  rw [s3, s5, s7]
  dsimp only
  rw [he2, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_one]
  exact pow_two_mul_eq_sq 2 m

theorem lawWeightNat_of_isZeroOrPow2 (L : DetectorLaw) (he2 : L.e2 = 2) {a : Nat}
    (ha : IsZeroOrPow2 a) : lawWeightNat L a = a * a := by
  rcases ha with rfl | ⟨m, rfl⟩
  · rfl
  · exact lawWeightNat_pow2_of_e2_two L he2 m

theorem vecMass_of_allZeroOrPow2 (L : DetectorLaw) (he2 : L.e2 = 2) {v : Vec4}
    (hv : AllZeroOrPow2 v) :
    lawWeight L v.x0 = v.x0.natAbs * v.x0.natAbs ∧
    lawWeight L v.x1 = v.x1.natAbs * v.x1.natAbs ∧
    lawWeight L v.x2 = v.x2.natAbs * v.x2.natAbs ∧
    lawWeight L v.x3 = v.x3.natAbs * v.x3.natAbs ∧
    vecMass L v = sqNormNat v := by
  have h0 := lawWeightNat_of_isZeroOrPow2 L he2 hv.1
  have h1 := lawWeightNat_of_isZeroOrPow2 L he2 hv.2.1
  have h2 := lawWeightNat_of_isZeroOrPow2 L he2 hv.2.2.1
  have h3 := lawWeightNat_of_isZeroOrPow2 L he2 hv.2.2.2
  refine ⟨h0, h1, h2, h3, ?_⟩
  unfold vecMass lawWeight sqNormNat
  rw [h0, h1, h2, h3]

/-! ### Part C: All-Depth Primitive Word Norm Scaling & Odd-Prime Blindness -/

theorem sqNormNat_matVec_of_gram (M : Mat4) (k : Nat) (hgram : BothGramId M (Int.ofNat k)) (v : Vec4) :
    sqNormNat (matVec M v) = k * sqNormNat v ∧
    sqNormNat (matVec (transpose M) v) = k * sqNormNat v := by
  have h := bothGram_sqNorm M (Int.ofNat k) hgram v
  constructor
  · have h1 := h.1
    rw [sqNorm_eq_ofNat_sqNormNat, sqNorm_eq_ofNat_sqNormNat] at h1
    exact Int.ofNat.inj h1
  · have h2 := h.2
    rw [sqNorm_eq_ofNat_sqNormNat, sqNorm_eq_ofNat_sqNormNat] at h2
    exact Int.ofNat.inj h2

theorem sqNormNat_evalWord (M : Mat4) (k : Nat) (hgram : BothGramId M (Int.ofNat k)) :
    ∀ (w : List PrimStep) (v : Vec4), WordValid w = true →
      sqNormNat (evalWord M w v) = k ^ (vertexDepth w) * sqNormNat v := by
  intro w
  induction w with
  | nil =>
    intro v _
    simp only [evalWord, vertexDepth, Nat.pow_zero, Nat.one_mul]
  | cons s rest ih =>
    intro v hvalid
    cases s with
    | applyM =>
      have hrest : WordValid rest = true := hvalid
      simp only [evalWord, evalStep, vertexDepth]
      rw [ih (matVec M v) hrest, (sqNormNat_matVec_of_gram M k hgram v).1]
      rw [Nat.pow_succ, Nat.mul_assoc]
    | applyMT =>
      have hrest : WordValid rest = true := hvalid
      simp only [evalWord, evalStep, vertexDepth]
      rw [ih (matVec (transpose M) v) hrest, (sqNormNat_matVec_of_gram M k hgram v).2]
      rw [Nat.pow_succ, Nat.mul_assoc]
    | signPerm sp =>
      have hpair : sp.isValid = true ∧ WordValid rest = true := Bool.and_eq_true_iff.mp hvalid
      simp only [evalWord, evalStep, vertexDepth]
      rw [ih (applySignedPerm sp v) hpair.2, sqNormNat_applySignedPerm sp hpair.1 v]

theorem sqNormNat_basisVec (j : Fin 4) : sqNormNat (basisVec j) = 1 := by
  induction j using fin4_elim <;> rfl

theorem k_pow_is_two_pow {k : Nat} (hk : k = 2 ∨ k = 4) (h : Nat) :
    ∃ e : Nat, k ^ h = 2 ^ e := by
  rcases hk with rfl | rfl
  · exact ⟨h, rfl⟩
  · refine ⟨2 * h, ?_⟩
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4, ← Nat.pow_mul]

theorem allZeroOrPow2_of_sqNormNat_pow2 {v : Vec4} {e : Nat} (h : sqNormNat v = 2 ^ e) :
    AllZeroOrPow2 v :=
  four_squares_pow2_entries e v.x0.natAbs v.x1.natAbs v.x2.natAbs v.x3.natAbs h

theorem four_squares_mod8_pow2_invariant : FourSquaresMod8Pow2InvariantProp := by
  refine ⟨four_squares_mod8_all_even, four_squares_pow2_entries, ?_⟩
  intro M k hk hgram j w hw
  dsimp only
  have hsq : sqNormNat (evalWord M w (basisVec j)) = k ^ vertexDepth w := by
    rw [sqNormNat_evalWord M k hgram w (basisVec j) hw, sqNormNat_basisVec j, Nat.mul_one]
  obtain ⟨e, he⟩ := k_pow_is_two_pow hk (vertexDepth w)
  have hp2 : AllZeroOrPow2 (evalWord M w (basisVec j)) :=
    allZeroOrPow2_of_sqNormNat_pow2 (hsq.trans he)
  refine ⟨hsq, hp2, ?_⟩
  intro L he2
  have hmv := vecMass_of_allZeroOrPow2 L he2 hp2
  have hborn : vecMass bornLaw (evalWord M w (basisVec j)) = sqNormNat (evalWord M w (basisVec j)) :=
    vecMass_born_eq_sqNormNat _
  refine ⟨hmv.1, hmv.2.1, hmv.2.2.1, hmv.2.2.2.1, hmv.2.2.2.2.trans hborn.symm, ?_⟩
  -- Prove PreservesBothFlags M L v using the exact same all-depth invariant on M v, M^T v, M e0, M^T e0!
  have hsqM : sqNormNat (matVec M (evalWord M w (basisVec j))) = k ^ (vertexDepth w + 1) := by
    rw [(sqNormNat_matVec_of_gram M k hgram _).1, hsq, Nat.pow_succ, Nat.mul_comm]
  have hsqMT : sqNormNat (matVec (transpose M) (evalWord M w (basisVec j))) = k ^ (vertexDepth w + 1) := by
    rw [(sqNormNat_matVec_of_gram M k hgram _).2, hsq, Nat.pow_succ, Nat.mul_comm]
  have hsqMe0 : sqNormNat (matVec M e0) = k ^ 1 := by
    rw [(sqNormNat_matVec_of_gram M k hgram e0).1]
    have he0 : sqNormNat e0 = 1 := rfl
    rw [he0, Nat.mul_one, Nat.pow_one]
  have hsqMTe0 : sqNormNat (matVec (transpose M) e0) = k ^ 1 := by
    rw [(sqNormNat_matVec_of_gram M k hgram e0).2]
    have he0 : sqNormNat e0 = 1 := rfl
    rw [he0, Nat.mul_one, Nat.pow_one]
  obtain ⟨e1, he1⟩ := k_pow_is_two_pow hk (vertexDepth w + 1)
  obtain ⟨e0p, he0p⟩ := k_pow_is_two_pow hk 1
  have hpM := vecMass_of_allZeroOrPow2 L he2 (allZeroOrPow2_of_sqNormNat_pow2 (hsqM.trans he1))
  have hpMT := vecMass_of_allZeroOrPow2 L he2 (allZeroOrPow2_of_sqNormNat_pow2 (hsqMT.trans he1))
  have hpMe0 := vecMass_of_allZeroOrPow2 L he2 (allZeroOrPow2_of_sqNormNat_pow2 (hsqMe0.trans he0p))
  have hpMTe0 := vecMass_of_allZeroOrPow2 L he2 (allZeroOrPow2_of_sqNormNat_pow2 (hsqMTe0.trans he0p))
  constructor
  · unfold FlagConserved
    rw [hpM.2.2.2.2, hmv.2.2.2.2, hpMe0.2.2.2.2, hsqM, hsq, hsqMe0, Nat.pow_one, Nat.pow_succ]
  · unfold FlagConserved
    rw [hpMT.2.2.2.2, hmv.2.2.2.2, hpMTe0.2.2.2.2, hsqMT, hsq, hsqMTe0, Nat.pow_one, Nat.pow_succ]

end Pilot5Pow2

theorem four_squares_mod8_pow2_invariant : AletheiaSpec.FourSquaresMod8Pow2InvariantProp :=
  Pilot5Pow2.four_squares_mod8_pow2_invariant
