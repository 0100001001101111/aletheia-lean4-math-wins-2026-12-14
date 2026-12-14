import Spec
import Conjectures.Core
import Conjectures.Pow2Invariant
import Conjectures.Classification

open AletheiaSpec
open Pilot5Core
open Pilot5Pow2
open Pilot5Class

namespace Pilot5Lock

/-! ### Exact Symbolic Evaluation of lawWeightNat on {0,1,2,3,4,5,6,7} -/

theorem lawWeightNat_0 (L : DetectorLaw) : lawWeightNat L 0 = 0 := rfl

theorem lawWeightNat_1 (L : DetectorLaw) : lawWeightNat L 1 = 1 := by
  change 2 ^ (L.e2 * 0) * 3 ^ (L.e3 * 0) * 5 ^ (L.e5 * 0) * 7 ^ (L.e7 * 0) * (1 * 1) = 1
  simp only [Nat.mul_zero, Nat.pow_zero]

theorem lawWeightNat_2 (L : DetectorLaw) : lawWeightNat L 2 = 2 ^ L.e2 := by
  change 2 ^ (L.e2 * 1) * 3 ^ (L.e3 * 0) * 5 ^ (L.e5 * 0) * 7 ^ (L.e7 * 0) * (1 * 1) = 2 ^ L.e2
  simp only [Nat.mul_one, Nat.mul_zero, Nat.pow_zero]

theorem lawWeightNat_3 (L : DetectorLaw) : lawWeightNat L 3 = 3 ^ L.e3 := by
  change 2 ^ (L.e2 * 0) * 3 ^ (L.e3 * 1) * 5 ^ (L.e5 * 0) * 7 ^ (L.e7 * 0) * (1 * 1) = 3 ^ L.e3
  simp only [Nat.mul_one, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]

theorem lawWeightNat_4 (L : DetectorLaw) : lawWeightNat L 4 = 2 ^ (L.e2 * 2) := by
  change 2 ^ (L.e2 * 2) * 3 ^ (L.e3 * 0) * 5 ^ (L.e5 * 0) * 7 ^ (L.e7 * 0) * (1 * 1) = 2 ^ (L.e2 * 2)
  simp only [Nat.mul_one, Nat.mul_zero, Nat.pow_zero]

theorem lawWeightNat_5 (L : DetectorLaw) : lawWeightNat L 5 = 5 ^ L.e5 := by
  change 2 ^ (L.e2 * 0) * 3 ^ (L.e3 * 0) * 5 ^ (L.e5 * 1) * 7 ^ (L.e7 * 0) * (1 * 1) = 5 ^ L.e5
  simp only [Nat.mul_one, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]

theorem lawWeightNat_6 (L : DetectorLaw) : lawWeightNat L 6 = 2 ^ L.e2 * 3 ^ L.e3 := by
  change 2 ^ (L.e2 * 1) * 3 ^ (L.e3 * 1) * 5 ^ (L.e5 * 0) * 7 ^ (L.e7 * 0) * (1 * 1) = 2 ^ L.e2 * 3 ^ L.e3
  simp only [Nat.mul_one, Nat.mul_zero, Nat.pow_zero]

theorem lawWeightNat_7 (L : DetectorLaw) : lawWeightNat L 7 = 7 ^ L.e7 := by
  change 2 ^ (L.e2 * 0) * 3 ^ (L.e3 * 0) * 5 ^ (L.e5 * 0) * 7 ^ (L.e7 * 1) * (1 * 1) = 7 ^ L.e7
  simp only [Nat.mul_one, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]

/-! ### Signed-Permutation Word Translation & Flag Transport -/

def spFlip0 : SignedPerm := spSignMask true false false false

theorem evalWord_append (M : Mat4) :
    ∀ (w1 w2 : List PrimStep) (v : Vec4),
      evalWord M (w1 ++ w2) v = evalWord M w2 (evalWord M w1 v) := by
  intro w1
  induction w1 with
  | nil => intro w2 v; rfl
  | cons s rest ih =>
    intro w2 v
    simp only [List.cons_append, evalWord]
    exact ih w2 (evalStep M s v)

theorem wordValid_append :
    ∀ (w1 w2 : List PrimStep),
      WordValid w1 = true → WordValid w2 = true → WordValid (w1 ++ w2) = true := by
  intro w1
  induction w1 with
  | nil => intro w2 _ h2; exact h2
  | cons s rest ih =>
    intro w2 h1 h2
    have hp := Bool.and_eq_true_iff.mp h1
    simp only [List.cons_append, WordValid]
    exact Bool.and_eq_true_iff.mpr ⟨hp.1, ih w2 hp.2 h2⟩

theorem vertexDepth_append :
    ∀ (w1 w2 : List PrimStep),
      vertexDepth (w1 ++ w2) = vertexDepth w1 + vertexDepth w2 := by
  intro w1
  induction w1 with
  | nil => intro w2; simp only [List.nil_append, vertexDepth, Nat.zero_add]
  | cons s rest ih =>
    intro w2
    cases s with
    | applyM =>
      simp only [List.cons_append, vertexDepth, ih w2]
      ac_rfl
    | applyMT =>
      simp only [List.cons_append, vertexDepth, ih w2]
      ac_rfl
    | signPerm sp =>
      simp only [List.cons_append, vertexDepth, ih w2]

/-- Translate any primitive word for M_src into a word for M_dst when
    M_src = pLi * M_dst * pRi and M_src^T = pR * M_dst^T * pL. -/
def translateWord (pL pLi pR pRi : SignedPerm) : List PrimStep → List PrimStep
  | [] => []
  | .applyM :: rest => [.signPerm pRi, .applyM, .signPerm pLi] ++ translateWord pL pLi pR pRi rest
  | .applyMT :: rest => [.signPerm pL, .applyMT, .signPerm pR] ++ translateWord pL pLi pR pRi rest
  | .signPerm sp :: rest => .signPerm sp :: translateWord pL pLi pR pRi rest

theorem translateWord_valid (pL pLi pR pRi : SignedPerm)
    (hpL : pL.isValid = true) (hpLi : pLi.isValid = true)
    (hpR : pR.isValid = true) (hpRi : pRi.isValid = true) :
    ∀ w : List PrimStep, WordValid w = true → WordValid (translateWord pL pLi pR pRi w) = true := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro hw
    cases s with
    | applyM =>
      have hr : WordValid rest = true := hw
      unfold translateWord
      refine wordValid_append _ _ ?_ (ih hr)
      simp only [WordValid, PrimStep.isValid, hpRi, hpLi, Bool.and_true]
    | applyMT =>
      have hr : WordValid rest = true := hw
      unfold translateWord
      refine wordValid_append _ _ ?_ (ih hr)
      simp only [WordValid, PrimStep.isValid, hpL, hpR, Bool.and_true]
    | signPerm sp =>
      have hp := Bool.and_eq_true_iff.mp hw
      simp only [translateWord, WordValid, PrimStep.isValid]
      exact Bool.and_eq_true_iff.mpr ⟨hp.1, ih hp.2⟩

theorem translateWord_depth (pL pLi pR pRi : SignedPerm) :
    ∀ w : List PrimStep, vertexDepth (translateWord pL pLi pR pRi w) = vertexDepth w := by
  intro w
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | applyM =>
      unfold translateWord
      rw [vertexDepth_append, ih]
      simp only [vertexDepth]
      omega
    | applyMT =>
      unfold translateWord
      rw [vertexDepth_append, ih]
      simp only [vertexDepth]
      omega
    | signPerm sp =>
      simp only [translateWord, vertexDepth, ih]

theorem translateWord_eval (M_src M_dst : Mat4) (pL pLi pR pRi : SignedPerm)
    (hM : matMul (matMul pLi.toMat M_dst) pRi.toMat = M_src)
    (hMT : matMul (matMul pR.toMat (transpose M_dst)) pL.toMat = transpose M_src) :
    ∀ (w : List PrimStep) (v : Vec4),
      evalWord M_dst (translateWord pL pLi pR pRi w) v = evalWord M_src w v := by
  intro w
  induction w with
  | nil => intro v; rfl
  | cons s rest ih =>
    intro v
    cases s with
    | applyM =>
      unfold translateWord
      rw [evalWord_append]
      have hstep : evalWord M_dst [.signPerm pRi, .applyM, .signPerm pLi] v = matVec M_src v := by
        simp only [evalWord, evalStep]
        rw [← matVec_signedPerm_toMat, ← matVec_signedPerm_toMat,
            ← matVec_matMul, ← matVec_matMul, hM]
      rw [hstep]
      exact ih (matVec M_src v)
    | applyMT =>
      unfold translateWord
      rw [evalWord_append]
      have hstep : evalWord M_dst [.signPerm pL, .applyMT, .signPerm pR] v = matVec (transpose M_src) v := by
        simp only [evalWord, evalStep]
        rw [← matVec_signedPerm_toMat, ← matVec_signedPerm_toMat,
            ← matVec_matMul, ← matVec_matMul, hMT]
      rw [hstep]
      exact ih (matVec (transpose M_src) v)
    | signPerm sp =>
      simp only [translateWord, evalWord, evalStep]
      exact ih (applySignedPerm sp v)

/-- Transport bounded-depth flag conservation from M_dst back to M_src via signed-permutation equivalence. -/
theorem transport_flags_bounded (M_src M_dst : Mat4) (pL pLi pR pRi : SignedPerm) (d : Nat) (L : DetectorLaw)
    (hpL : pL.isValid = true) (hpLi : pLi.isValid = true)
    (hpR : pR.isValid = true) (hpRi : pRi.isValid = true)
    (hM : matMul (matMul pLi.toMat M_dst) pRi.toMat = M_src)
    (hMT : matMul (matMul pR.toMat (transpose M_dst)) pL.toMat = transpose M_src)
    (hrefM : vecMass L (matVec M_src e0) = vecMass L (matVec M_dst e0))
    (hrefMT : vecMass L (matVec (transpose M_src) e0) = vecMass L (matVec (transpose M_dst) e0))
    (hDst : ∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ d →
              PreservesBothFlags M_dst L (evalWord M_dst w e0)) :
    ∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ d →
      PreservesBothFlags M_src L (evalWord M_src w e0) := by
  intro w hw hd
  let wt := translateWord pL pLi pR pRi w
  have hwt_val : WordValid wt = true := translateWord_valid pL pLi pR pRi hpL hpLi hpR hpRi w hw
  have hwt_dep : vertexDepth wt ≤ d := by
    rw [translateWord_depth]; exact hd
  have hwt_ev : evalWord M_dst wt e0 = evalWord M_src w e0 :=
    translateWord_eval M_src M_dst pL pLi pR pRi hM hMT w e0
  constructor
  · -- FlagConserved M_src L (evalWord M_src w e0)
    let w1 := wt ++ [.signPerm pRi]
    have hw1_val : WordValid w1 = true := wordValid_append wt [.signPerm pRi] hwt_val (by simp [WordValid, PrimStep.isValid, hpRi])
    have hw1_dep : vertexDepth w1 ≤ d := by
      rw [vertexDepth_append]; simp only [vertexDepth, Nat.add_zero]; exact hwt_dep
    have hf1 := (hDst w1 hw1_val hw1_dep).1
    unfold FlagConserved at hf1 ⊢
    have hev1 : evalWord M_dst w1 e0 = applySignedPerm pRi (evalWord M_src w e0) := by
      rw [evalWord_append, hwt_ev]; rfl
    rw [hev1] at hf1
    have hact : matVec M_src (evalWord M_src w e0) =
                applySignedPerm pLi (matVec M_dst (applySignedPerm pRi (evalWord M_src w e0))) := by
      rw [← matVec_signedPerm_toMat, ← matVec_signedPerm_toMat, ← matVec_matMul, ← matVec_matMul, hM]
    rw [hact, vecMass_applySignedPerm L pLi hpLi, hf1, vecMass_applySignedPerm L pRi hpRi, hrefM]
  · -- FlagConserved (transpose M_src) L (evalWord M_src w e0)
    let w2 := wt ++ [.signPerm pL]
    have hw2_val : WordValid w2 = true := wordValid_append wt [.signPerm pL] hwt_val (by simp [WordValid, PrimStep.isValid, hpL])
    have hw2_dep : vertexDepth w2 ≤ d := by
      rw [vertexDepth_append]; simp only [vertexDepth, Nat.add_zero]; exact hwt_dep
    have hf2 := (hDst w2 hw2_val hw2_dep).2
    unfold FlagConserved at hf2 ⊢
    have hev2 : evalWord M_dst w2 e0 = applySignedPerm pL (evalWord M_src w e0) := by
      rw [evalWord_append, hwt_ev]; rfl
    rw [hev2] at hf2
    have hact : matVec (transpose M_src) (evalWord M_src w e0) =
                applySignedPerm pR (matVec (transpose M_dst) (applySignedPerm pL (evalWord M_src w e0))) := by
      rw [← matVec_signedPerm_toMat, ← matVec_signedPerm_toMat, ← matVec_matMul, ← matVec_matMul, hMT]
    rw [hact, vecMass_applySignedPerm L pR hpR, hf2, vecMass_applySignedPerm L pL hpL, hrefMT]

/-! ### Helper: Born law preserves both flags on ANY orthogonal matrix -/

theorem born_preservesBothFlags_of_gram (M : Mat4) (k : Nat) (hgram : BothGramId M (Int.ofNat k)) (v : Vec4) :
    PreservesBothFlags M bornLaw v := by
  have hsq := sqNormNat_matVec_of_gram M k hgram
  have he0 : sqNormNat e0 = 1 := rfl
  constructor
  · unfold FlagConserved
    rw [vecMass_born_eq_sqNormNat, vecMass_born_eq_sqNormNat, vecMass_born_eq_sqNormNat,
        (hsq v).1, (hsq e0).1, he0, Nat.mul_one, Nat.mul_comm]
  · unfold FlagConserved
    rw [vecMass_born_eq_sqNormNat, vecMass_born_eq_sqNormNat, vecMass_born_eq_sqNormNat,
        (hsq v).2, (hsq e0).2, he0, Nat.mul_one, Nat.mul_comm]

/-! ### Helper: Column/Row reference mass for ternary matrices of support k -/

theorem vecMass_ternary_k2 (v : Vec4)
    (h : v = ⟨0, 0, 1, -1⟩ ∨ v = ⟨0, 0, 1, 1⟩ ∨ v = ⟨0, 1, 0, -1⟩ ∨ v = ⟨0, 1, -1, 0⟩) (L : DetectorLaw) :
    vecMass L v = 2 := by
  rcases h with rfl | rfl | rfl | rfl
  · change lawWeightNat L 0 + lawWeightNat L 0 + lawWeightNat L 1 + lawWeightNat L 1 = 2
    rw [lawWeightNat_0, lawWeightNat_1]
  · change lawWeightNat L 0 + lawWeightNat L 0 + lawWeightNat L 1 + lawWeightNat L 1 = 2
    rw [lawWeightNat_0, lawWeightNat_1]
  · change lawWeightNat L 0 + lawWeightNat L 1 + lawWeightNat L 0 + lawWeightNat L 1 = 2
    rw [lawWeightNat_0, lawWeightNat_1]
  · change lawWeightNat L 0 + lawWeightNat L 1 + lawWeightNat L 1 + lawWeightNat L 0 = 2
    rw [lawWeightNat_0, lawWeightNat_1]

theorem vecMass_ternary_k3_ref (v : Vec4)
    (h : v = ⟨0, 1, -1, -1⟩ ∨ v = ⟨0, 1, 1, 1⟩ ∨ v = ⟨0, 1, 1, -1⟩ ∨ v = ⟨0, 1, -1, 1⟩) (L : DetectorLaw) :
    vecMass L v = 3 := by
  rcases h with rfl | rfl | rfl | rfl <;>
    (change lawWeightNat L 0 + lawWeightNat L 1 + lawWeightNat L 1 + lawWeightNat L 1 = 3
     rw [lawWeightNat_0, lawWeightNat_1])

theorem vecMass_ternary_k4_ref (v : Vec4)
    (h : v = ⟨1, -1, -1, -1⟩ ∨ v = ⟨1, 1, 1, 1⟩ ∨ v = ⟨1, -1, -1, 1⟩) (L : DetectorLaw) :
    vecMass L v = 4 := by
  rcases h with rfl | rfl | rfl <;>
    (change lawWeightNat L 1 + lawWeightNat L 1 + lawWeightNat L 1 + lawWeightNat L 1 = 4
     rw [lawWeightNat_1])

/-! ### Theorem 6: Restricted Born-Rule Uniqueness on ALL 8 k=3 Tables -/

theorem k3_36671_forces_born (L : DetectorLaw) (hvalid : IsValidLaw L)
    (hflags : ∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ 3 →
                PreservesBothFlags M_36671 L (evalWord M_36671 w e0)) :
    L = bornLaw := by
  have hrefM : vecMass L (matVec M_36671 e0) = 3 :=
    vecMass_ternary_k3_ref _ (Or.inl rfl) L
  have hrefMT : vecMass L (matVec (transpose M_36671) e0) = 3 :=
    vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L
  -- Depth 1: w1 = [applyM], v1 = (0, 1, -1, -1)
  have hf1 := hflags [.applyM] rfl (by decide)
  have hv1 : evalWord M_36671 [.applyM] e0 = ⟨0, 1, -1, -1⟩ := rfl
  -- (i) M^T v1 = (3, 0, 0, 0) => 3 ^ L.e3 = 9 => L.e3 = 2
  have he3 : L.e3 = 2 := by
    have hmt := hf1.2
    unfold FlagConserved at hmt
    rw [hv1, hrefMT] at hmt
    have hout : matVec (transpose M_36671) ⟨0, 1, -1, -1⟩ = ⟨3, 0, 0, 0⟩ := rfl
    rw [hout] at hmt
    have hm_in : vecMass L ⟨0, 1, -1, -1⟩ = 3 := vecMass_ternary_k3_ref _ (Or.inl rfl) L
    have hm_out : vecMass L ⟨3, 0, 0, 0⟩ = 3 ^ L.e3 := by
      unfold vecMass lawWeight
      simp only [Int.natAbs, lawWeightNat_0, lawWeightNat_3, Nat.add_zero]
    rw [hm_in, hm_out] at hmt
    rcases hvalid.2.1 with h1 | h2 | h3
    · rw [h1] at hmt; cases hmt
    · exact h2
    · rw [h3] at hmt; cases hmt
  -- (ii) M v1 = (-1, -2, -2, 0) => 1 + 2 * 2^L.e2 = 9 => L.e2 = 2
  have he2 : L.e2 = 2 := by
    have hm := hf1.1
    unfold FlagConserved at hm
    rw [hv1, hrefM] at hm
    have hout : matVec M_36671 ⟨0, 1, -1, -1⟩ = ⟨-1, -2, -2, 0⟩ := rfl
    rw [hout] at hm
    have hm_in : vecMass L ⟨0, 1, -1, -1⟩ = 3 := vecMass_ternary_k3_ref _ (Or.inl rfl) L
    have hm_out : vecMass L ⟨-1, -2, -2, 0⟩ = 1 + 2 ^ L.e2 + 2 ^ L.e2 := by
      change lawWeightNat L 1 + lawWeightNat L 2 + lawWeightNat L 2 + lawWeightNat L 0 = 1 + 2 ^ L.e2 + 2 ^ L.e2
      rw [lawWeightNat_0, lawWeightNat_1, lawWeightNat_2, Nat.add_zero]
    rw [hm_in, hm_out] at hm
    rcases hvalid.1 with h1 | h2 | h3
    · rw [h1] at hm; cases hm
    · exact h2
    · rw [h3] at hm; cases hm
  -- Depth 2: w2 = [applyM, applyM, signPerm spFlip0], v2 = (1, -2, -2, 0)
  -- M^T v2 = (0, 5, -1, -1) => 5 ^ L.e5 + 2 = 27 => L.e5 = 2
  have he5 : L.e5 = 2 := by
    have hf2 := (hflags [.applyM, .applyM, .signPerm spFlip0] rfl (by decide)).2
    unfold FlagConserved at hf2
    have hv2 : evalWord M_36671 [.applyM, .applyM, .signPerm spFlip0] e0 = ⟨1, -2, -2, 0⟩ := rfl
    rw [hv2, hrefMT] at hf2
    have hout : matVec (transpose M_36671) ⟨1, -2, -2, 0⟩ = ⟨0, 5, -1, -1⟩ := rfl
    rw [hout] at hf2
    have hm_in : vecMass L ⟨1, -2, -2, 0⟩ = 9 := by
      change lawWeightNat L 1 + lawWeightNat L 2 + lawWeightNat L 2 + lawWeightNat L 0 = 9
      rw [lawWeightNat_0, lawWeightNat_1, lawWeightNat_2, he2]
    have hm_out : vecMass L ⟨0, 5, -1, -1⟩ = 5 ^ L.e5 + 2 := by
      change lawWeightNat L 0 + lawWeightNat L 5 + lawWeightNat L 1 + lawWeightNat L 1 = 5 ^ L.e5 + 2
      rw [lawWeightNat_0, lawWeightNat_1, lawWeightNat_5, Nat.zero_add, Nat.add_assoc]
    rw [hm_in, hm_out] at hf2
    rcases hvalid.2.2.1 with h1 | h2 | h3
    · rw [h1] at hf2; cases hf2
    · exact h2
    · rw [h3] at hf2; cases hf2
  -- Depth 3: w3 = [applyM, applyM, signPerm spFlip0, applyMT], v3 = (0, 5, -1, -1)
  -- M^T v3 = (7, -4, 0, 4) => 7 ^ L.e7 + 32 = 81 => L.e7 = 2
  have he7 : L.e7 = 2 := by
    have hf3 := (hflags [.applyM, .applyM, .signPerm spFlip0, .applyMT] rfl (by decide)).2
    unfold FlagConserved at hf3
    have hv3 : evalWord M_36671 [.applyM, .applyM, .signPerm spFlip0, .applyMT] e0 = ⟨0, 5, -1, -1⟩ := rfl
    rw [hv3, hrefMT] at hf3
    have hout : matVec (transpose M_36671) ⟨0, 5, -1, -1⟩ = ⟨7, -4, 0, 4⟩ := rfl
    rw [hout] at hf3
    have hm_in : vecMass L ⟨0, 5, -1, -1⟩ = 27 := by
      change lawWeightNat L 0 + lawWeightNat L 5 + lawWeightNat L 1 + lawWeightNat L 1 = 27
      rw [lawWeightNat_0, lawWeightNat_1, lawWeightNat_5, he5]
    have hm_out : vecMass L ⟨7, -4, 0, 4⟩ = 7 ^ L.e7 + 32 := by
      change lawWeightNat L 7 + lawWeightNat L 4 + lawWeightNat L 0 + lawWeightNat L 4 = 7 ^ L.e7 + 32
      rw [lawWeightNat_0, lawWeightNat_4, lawWeightNat_7, he2]
    rw [hm_in, hm_out] at hf3
    rcases hvalid.2.2.2 with h1 | h2 | h3
    · rw [h1] at hf3; cases hf3
    · exact h2
    · rw [h3] at hf3; cases hf3
  cases L
  dsimp only at he2 he3 he5 he7
  rw [he2, he3, he5, he7]
  rfl

theorem k3_all8_bothGram : ∀ M ∈ k3Tables, BothGramId M 3 := by
  intro M hM
  unfold k3Tables at hM
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  cases hM

theorem k3_transport_to_36671 (M : Mat4) (hM : M ∈ k3Tables) (L : DetectorLaw)
    (hDst : ∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ 3 →
              PreservesBothFlags M L (evalWord M w e0)) :
    ∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ 3 →
      PreservesBothFlags M_36671 L (evalWord M_36671 w e0) := by
  have href36671_M : vecMass L (matVec M_36671 e0) = 3 :=
    vecMass_ternary_k3_ref _ (Or.inl rfl) L
  have href36671_MT : vecMass L (matVec (transpose M_36671) e0) = 3 :=
    vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L
  unfold k3Tables at hM
  rcases List.mem_cons.mp hM with rfl | hM
  · exact hDst
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 37152: pL = pLi = spSignMask true false false false, pR = pRi = spSwap13_neg123 (all involutions!)
    exact transport_flags_bounded M_36671 M_37152
      (spSignMask true false false false) (spSignMask true false false false)
      spSwap13_neg123 spSwap13_neg123 3 L rfl rfl rfl rfl rfl rfl
      (by rw [href36671_M]; exact (vecMass_ternary_k3_ref _ (Or.inl rfl) L).symm)
      (by rw [href36671_MT]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      hDst
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 48128
    exact transport_flags_bounded M_36671 M_48128
      (spSignMask true true true false) (spSignMask true true true false)
      spNegId spNegId 3 L rfl rfl rfl rfl rfl rfl
      (by rw [href36671_M]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inr (Or.inr rfl))) L).symm)
      (by rw [href36671_MT]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      hDst
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 49002
    exact transport_flags_bounded M_36671 M_49002
      (spSignMask false true true false) (spSignMask false true true false)
      spSwap13_neg0 spSwap13_neg0 3 L rfl rfl rfl rfl rfl rfl
      (by rw [href36671_M]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inr (Or.inr rfl))) L).symm)
      (by rw [href36671_MT]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      hDst
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 65824
    exact transport_flags_bounded M_36671 M_65824
      (spSignMask true false true false) (spSignMask true false true false)
      spSwap13_neg123 spSwap13_neg123 3 L rfl rfl rfl rfl rfl rfl
      (by rw [href36671_M]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inr (Or.inl rfl))) L).symm)
      (by rw [href36671_MT]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      hDst
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 66530
    exact transport_flags_bounded M_36671 M_66530
      (spSignMask false false true false) (spSignMask false false true false)
      spId spId 3 L rfl rfl rfl rfl rfl rfl
      (by rw [href36671_M]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inr (Or.inl rfl))) L).symm)
      (by rw [href36671_MT]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      hDst
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 72447
    exact transport_flags_bounded M_36671 M_72447
      (spSignMask false true false false) (spSignMask false true false false)
      spSwap13_neg0 spSwap13_neg0 3 L rfl rfl rfl rfl rfl rfl
      (by rw [href36671_M]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      (by rw [href36671_MT]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      hDst
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 72760
    exact transport_flags_bounded M_36671 M_72760
      (spSignMask true true false false) (spSignMask true true false false)
      spNegId spNegId 3 L rfl rfl rfl rfl rfl rfl
      (by rw [href36671_M]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      (by rw [href36671_MT]; exact (vecMass_ternary_k3_ref _ (Or.inr (Or.inl rfl)) L).symm)
      hDst
  cases hM

theorem k3_born_rule_uniqueness_all_8 : K3BornRuleUniquenessAll8Prop := by
  constructor
  · intro M hM L hvalid
    constructor
    · intro hflags
      exact k3_36671_forces_born L hvalid (k3_transport_to_36671 M hM L hflags)
    · intro hL w _ _
      rw [hL]
      exact born_preservesBothFlags_of_gram M 3 (k3_all8_bothGram M hM) _
  · intro M hM w _
    exact born_preservesBothFlags_of_gram M 3 (k3_all8_bothGram M hM) _

/-! ### Theorem 7: k=2 & k=4 Locking, Masked 3-Path Barrier Break & Sorkin I_3 -/

theorem k2_all3_bothGram : ∀ M ∈ k2Tables, BothGramId M 2 := by
  intro M hM
  unfold k2Tables at hM
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  cases hM

theorem k4_all2_bothGram : ∀ M ∈ k4Tables, BothGramId M 4 := by
  intro M hM
  unfold k4Tables at hM
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM; · exact ⟨rfl, rfl⟩
  cases hM

theorem k2_depth1_forces_e2 (M : Mat4) (hM : M ∈ k2Tables) (L : DetectorLaw) (hvalid : IsValidLaw L)
    (hflags : ∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ 1 →
                PreservesBothFlags M L (evalWord M w e0)) :
    L.e2 = 2 := by
  -- For EVERY k=2 table M, M e0 has 2 entries in {±1}, and M^T (M e0) = (2, 0, 0, 0)!
  have h1 := (hflags [.applyM] rfl (by decide)).2
  unfold FlagConserved at h1
  have hgram := k2_all3_bothGram M hM
  have hmtm : matVec (transpose M) (matVec M e0) = ⟨2, 0, 0, 0⟩ := by
    rw [← matVec_matMul, hgram.1]; rfl
  have hv_ev : evalWord M [.applyM] e0 = matVec M e0 := rfl
  rw [hv_ev, hmtm] at h1
  have hm_out : vecMass L ⟨2, 0, 0, 0⟩ = 2 ^ L.e2 := by
    unfold vecMass lawWeight
    simp only [Int.natAbs, lawWeightNat_0, lawWeightNat_2, Nat.add_zero]
  have hm_in : vecMass L (matVec M e0) = 2 := by
    unfold k2Tables at hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k2 _ (Or.inl rfl) L
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k2 _ (Or.inr (Or.inr (Or.inr rfl))) L
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k2 _ (Or.inr (Or.inr (Or.inl rfl))) L
    cases hM
  have hm_ref : vecMass L (matVec (transpose M) e0) = 2 := by
    unfold k2Tables at hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k2 _ (Or.inr (Or.inl rfl)) L
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k2 _ (Or.inr (Or.inl rfl)) L
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k2 _ (Or.inr (Or.inl rfl)) L
    cases hM
  rw [hm_out, hm_in, hm_ref] at h1
  rcases hvalid.1 with h_1 | h_2 | h_3
  · rw [h_1] at h1; cases h1
  · exact h_2
  · rw [h_3] at h1; cases h1

theorem k4_depth1_forces_e2 (M : Mat4) (hM : M ∈ k4Tables) (L : DetectorLaw) (hvalid : IsValidLaw L)
    (hflags : ∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ 1 →
                PreservesBothFlags M L (evalWord M w e0)) :
    L.e2 = 2 := by
  have h1 := (hflags [.applyM] rfl (by decide)).2
  unfold FlagConserved at h1
  have hgram := k4_all2_bothGram M hM
  have hmtm : matVec (transpose M) (matVec M e0) = ⟨4, 0, 0, 0⟩ := by
    rw [← matVec_matMul, hgram.1]; rfl
  have hv_ev : evalWord M [.applyM] e0 = matVec M e0 := rfl
  rw [hv_ev, hmtm] at h1
  have hm_out : vecMass L ⟨4, 0, 0, 0⟩ = 2 ^ (L.e2 * 2) := by
    unfold vecMass lawWeight
    simp only [Int.natAbs, lawWeightNat_0, lawWeightNat_4, Nat.add_zero]
  have hm_in : vecMass L (matVec M e0) = 4 := by
    unfold k4Tables at hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k4_ref _ (Or.inl rfl) L
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k4_ref _ (Or.inr (Or.inr rfl)) L
    cases hM
  have hm_ref : vecMass L (matVec (transpose M) e0) = 4 := by
    unfold k4Tables at hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k4_ref _ (Or.inr (Or.inl rfl)) L
    rcases List.mem_cons.mp hM with rfl | hM
    · exact vecMass_ternary_k4_ref _ (Or.inr (Or.inl rfl)) L
    cases hM
  rw [hm_out, hm_in, hm_ref] at h1
  rcases hvalid.1 with h_1 | h_2 | h_3
  · rw [h_1] at h1; cases h1
  · exact h_2
  · rw [h_3] at h1; cases h1

/-- Symbolic evaluation of maskBinProb on M_75606 / M_79595 when L.e2 = 2 and L.e3 is fixed.
    Because all exposed amplitudes lie in {0,1,2,3,4}, maskBinProb is independent of L.e5 and L.e7! -/
theorem lawWeightNat_e2_e3_only (L1 L2 : DetectorLaw)
    (he2 : L1.e2 = L2.e2) (he3 : L1.e3 = L2.e3) (a : Nat)
    (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6) :
    lawWeightNat L1 a = lawWeightNat L2 a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [lawWeightNat_1, lawWeightNat_1]
  · rw [lawWeightNat_2, lawWeightNat_2, he2]
  · rw [lawWeightNat_3, lawWeightNat_3, he3]
  · rw [lawWeightNat_4, lawWeightNat_4, he2]
  · rw [lawWeightNat_6, lawWeightNat_6, he2, he3]

theorem small_cases_of_bool {a : Nat}
    (h : (a == 0 || a == 1 || a == 2 || a == 3 || a == 4 || a == 6) = true) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6 := by
  match a with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => cases h
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | _ + 7 => cases h

theorem listMass_eq_of_small (L1 L2 : DetectorLaw) (he2 : L1.e2 = L2.e2) (he3 : L1.e3 = L2.e3) :
    ∀ xs : List Int,
      xs.all (fun x => x.natAbs == 0 || x.natAbs == 1 || x.natAbs == 2 ||
                       x.natAbs == 3 || x.natAbs == 4 || x.natAbs == 6) = true →
      listMass L1 xs = listMass L2 xs := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro hall
    have hp := Bool.and_eq_true_iff.mp hall
    have hx := small_cases_of_bool hp.1
    unfold listMass lawWeight
    rw [lawWeightNat_e2_e3_only L1 L2 he2 he3 x.natAbs hx, ih hp.2]

theorem sorkinI3_eq_of_e2_e3 (M : Mat4) (L1 L2 : DetectorLaw)
    (he2 : L1.e2 = L2.e2) (he3 : L1.e3 = L2.e3)
    (hsmall : ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all (fun m =>
      (splitPaths M e0 m 0).all (fun x =>
        x.natAbs == 0 || x.natAbs == 1 || x.natAbs == 2 ||
        x.natAbs == 3 || x.natAbs == 4 || x.natAbs == 6)) = true) :
    sorkinI3 M L1 e0 0 ⟨3, by decide⟩ = sorkinI3 M L2 e0 0 ⟨3, by decide⟩ := by
  have hm : ∀ m ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat),
      maskBinProb M L1 e0 m 0 ⟨3, by decide⟩ = maskBinProb M L2 e0 m 0 ⟨3, by decide⟩ := by
    intro m hm_in
    have hsm := List.all_eq_true.mp hsmall m hm_in
    have hden := listMass_eq_of_small L1 L2 he2 he3 (splitPaths M e0 m 0) hsm
    have hamp_mem : splitBlockEntry M (matVec M e0) m 0 0 ⟨3, by decide⟩ ∈ splitPaths M e0 m 0 := by
      unfold splitPaths
      simp only [List.mem_append, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
    have hamp_sm := List.all_eq_true.mp hsm _ hamp_mem
    have hamp_cases := small_cases_of_bool hamp_sm
    unfold maskBinProb lawWeight
    dsimp only
    rw [lawWeightNat_e2_e3_only L1 L2 he2 he3 _ hamp_cases, hden]
  unfold sorkinI3
  dsimp only
  rw [hm 7 (by decide), hm 4 (by decide), hm 2 (by decide), hm 1 (by decide),
      hm 6 (by decide), hm 5 (by decide), hm 3 (by decide), hm 0 (by decide)]

theorem k4_small_75606 :
    ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all (fun m =>
      (splitPaths M_75606 e0 m 0).all (fun x =>
        x.natAbs == 0 || x.natAbs == 1 || x.natAbs == 2 ||
        x.natAbs == 3 || x.natAbs == 4 || x.natAbs == 6)) = true := by decide

theorem k4_small_79595 :
    ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all (fun m =>
      (splitPaths M_79595 e0 m 0).all (fun x =>
        x.natAbs == 0 || x.natAbs == 1 || x.natAbs == 2 ||
        x.natAbs == 3 || x.natAbs == 4 || x.natAbs == 6)) = true := by decide

theorem k4_sorkin_75606_born : ratEq (sorkinI3 M_75606 ⟨2, 2, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨0, 1⟩ := by
  exact ⟨by decide, by decide, by decide⟩

theorem k4_sorkin_75606_e3_1 :
    ratEq (sorkinI3 M_75606 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨-21, 80⟩ ∧
    ¬ ratEq (sorkinI3 M_75606 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨0, 1⟩ := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro h
  have hne : (sorkinI3 M_75606 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩).num * 1 ≠
             0 * Int.ofNat (sorkinI3 M_75606 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩).den := by decide
  exact hne h.2.2

theorem k4_sorkin_75606_e3_3 :
    ratEq (sorkinI3 M_75606 ⟨2, 3, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨63, 272⟩ ∧
    ¬ ratEq (sorkinI3 M_75606 ⟨2, 3, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨0, 1⟩ := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro h
  have hne : (sorkinI3 M_75606 ⟨2, 3, 2, 2⟩ e0 0 ⟨3, by decide⟩).num * 1 ≠
             0 * Int.ofNat (sorkinI3 M_75606 ⟨2, 3, 2, 2⟩ e0 0 ⟨3, by decide⟩).den := by decide
  exact hne h.2.2

theorem k4_sorkin_79595_born : ratEq (sorkinI3 M_79595 ⟨2, 2, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨0, 1⟩ := by
  exact ⟨by decide, by decide, by decide⟩

theorem k4_sorkin_79595_e3_1 :
    ratEq (sorkinI3 M_79595 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨-21, 80⟩ ∧
    ¬ ratEq (sorkinI3 M_79595 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨0, 1⟩ := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro h
  have hne : (sorkinI3 M_79595 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩).num * 1 ≠
             0 * Int.ofNat (sorkinI3 M_79595 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩).den := by decide
  exact hne h.2.2

theorem k4_sorkin_79595_e3_3 :
    ratEq (sorkinI3 M_79595 ⟨2, 3, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨63, 272⟩ ∧
    ¬ ratEq (sorkinI3 M_79595 ⟨2, 3, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨0, 1⟩ := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  intro h
  have hne : (sorkinI3 M_79595 ⟨2, 3, 2, 2⟩ e0 0 ⟨3, by decide⟩).num * 1 ≠
             0 * Int.ofNat (sorkinI3 M_79595 ⟨2, 3, 2, 2⟩ e0 0 ⟨3, by decide⟩).den := by decide
  exact hne h.2.2

theorem k4_mask_75606_small_c :
    (splitPaths M_75606 ⟨-1, -1, -1, -1⟩ 7 0).all (fun x =>
      x.natAbs == 0 || x.natAbs == 1 || x.natAbs == 2 ||
      x.natAbs == 3 || x.natAbs == 4 || x.natAbs == 6) = true := by decide

theorem k4_mask_75606_small_r :
    (splitPaths M_75606 e0 7 0).all (fun x =>
      x.natAbs == 0 || x.natAbs == 1 || x.natAbs == 2 ||
      x.natAbs == 3 || x.natAbs == 4 || x.natAbs == 6) = true := by decide

theorem k4_mask_79595_small_c :
    (splitPaths M_79595 ⟨1, -1, -1, 1⟩ 7 0).all (fun x =>
      x.natAbs == 0 || x.natAbs == 1 || x.natAbs == 2 ||
      x.natAbs == 3 || x.natAbs == 4 || x.natAbs == 6) = true := by decide

theorem k4_mask_79595_small_r :
    (splitPaths M_79595 e0 7 0).all (fun x =>
      x.natAbs == 0 || x.natAbs == 1 || x.natAbs == 2 ||
      x.natAbs == 3 || x.natAbs == 4 || x.natAbs == 6) = true := by decide

theorem k2_and_k4_locking_and_masked_break : K2AndK4LockingAndMaskedBreakProp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩
  · -- (a) k = 2 depth-1 locking <=> e2 = 2
    intro M hM L hvalid
    constructor
    · exact k2_depth1_forces_e2 M hM L hvalid
    · intro he2 w hw _
      have hpow := Pilot5Pow2.four_squares_mod8_pow2_invariant.2.2 M 2 (Or.inl rfl) (k2_all3_bothGram M hM) ⟨0, by decide⟩ w hw
      exact (hpow.2.2 L he2).2.2.2.2.2
  · -- (b) k = 4 depth-1 locking <=> e2 = 2
    intro M hM L hvalid
    constructor
    · exact k4_depth1_forces_e2 M hM L hvalid
    · intro he2 w hw _
      have hpow := Pilot5Pow2.four_squares_mod8_pow2_invariant.2.2 M 4 (Or.inr rfl) (k4_all2_bothGram M hM) ⟨0, by decide⟩ w hw
      exact (hpow.2.2 L he2).2.2.2.2.2
  · -- (c) k = 4 masked 3-path compound-flag break
    intro M hM
    unfold k4Tables at hM
    rcases List.mem_cons.mp hM with rfl | hM
    · refine ⟨⟨-1, -1, -1, -1⟩, ⟨[.applyM, .signPerm spFlip0], rfl, rfl, rfl⟩, ?_⟩
      intro L hvalid he2
      have hv_m : vecMass L ⟨-1, -1, -1, -1⟩ = 4 := by
        change lawWeightNat L 1 + lawWeightNat L 1 + lawWeightNat L 1 + lawWeightNat L 1 = 4
        rw [lawWeightNat_1]
      rw [hv_m]
      have hrep : listMass L (splitPaths M_75606 ⟨-1, -1, -1, -1⟩ 7 0) =
                  listMass ⟨2, L.e3, 2, 2⟩ (splitPaths M_75606 ⟨-1, -1, -1, -1⟩ 7 0) :=
        listMass_eq_of_small L ⟨2, L.e3, 2, 2⟩ he2 rfl _ k4_mask_75606_small_c
      have href : listMass L (splitPaths M_75606 e0 7 0) =
                  listMass ⟨2, L.e3, 2, 2⟩ (splitPaths M_75606 e0 7 0) :=
        listMass_eq_of_small L ⟨2, L.e3, 2, 2⟩ he2 rfl _ k4_mask_75606_small_r
      rw [hrep, href]
      rcases hvalid.2.1 with h1 | h2 | h3
      · rw [h1]; constructor; · intro heq; exact False.elim ((by decide : listMass ⟨2, 1, 2, 2⟩ (splitPaths M_75606 ⟨-1, -1, -1, -1⟩ 7 0) ≠ 4 * listMass ⟨2, 1, 2, 2⟩ (splitPaths M_75606 e0 7 0)) heq)
        · intro h12; cases h12
      · rw [h2]; exact ⟨fun _ => rfl, fun _ => by decide⟩
      · rw [h3]; constructor; · intro heq; exact False.elim ((by decide : listMass ⟨2, 3, 2, 2⟩ (splitPaths M_75606 ⟨-1, -1, -1, -1⟩ 7 0) ≠ 4 * listMass ⟨2, 3, 2, 2⟩ (splitPaths M_75606 e0 7 0)) heq)
        · intro h32; cases h32
    rcases List.mem_cons.mp hM with rfl | hM
    · refine ⟨⟨1, -1, -1, 1⟩, ⟨[.applyM], rfl, rfl, rfl⟩, ?_⟩
      intro L hvalid he2
      have hv_m : vecMass L ⟨1, -1, -1, 1⟩ = 4 :=
        vecMass_ternary_k4_ref _ (Or.inr (Or.inr rfl)) L
      rw [hv_m]
      have hrep : listMass L (splitPaths M_79595 ⟨1, -1, -1, 1⟩ 7 0) =
                  listMass ⟨2, L.e3, 2, 2⟩ (splitPaths M_79595 ⟨1, -1, -1, 1⟩ 7 0) :=
        listMass_eq_of_small L ⟨2, L.e3, 2, 2⟩ he2 rfl _ k4_mask_79595_small_c
      have href : listMass L (splitPaths M_79595 e0 7 0) =
                  listMass ⟨2, L.e3, 2, 2⟩ (splitPaths M_79595 e0 7 0) :=
        listMass_eq_of_small L ⟨2, L.e3, 2, 2⟩ he2 rfl _ k4_mask_79595_small_r
      rw [hrep, href]
      rcases hvalid.2.1 with h1 | h2 | h3
      · rw [h1]; constructor; · intro heq; exact False.elim ((by decide : listMass ⟨2, 1, 2, 2⟩ (splitPaths M_79595 ⟨1, -1, -1, 1⟩ 7 0) ≠ 4 * listMass ⟨2, 1, 2, 2⟩ (splitPaths M_79595 e0 7 0)) heq)
        · intro h12; cases h12
      · rw [h2]; exact ⟨fun _ => rfl, fun _ => by decide⟩
      · rw [h3]; constructor; · intro heq; exact False.elim ((by decide : listMass ⟨2, 3, 2, 2⟩ (splitPaths M_79595 ⟨1, -1, -1, 1⟩ 7 0) ≠ 4 * listMass ⟨2, 3, 2, 2⟩ (splitPaths M_79595 e0 7 0)) heq)
        · intro h32; cases h32
    cases hM
  · -- (d) k = 4 exact Sorkin I_3
    intro M hM L _hvalid he2
    unfold k4Tables at hM
    rcases List.mem_cons.mp hM with rfl | hM
    · refine ⟨?_, ?_, ?_⟩
      · intro he3
        rw [sorkinI3_eq_of_e2_e3 M_75606 L ⟨2, 2, 2, 2⟩ he2 he3 k4_small_75606]
        exact k4_sorkin_75606_born
      · intro he3
        rw [sorkinI3_eq_of_e2_e3 M_75606 L ⟨2, 1, 2, 2⟩ he2 he3 k4_small_75606]
        exact k4_sorkin_75606_e3_1
      · intro he3
        rw [sorkinI3_eq_of_e2_e3 M_75606 L ⟨2, 3, 2, 2⟩ he2 he3 k4_small_75606]
        exact k4_sorkin_75606_e3_3
    rcases List.mem_cons.mp hM with rfl | hM
    · refine ⟨?_, ?_, ?_⟩
      · intro he3
        rw [sorkinI3_eq_of_e2_e3 M_79595 L ⟨2, 2, 2, 2⟩ he2 he3 k4_small_79595]
        exact k4_sorkin_79595_born
      · intro he3
        rw [sorkinI3_eq_of_e2_e3 M_79595 L ⟨2, 1, 2, 2⟩ he2 he3 k4_small_79595]
        exact k4_sorkin_79595_e3_1
      · intro he3
        rw [sorkinI3_eq_of_e2_e3 M_79595 L ⟨2, 3, 2, 2⟩ he2 he3 k4_small_79595]
        exact k4_sorkin_79595_e3_3
    cases hM
  · -- (e) Agreement on masked counts {0,1,2,3,4,6} when e2=2, e3=2
    intro L he2 he3 a ha
    rcases List.mem_cons.mp ha with rfl | ha; · exact lawWeightNat_0 L
    rcases List.mem_cons.mp ha with rfl | ha; · exact lawWeightNat_1 L
    rcases List.mem_cons.mp ha with rfl | ha; · rw [lawWeightNat_2, he2]
    rcases List.mem_cons.mp ha with rfl | ha; · rw [lawWeightNat_3, he3]
    rcases List.mem_cons.mp ha with rfl | ha; · rw [lawWeightNat_4, he2]
    rcases List.mem_cons.mp ha with rfl | ha; · rw [lawWeightNat_6, he2, he3]
    cases ha

/-! ### Theorem 8: Explicit Non-Vacuity & Impostor Controls -/

theorem non_vacuity_and_impostor_controls : NonVacuityAndImpostorControlsProp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) k=2 impostor (1,2,2,2) fails on M_10199
    unfold FlagConserved; decide
  · -- (b1) k=3 impostor (2,1,2,2) fails depth 1
    unfold FlagConserved; decide
  · -- (b2) k=3 impostor (1,2,2,2) fails depth 1
    unfold FlagConserved; decide
  · -- (b3) k=3 impostor (2,2,1,2) passes depth 1, fails depth 2
    refine ⟨by unfold FlagConserved; decide, by unfold FlagConserved; decide, by unfold FlagConserved; decide⟩
  · -- (b4) k=3 impostor (2,2,2,3) passes depth 2, fails depth 3
    refine ⟨by unfold FlagConserved; decide, by unfold FlagConserved; decide⟩
  · -- (c) k=4 impostor (2,1,2,2) on M_75606 passes ALL primitive depths yet fails masked flag & Sorkin
    refine ⟨?_, by decide, k4_sorkin_75606_e3_1.2⟩
    intro w hw
    have hpow := Pilot5Pow2.four_squares_mod8_pow2_invariant.2.2 M_75606 4 (Or.inr rfl) ⟨rfl, rfl⟩ ⟨0, by decide⟩ w hw
    exact (hpow.2.2 ⟨2, 1, 2, 2⟩ rfl).2.2.2.2.2
  · -- (d1) Non-orthogonal k=2 table 11347 fails Born flag at depth 1
    unfold FlagConserved; decide
  · -- (d2) Non-orthogonal k=3 table 36459 fails Born flag at depth 1
    unfold FlagConserved; decide
  · -- (d3) Non-orthogonal k=4 table 74217 fails Born flag at depth 1
    unfold FlagConserved; decide

end Pilot5Lock

theorem k3_born_rule_uniqueness_all_8 : AletheiaSpec.K3BornRuleUniquenessAll8Prop :=
  Pilot5Lock.k3_born_rule_uniqueness_all_8

theorem k2_and_k4_locking_and_masked_break : AletheiaSpec.K2AndK4LockingAndMaskedBreakProp :=
  Pilot5Lock.k2_and_k4_locking_and_masked_break

theorem non_vacuity_and_impostor_controls : AletheiaSpec.NonVacuityAndImpostorControlsProp :=
  Pilot5Lock.non_vacuity_and_impostor_controls
