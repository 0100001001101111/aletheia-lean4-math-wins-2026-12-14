import Spec
import Conjectures.Core

open AletheiaSpec
open Pilot5Core

namespace Pilot5Class

/-! ### Weight buckets and fast complete orthogonality search over all 40 canonical columns -/

def weightBucket (k : Nat) : List Vec4 :=
  allCanonCols.filter (fun c => colL1Support c == k)

def checkBucketComplete (k : Nat) : Bool :=
  let b := weightBucket k
  b.all fun c0 =>
    (b.filter fun c1 => vecLexGt c1 c0 && (dot c0 c1 == 0)).all fun c1 =>
      (b.filter fun c2 => vecLexGt c2 c1 && (dot c0 c2 == 0) && (dot c1 c2 == 0)).all fun c2 =>
        (b.filter fun c3 => vecLexGt c3 c2 && (dot c0 c3 == 0) && (dot c1 c3 == 0) && (dot c2 c3 == 0)).all fun c3 =>
          allOrthogonalTernary14.contains (k, matOfCols c0 c1 c2 c3)

theorem checkBucketComplete_1 : checkBucketComplete 1 = true := by decide
theorem checkBucketComplete_2 : checkBucketComplete 2 = true := by decide
theorem checkBucketComplete_3 : checkBucketComplete 3 = true := by decide
theorem checkBucketComplete_4 : checkBucketComplete 4 = true := by decide

theorem mem_tritList_of_isTernary {x : Int} (h : isTernaryEntry x = true) : x ∈ tritList := by
  unfold isTernaryEntry at h
  unfold tritList
  cases h1 : (x == -1) with
  | true =>
    have hx : x = -1 := beq_iff_eq.mp h1
    rw [hx]; exact List.Mem.head _
  | false =>
    rw [h1, Bool.false_or] at h
    cases h2 : (x == 0) with
    | true =>
      have hx : x = 0 := beq_iff_eq.mp h2
      rw [hx]; exact List.Mem.tail _ (List.Mem.head _)
    | false =>
      rw [h2, Bool.false_or] at h
      have hx : x = 1 := beq_iff_eq.mp h
      rw [hx]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

theorem mem_allCanonCols_of_isCanon {v : Vec4} (hv : isCanonTernaryCol v = true) :
    v ∈ allCanonCols := by
  have h1 : isTernaryEntry v.x0 = true ∧ isTernaryEntry v.x1 = true ∧
            isTernaryEntry v.x2 = true ∧ isTernaryEntry v.x3 = true := by
    unfold isCanonTernaryCol at hv
    have ha := Bool.and_eq_true_iff.mp hv
    have hb := Bool.and_eq_true_iff.mp ha.1
    have hc := Bool.and_eq_true_iff.mp hb.1
    have hd := Bool.and_eq_true_iff.mp hc.1
    exact ⟨hd.1, hd.2, hc.2, hb.2⟩
  have h0 := mem_tritList_of_isTernary h1.1
  have h1' := mem_tritList_of_isTernary h1.2.1
  have h2 := mem_tritList_of_isTernary h1.2.2.1
  have h3 := mem_tritList_of_isTernary h1.2.2.2
  unfold allCanonCols
  rw [List.mem_filter]
  refine ⟨?_, hv⟩
  rw [List.mem_flatMap]
  refine ⟨v.x0, h0, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨v.x1, h1', ?_⟩
  rw [List.mem_flatMap]
  refine ⟨v.x2, h2, ?_⟩
  rw [List.mem_map]
  exact ⟨v.x3, h3, rfl⟩

theorem ternary_sq_eq_ofNat_natAbs {x : Int} (hx : isTernaryEntry x = true) :
    x * x = Int.ofNat x.natAbs := by
  have hm := mem_tritList_of_isTernary hx
  cases hm with
  | head => rfl
  | tail _ h2 =>
    cases h2 with
    | head => rfl
    | tail _ h3 =>
      cases h3 with
      | head => rfl
      | tail _ h4 => cases h4

theorem dot_self_eq_colL1Support {v : Vec4} (hv : isCanonTernaryCol v = true) :
    dot v v = Int.ofNat (colL1Support v) := by
  unfold isCanonTernaryCol at hv
  have ha := Bool.and_eq_true_iff.mp hv
  have hb := Bool.and_eq_true_iff.mp ha.1
  have hc := Bool.and_eq_true_iff.mp hb.1
  have hd := Bool.and_eq_true_iff.mp hc.1
  unfold dot colL1Support
  rw [ternary_sq_eq_ofNat_natAbs hd.1, ternary_sq_eq_ofNat_natAbs hd.2,
      ternary_sq_eq_ofNat_natAbs hc.2, ternary_sq_eq_ofNat_natAbs hb.2]
  rfl

theorem gram_of_matOfCols (c0 c1 c2 c3 : Vec4) (k : Int)
    (h : matMul (transpose (matOfCols c0 c1 c2 c3)) (matOfCols c0 c1 c2 c3) = scaleId k) :
    dot c0 c0 = k ∧ dot c1 c1 = k ∧ dot c2 c2 = k ∧ dot c3 c3 = k ∧
    dot c0 c1 = 0 ∧ dot c0 c2 = 0 ∧ dot c0 c3 = 0 ∧
    dot c1 c2 = 0 ∧ dot c1 c3 = 0 ∧ dot c2 c3 = 0 := by
  have hr0 := congrArg Mat4.r0 h
  have hr1 := congrArg Mat4.r1 h
  have hr2 := congrArg Mat4.r2 h
  have hr3 := congrArg Mat4.r3 h
  exact ⟨congrArg Vec4.x0 hr0, congrArg Vec4.x1 hr1, congrArg Vec4.x2 hr2, congrArg Vec4.x3 hr3,
         congrArg Vec4.x1 hr0, congrArg Vec4.x2 hr0, congrArg Vec4.x3 hr0,
         congrArg Vec4.x2 hr1, congrArg Vec4.x3 hr1, congrArg Vec4.x3 hr2⟩

theorem mem_allOrthogonal_of_checkBucket {k : Nat} (hchk : checkBucketComplete k = true)
    {c0 c1 c2 c3 : Vec4}
    (hc0 : c0 ∈ weightBucket k) (hc1 : c1 ∈ weightBucket k)
    (hc2 : c2 ∈ weightBucket k) (hc3 : c3 ∈ weightBucket k)
    (ho1 : vecLexGt c1 c0 = true) (ho2 : vecLexGt c2 c1 = true) (ho3 : vecLexGt c3 c2 = true)
    (hd01 : dot c0 c1 = 0) (hd02 : dot c0 c2 = 0) (hd03 : dot c0 c3 = 0)
    (hd12 : dot c1 c2 = 0) (hd13 : dot c1 c3 = 0) (hd23 : dot c2 c3 = 0) :
    (k, matOfCols c0 c1 c2 c3) ∈ allOrthogonalTernary14 := by
  unfold checkBucketComplete at hchk
  dsimp only at hchk
  have h0 := List.all_eq_true.mp hchk c0 hc0
  have hc1' : c1 ∈ (weightBucket k).filter (fun c1 => vecLexGt c1 c0 && (dot c0 c1 == 0)) := by
    rw [List.mem_filter]
    exact ⟨hc1, Bool.and_eq_true_iff.mpr ⟨ho1, beq_iff_eq.mpr hd01⟩⟩
  have h1 := List.all_eq_true.mp h0 c1 hc1'
  have hc2' : c2 ∈ (weightBucket k).filter (fun c2 => vecLexGt c2 c1 && (dot c0 c2 == 0) && (dot c1 c2 == 0)) := by
    rw [List.mem_filter]
    exact ⟨hc2, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ho2, beq_iff_eq.mpr hd02⟩, beq_iff_eq.mpr hd12⟩⟩
  have h2 := List.all_eq_true.mp h1 c2 hc2'
  have hc3' : c3 ∈ (weightBucket k).filter
      (fun c3 => vecLexGt c3 c2 && (dot c0 c3 == 0) && (dot c1 c3 == 0) && (dot c2 c3 == 0)) := by
    rw [List.mem_filter]
    exact ⟨hc3, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ho3, beq_iff_eq.mpr hd03⟩, beq_iff_eq.mpr hd13⟩,
       beq_iff_eq.mpr hd23⟩⟩
  have h3 := List.all_eq_true.mp h2 c3 hc3'
  exact List.contains_iff_mem.mp h3

/-! ### Explicit BothGramId proofs for all 14 orthogonal ternary matrices -/

theorem all14_bothGram : ∀ pair ∈ allOrthogonalTernary14, BothGramId pair.2 (Int.ofNat pair.1) := by
  intro pair hmem
  unfold allOrthogonalTernary14 at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem; · exact ⟨rfl, rfl⟩
  cases hmem

/-! ### Explicit Signed-Permutation Equivalence Witnesses within k=2, k=3, k=4 -/

def spId : SignedPerm :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, false, false, false, false⟩

def spNegId : SignedPerm :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, true, true, true, true⟩

def spRevColsNeg : SignedPerm :=
  ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, true, true, true, true⟩

def spSwap13_neg123 : SignedPerm :=
  ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, false, true, true, true⟩

def spSwap13_neg0 : SignedPerm :=
  ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, true, false, false, false⟩

def spSignMask (s0 s1 s2 s3 : Bool) : SignedPerm :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, s0, s1, s2, s3⟩

theorem k2_equiv_all : ∀ M ∈ k2Tables, SignedPermEquiv M_10199 M := by
  intro M hM
  unfold k2Tables at hM
  rcases List.mem_cons.mp hM with rfl | hM
  · exact ⟨spId, spId, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · exact ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, false, false, false, false⟩,
           spId, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · exact ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, false, false, false, false⟩,
           spId, rfl, rfl, rfl⟩
  cases hM

theorem k3_equiv_all : ∀ M ∈ k3Tables, SignedPermEquiv M_36671 M := by
  intro M hM
  unfold k3Tables at hM
  rcases List.mem_cons.mp hM with rfl | hM
  · exact ⟨spId, spId, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 37152: bits_l=1 (s0=true), perm_r=[0,3,2,1], signs_r=[1,-1,-1,-1]
    exact ⟨spSignMask true false false false, spSwap13_neg123, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 48128: bits_l=7 (s0=s1=s2=true), perm_r=[0,1,2,3], signs_r=[-1,-1,-1,-1]
    exact ⟨spSignMask true true true false, spNegId, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 49002: bits_l=6 (s1=s2=true), perm_r=[0,3,2,1], signs_r=[-1,1,1,1]
    exact ⟨spSignMask false true true false, spSwap13_neg0, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 65824: bits_l=5 (s0=s2=true), perm_r=[0,3,2,1], signs_r=[1,-1,-1,-1]
    exact ⟨spSignMask true false true false, spSwap13_neg123, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 66530: bits_l=4 (s2=true), perm_r=[0,1,2,3], signs_r=[1,1,1,1]
    exact ⟨spSignMask false false true false, spId, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 72447: bits_l=2 (s1=true), perm_r=[0,3,2,1], signs_r=[-1,1,1,1]
    exact ⟨spSignMask false true false false, spSwap13_neg0, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 72760: bits_l=3 (s0=s1=true), perm_r=[0,1,2,3], signs_r=[-1,-1,-1,-1]
    exact ⟨spSignMask true true false false, spNegId, rfl, rfl, rfl⟩
  cases hM

theorem k4_equiv_all : ∀ M ∈ k4Tables, SignedPermEquiv M_75606 M := by
  intro M hM
  unfold k4Tables at hM
  rcases List.mem_cons.mp hM with rfl | hM
  · exact ⟨spId, spId, rfl, rfl, rfl⟩
  rcases List.mem_cons.mp hM with rfl | hM
  · -- 79595: bits_l=1 (s0=true), perm_r=[3,2,1,0], signs_r=[-1,-1,-1,-1]
    exact ⟨spSignMask true false false false, spRevColsNeg, rfl, rfl, rfl⟩
  cases hM

/-! ### Theorem 5: Complete Exhaustive Classification of Orthogonal Ternary 4x4 Matrices -/

theorem finite_ternary_orthogonality_classification : FiniteTernaryOrthogonalityClassificationProp := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, all14_bothGram, k2_equiv_all, k3_equiv_all, k4_equiv_all⟩
  intro c0 c1 c2 c3 k hc0 hc1 hc2 hc3 ho1 ho2 ho3 hk
  constructor
  · intro hgram
    have hg := gram_of_matOfCols c0 c1 c2 c3 (Int.ofNat k) hgram
    have hb0 : c0 ∈ weightBucket k := by
      unfold weightBucket; rw [List.mem_filter]
      refine ⟨mem_allCanonCols_of_isCanon hc0, beq_iff_eq.mpr ?_⟩
      exact Int.ofNat.inj ((dot_self_eq_colL1Support hc0).symm.trans hg.1)
    have hb1 : c1 ∈ weightBucket k := by
      unfold weightBucket; rw [List.mem_filter]
      refine ⟨mem_allCanonCols_of_isCanon hc1, beq_iff_eq.mpr ?_⟩
      exact Int.ofNat.inj ((dot_self_eq_colL1Support hc1).symm.trans hg.2.1)
    have hb2 : c2 ∈ weightBucket k := by
      unfold weightBucket; rw [List.mem_filter]
      refine ⟨mem_allCanonCols_of_isCanon hc2, beq_iff_eq.mpr ?_⟩
      exact Int.ofNat.inj ((dot_self_eq_colL1Support hc2).symm.trans hg.2.2.1)
    have hb3 : c3 ∈ weightBucket k := by
      unfold weightBucket; rw [List.mem_filter]
      refine ⟨mem_allCanonCols_of_isCanon hc3, beq_iff_eq.mpr ?_⟩
      exact Int.ofNat.inj ((dot_self_eq_colL1Support hc3).symm.trans hg.2.2.2.1)
    have hchk : checkBucketComplete k = true := by
      rcases hk with rfl | rfl | rfl | rfl
      · exact checkBucketComplete_1
      · exact checkBucketComplete_2
      · exact checkBucketComplete_3
      · exact checkBucketComplete_4
    exact mem_allOrthogonal_of_checkBucket hchk hb0 hb1 hb2 hb3 ho1 ho2 ho3
      hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2.1
      hg.2.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.2.2
  · intro hmem
    exact (all14_bothGram (k, matOfCols c0 c1 c2 c3) hmem).1

end Pilot5Class

theorem finite_ternary_orthogonality_classification : AletheiaSpec.FiniteTernaryOrthogonalityClassificationProp :=
  Pilot5Class.finite_ternary_orthogonality_classification
