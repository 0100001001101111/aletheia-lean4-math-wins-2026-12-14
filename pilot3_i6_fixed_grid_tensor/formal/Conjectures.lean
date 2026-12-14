import Spec
import Conjectures.Det
import Conjectures.Bounds
import Conjectures.Rigidity

/-!
# Certified Headline Theorems for Pilot 3 (`I_6` Arithmetic Tensor Rigidity)

All six locked theorems from `Spec.lean` proved in standalone zero-Mathlib Lean 4.36.0 (`import Init`):
1. `two_block_baseline`: All-`L` (`L ≥ 2`) two-block rank-2 construction on `I_6` attaining `4 L^2 + 2`.
2. `i7_obstruction`: Exact `I_7` cleared-denominator impossibility for all `L ≥ 11` and any rational rank-≤2 matrix.
3. `i6_global_optimality`: Exact global optimality `frobSq e ≥ 4 L^2 + 2` on `I_6` for ALL `L ≥ 15` and ALL rational rank-≤2 matrices (even without assuming `|e_{ij}| ≤ L`).
4. `i6_pow2_corollary`: Direct resolution of Codex Arena #4 for all `L = 2^s`, `s ≥ 4`.
5. `i6_exact_rigidity`: Exact structural characterization `e = L Z - Z^2` (`frobSq Z = 4`, `frobSq (Z^2) = 2`) for every equality witness (`L ≥ 15`).
6. `non_vacuity_control`: Explicit `L = 16` tightness witness (`frobSq e = 1026`).
-/

open AletheiaSpec

private theorem pow2_ge_16 : ∀ s : Nat, s ≥ 4 → 2 ^ s ≥ 16 := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; decide
    · have hk4 : k ≥ 4 := by omega
      have h1 := ih hk4
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega

private def tbUNat (L : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, 1 => L
  | 0, 2 => L * L
  | 1, 3 => 1
  | 1, 4 => L
  | 1, 5 => L * L
  | _, _ => 0

private def tbVNat (L : Int) : Nat → Nat → Int
  | 0, 0 => L * L
  | 0, 1 => L
  | 0, 2 => 1
  | 1, 3 => L * L
  | 1, 4 => L
  | 1, 5 => 1
  | _, _ => 0

private def tbPNat (L : Int) : Nat → Nat → Int
  | 1, 0 => -1
  | 2, 0 => -L
  | 2, 1 => -1
  | 4, 3 => -1
  | 5, 3 => -L
  | 5, 4 => -1
  | _, _ => 0

private def tbENat (L : Int) : Nat → Nat → Int
  | 0, 1 => -L
  | 0, 2 => -1
  | 1, 2 => -L
  | 3, 4 => -L
  | 3, 5 => -1
  | 4, 5 => -L
  | _, _ => 0

private def tbU (L : Int) : Mat 6 2 := fun i k => tbUNat L k.val i.val
private def tbV (L : Int) : Mat 2 6 := fun k j => tbVNat L k.val j.val
private def tbP (L : Int) : Mat 6 6 := fun i j => tbPNat L i.val j.val
private def tbE (L : Int) : Mat 6 6 := fun i j => tbENat L i.val j.val

private theorem tb_decomp_nat (L : Int) (i j : Nat) (hi : i < 6) (hj : j < 6) :
    L * L * (if i = j then 1 else 0) =
    (tbUNat L 0 i * tbVNat L 0 j + tbUNat L 1 i * tbVNat L 1 j) + L * L * L * tbPNat L i j + tbENat L i j := by
  have hL4 : L * L * (L * L) = L * L * L * L := (Int.mul_assoc (L * L) L L).symm
  have hL3 : L * (L * L) = L * L * L := (Int.mul_assoc L L L).symm
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
    simp [tbUNat, tbVNat, tbPNat, tbENat, hL4, hL3, Int.mul_neg]; try omega

private theorem tb_decomp_row (L : Int) (i j : Fin 6) :
    L * L * matId 6 i j = matMul (tbU L) (tbV L) i j + L * L * L * tbP L i j + tbE L i j := by
  have hUV : matMul (tbU L) (tbV L) i j =
      tbUNat L 0 i.val * tbVNat L 0 j.val + tbUNat L 1 i.val * tbVNat L 1 j.val := by
    simp only [matMul, sumFin, Fin.castSucc_mk, Int.zero_add, tbU, tbV]
  rw [hUV]
  exact tb_decomp_nat L i.val j.val i.isLt j.isLt

private theorem tb_bound (L : Int) (hL : L ≥ 2) (i j : Fin 6) :
    -L ≤ tbE L i j ∧ tbE L i j ≤ L := by
  show -L ≤ tbENat L i.val j.val ∧ tbENat L i.val j.val ≤ L
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
    simp only [tbENat]; omega

private theorem tb_frob (L : Int) : frobSq (tbE L) = 4 * L * L + 2 := by
  have hr : ∀ i : Fin 6, sumFin 6 (fun j => tbE L i j * tbE L i j) =
      tbENat L i.val 0 * tbENat L i.val 0 +
      tbENat L i.val 1 * tbENat L i.val 1 +
      tbENat L i.val 2 * tbENat L i.val 2 +
      tbENat L i.val 3 * tbENat L i.val 3 +
      tbENat L i.val 4 * tbENat L i.val 4 +
      tbENat L i.val 5 * tbENat L i.val 5 := fun _ => by
    simp only [sumFin, Fin.castSucc_mk, Int.zero_add, tbE]
  have h0 : sumFin 6 (fun j => tbE L ⟨0, by decide⟩ j * tbE L ⟨0, by decide⟩ j) = L * L + 1 := by
    rw [hr]; simp [tbENat, Int.neg_mul_neg]
  have h1 : sumFin 6 (fun j => tbE L ⟨1, by decide⟩ j * tbE L ⟨1, by decide⟩ j) = L * L := by
    rw [hr]; simp [tbENat, Int.neg_mul_neg]
  have h2 : sumFin 6 (fun j => tbE L ⟨2, by decide⟩ j * tbE L ⟨2, by decide⟩ j) = 0 := by
    rw [hr]; simp [tbENat]
  have h3 : sumFin 6 (fun j => tbE L ⟨3, by decide⟩ j * tbE L ⟨3, by decide⟩ j) = L * L + 1 := by
    rw [hr]; simp [tbENat, Int.neg_mul_neg]
  have h4 : sumFin 6 (fun j => tbE L ⟨4, by decide⟩ j * tbE L ⟨4, by decide⟩ j) = L * L := by
    rw [hr]; simp [tbENat, Int.neg_mul_neg]
  have h5 : sumFin 6 (fun j => tbE L ⟨5, by decide⟩ j * tbE L ⟨5, by decide⟩ j) = 0 := by
    rw [hr]; simp [tbENat]
  have htot : frobSq (tbE L) =
      sumFin 6 (fun j => tbE L ⟨0, by decide⟩ j * tbE L ⟨0, by decide⟩ j) +
      sumFin 6 (fun j => tbE L ⟨1, by decide⟩ j * tbE L ⟨1, by decide⟩ j) +
      sumFin 6 (fun j => tbE L ⟨2, by decide⟩ j * tbE L ⟨2, by decide⟩ j) +
      sumFin 6 (fun j => tbE L ⟨3, by decide⟩ j * tbE L ⟨3, by decide⟩ j) +
      sumFin 6 (fun j => tbE L ⟨4, by decide⟩ j * tbE L ⟨4, by decide⟩ j) +
      sumFin 6 (fun j => tbE L ⟨5, by decide⟩ j * tbE L ⟨5, by decide⟩ j) := by
    simp only [frobSq, sumFin, Fin.castSucc_mk, Int.zero_add]
  rw [htot, h0, h1, h2, h3, h4, h5]
  have h4L : 4 * L * L = L * L + L * L + L * L + L * L := by rw [Int.mul_assoc]; omega
  omega

theorem two_block_baseline : AletheiaSpec.TwoBlockBaselineProp := by
  intro L hL
  exact ⟨tbU L, tbV L, tbP L, tbE L, tb_decomp_row L, tb_bound L hL, tb_frob L⟩

theorem i7_obstruction : AletheiaSpec.I7ObstructionProp := by
  intro L hL d U V B Ptilde e hd hB hdecomp he
  exact Pilot3.i7_obstruction_core L hL d U V B Ptilde e hd hB hdecomp he

theorem i6_global_optimality : AletheiaSpec.I6GlobalOptimalityProp := by
  intro L hL d U V B Ptilde e hd hB hdecomp
  if hge : frobSq e ≥ 4 * L * L + 2 then
    exact hge
  else
    have hle : frobSq e ≤ 4 * L * L + 2 := by omega
    rcases Pilot3.i6_core_rigidity L hL d U V B Ptilde e hd hB hdecomp hle with ⟨Z, _, hZ2, _, hfrob⟩
    omega

theorem i6_pow2_corollary : AletheiaSpec.I6Pow2CorollaryProp := by
  intro s hs L U V Ptilde e hdecomp _
  have hL : L ≥ 15 := by
    have h16 : 2 ^ s ≥ 16 := pow2_ge_16 s hs
    have h16' : Int.ofNat (2 ^ s) ≥ 16 := Int.ofNat_le.mpr h16
    show Int.ofNat (2 ^ s) ≥ 15
    omega
  exact i6_global_optimality L hL 1 U V (matMul U V) Ptilde e (by decide)
    (fun i j => Int.one_mul _) hdecomp

theorem i6_exact_rigidity : AletheiaSpec.I6ExactRigidityProp := by
  intro L hL d U V B Ptilde e hd hB hdecomp heq
  rcases Pilot3.i6_core_rigidity L hL d U V B Ptilde e hd hB hdecomp (by omega) with
    ⟨Z, hZ4, _, heform, hfrob⟩
  refine ⟨Z, hZ4, ?_, heform⟩
  omega

theorem non_vacuity_control : AletheiaSpec.NonVacuityControlProp := by
  rcases two_block_baseline 16 (by omega) with ⟨U, V, Ptilde, e, hdecomp, hbound, hfrob⟩
  exact ⟨U, V, Ptilde, e, hdecomp, hbound, hfrob⟩
