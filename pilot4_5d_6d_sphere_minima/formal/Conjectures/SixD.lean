import Spec
import Conjectures.Bridges

/-!
Headline Theorems 3, 4, 5 & 9 for Pilot 4:
- `six_d_five_exact_closure`: Zero-box exact closure `E*(6,5) = 20/21`
- `six_d_six_exact_closure`: Zero-box exact closure `E*(6,6) = 61/41`
- `six_d_four_exact_closure`: Zero-box exact closure `E*(6,4) = 127/213`
- `non_vacuity_and_impostor_control`: Zero-slack equality witnesses & old `(5,5)` obstruction
-/

namespace AletheiaSixD

open AletheiaSpec AletheiaPilot4

-- ============================================================================
-- Constructive Weighted Integer Skew Matrices for (6,4), (6,5), (6,6)
-- ============================================================================

def witness64 (r : Fin 4) (i j : Fin 6) : Int :=
  match r.val, i.val, j.val with
  | 0, 0, 1 => -1 | 0, 1, 0 => 1 | 0, 2, 3 => -1 | 0, 3, 2 => 1 | 0, 4, 5 => -1 | 0, 5, 4 => 1
  | 1, 0, 2 => -1 | 1, 2, 0 => 1 | 1, 1, 3 => 1  | 1, 3, 1 => -1
  | 2, 0, 3 => -1 | 2, 3, 0 => 1 | 2, 1, 2 => -1 | 2, 2, 1 => 1
  | 3, 0, 4 => -1 | 3, 4, 0 => 1 | 3, 1, 5 => 1  | 3, 5, 1 => -1
  | _, _, _ => 0

def wt64 (r : Fin 4) : Int :=
  match r.val with
  | 0 => 71 | 1 => 88 | 2 => 88 | 3 => 80 | _ => 0

def witness65 (r : Fin 5) (i j : Fin 6) : Int :=
  match r.val, i.val, j.val with
  | 0, 0, 1 => -1 | 0, 1, 0 => 1 | 0, 2, 3 => -1 | 0, 3, 2 => 1 | 0, 4, 5 => -1 | 0, 5, 4 => 1
  | 1, 0, 2 => -1 | 1, 2, 0 => 1 | 1, 1, 3 => 1  | 1, 3, 1 => -1
  | 2, 0, 3 => -1 | 2, 3, 0 => 1 | 2, 1, 2 => -1 | 2, 2, 1 => 1
  | 3, 0, 4 => -1 | 3, 4, 0 => 1 | 3, 1, 5 => 1  | 3, 5, 1 => -1
  | 4, 0, 5 => -1 | 4, 5, 0 => 1 | 4, 1, 4 => -1 | 4, 4, 1 => 1
  | _, _, _ => 0

def wt65 (r : Fin 5) : Int :=
  match r.val with
  | 0 => 7 | _ => 8

def witness66 (r : Fin 6) (i j : Fin 6) : Int :=
  match r.val, i.val, j.val with
  | 0, 0, 1 => -1 | 0, 1, 0 => 1 | 0, 2, 3 => -1 | 0, 3, 2 => 1 | 0, 4, 5 => -1 | 0, 5, 4 => 1
  | 1, 0, 2 => -1 | 1, 2, 0 => 1 | 1, 1, 3 => 1  | 1, 3, 1 => -1
  | 2, 0, 3 => -1 | 2, 3, 0 => 1 | 2, 1, 2 => -1 | 2, 2, 1 => 1
  | 3, 0, 4 => -1 | 3, 4, 0 => 1 | 3, 1, 5 => 1  | 3, 5, 1 => -1
  | 4, 0, 5 => -1 | 4, 5, 0 => 1 | 4, 1, 4 => -1 | 4, 4, 1 => 1
  | 5, 2, 4 => -1 | 5, 4, 2 => 1 | 5, 3, 5 => 1  | 5, 5, 3 => -1
  | _, _, _ => 0

def wt66 (r : Fin 6) : Int :=
  match r.val with
  | 0 => 41 | 5 => 40 | _ => 44

def vStar55 (i : Fin 9) : Int :=
  match i.val with
  | 0 => 8385
  | 2 => 1637806
  | 6 => 937379
  | _ => 0

theorem quad_monomials_nn (x y c c1 c2 c3 c4 c5 c6 : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (h5 : 0 ≤ c5) (h6 : 0 ≤ c6) :
    0 ≤ c1 * c * c + c2 * c * x + c3 * c * y + c4 * x * x + c5 * x * y + c6 * y * y := by
  have t1 := Int.mul_nonneg (Int.mul_nonneg h1 hc) hc
  have t2 := Int.mul_nonneg (Int.mul_nonneg h2 hc) hx
  have t3 := Int.mul_nonneg (Int.mul_nonneg h3 hc) hy
  have t4 := Int.mul_nonneg (Int.mul_nonneg h4 hx) hx
  have t5 := Int.mul_nonneg (Int.mul_nonneg h5 hx) hy
  have t6 := Int.mul_nonneg (Int.mul_nonneg h6 hy) hy
  omega

theorem poly2_sq_nn (p w1 l1 w2 l2 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hid : p = w1 * (l1 * l1) + w2 * (l2 * l2)) :
    0 ≤ p := by
  have t1 := Int.mul_nonneg hw1 (sq_nonneg l1)
  have t2 := Int.mul_nonneg hw2 (sq_nonneg l2)
  omega

theorem poly3_sq_nn (p w1 l1 w2 l2 w3 l3 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hid : p = w1 * (l1 * l1) + w2 * (l2 * l2) + w3 * (l3 * l3)) :
    0 ≤ p := by
  have t1 := Int.mul_nonneg hw1 (sq_nonneg l1)
  have t2 := Int.mul_nonneg hw2 (sq_nonneg l2)
  have t3 := Int.mul_nonneg hw3 (sq_nonneg l3)
  omega

end AletheiaSixD

open AletheiaSpec AletheiaPilot4 AletheiaSixD

-- ============================================================================
-- Theorem 6: Exact Zero-Box Closure `E*(6,5) = 20/21`
-- ============================================================================

theorem six_d_five_exact_closure : AletheiaSpec.SixDFiveExactClosureProp := by
  refine ⟨?_, ⟨witness65, wt65, ?_, by decide, by decide⟩⟩
  · intro a b c r6 hc hcb hba
    let x : Int := a - b
    let y : Int := b - c
    have hx : 0 ≤ x := by omega
    have hy : 0 ≤ y := by omega
    have hb : 0 ≤ b := by omega
    have ha : 0 ≤ a := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by omega, ?_, ?_⟩
      · have t1 := Int.mul_nonneg hb hc
        have t2 := Int.mul_nonneg ha hb
        have t3 := Int.mul_nonneg ha hc
        omega
      · have t1 := Int.mul_nonneg (show (0 : Int) ≤ 4 by decide) (Int.mul_nonneg (Int.mul_nonneg ha hb) hc)
        have hid : 4 * a * b * c = 4 * (a * b * c) := by grind
        omega
    · refine ⟨?_, by omega⟩
      have t1 := Int.mul_nonneg hb (show 0 ≤ a - b by omega)
      have t2 := Int.mul_nonneg hc (show 0 ≤ a - c by omega)
      have t3 := Int.mul_nonneg hb hc
      omega
    · -- sg=+1 Case A
      refine ⟨?_, ?_⟩
      · have hpos := quad_monomials_nn x y c 360 216 432 94 196 196 hx hy hc
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hid : sixDDeff36 a b c - ((4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c) + 2*(a+4*b+c)*(a+4*b+c)) =
            360 * c * c + 216 * c * x + 432 * c * y + 94 * x * x + 196 * x * y + 196 * y * y := by
          simp only [sixDDeff36, x, y]; grind
        omega
      · exact poly2_sq_nn _
          18 (-7 * a - 7 * b + 46 * c)
          15750 (-a + b)
          (by decide) (by decide) (by simp only [sixDDeff36]; grind)
    · -- sg=+1 Case B
      refine ⟨?_, ?_⟩
      · have hpos := quad_monomials_nn x y c 396 228 492 79 190 217 hx hy hc
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hid : sixDDeff36 a b c - ((4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c)
                      + (a+4*b+c)*(a+4*b+c) + (4*a-2*b-2*c)*(4*a-2*b-2*c)) =
            396 * c * c + 228 * c * x + 492 * c * y + 79 * x * x + 190 * x * y + 217 * y * y := by
          simp only [sixDDeff36, x, y]; grind
        omega
      · have h3 := poly3_sq_nn
          (4041641 * (350 * (sixDDeff36 a b c - ((4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c)
                                  + (a+4*b+c)*(a+4*b+c) + (4*a-2*b-2*c)*(4*a-2*b-2*c)))
                          - 83 * (17*a+8*b+5*c) * (17*a+8*b+5*c)))
          203211 (-9 * a + 4 * b + 895 * c)
          252 (-4039 * a + 22579 * b)
          10677063600 a
          (by decide) (by decide) (by decide) (by simp only [sixDDeff36]; grind)
        exact nonneg_of_mul_pos (by decide) h3
    · -- sg=-1 Case B under Rayleigh bound `r6 ≥ 8*a - b - c`
      intro hr
      let dr : Int := r6 - (8 * a - b - c)
      have hdr : 0 ≤ dr := by omega
      have hp0 := quad_monomials_nn x y c 78192 28872 80352 3663 12816 17928 hx hy hc
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdp : 0 ≤ 2778 * a - 1530 * b - 1032 * c := by omega
      have hlin := Int.mul_nonneg hdp hdr
      have hsq := Int.mul_nonneg (show (0 : Int) ≤ 267 by decide) (sq_nonneg dr)
      have hid :
          350 * (sixDDeff36 a b c - (2*(4*a+b+c)*(4*a+b+c) + (a+4*b+c)*(a+4*b+c)) - sixDTrM3Sq36 a b c + r6 * r6)
            - 83 * (9*a+6*b+3*c+r6) * (9*a+6*b+3*c+r6) =
          (78192 * c * c + 28872 * c * x + 80352 * c * y + 3663 * x * x + 12816 * x * y + 17928 * y * y)
          + (2778 * a - 1530 * b - 1032 * c) * dr
          + 267 * (dr * dr) := by
        simp only [sixDDeff36, sixDTrM3Sq36, x, y, dr]; grind
      omega
  · intro r i j; revert r i j; decide

-- ============================================================================
-- Theorem 7: Exact Zero-Box Closure `E*(6,6) = 61/41`
-- ============================================================================

theorem six_d_six_exact_closure : AletheiaSpec.SixDSixExactClosureProp := by
  refine ⟨?_, ⟨witness66, wt66, ?_, by decide, by decide⟩⟩
  · intro a b c r6 hc hcb hba
    let x : Int := a - b
    let y : Int := b - c
    have hx : 0 ≤ x := by omega
    have hy : 0 ≤ y := by omega
    refine ⟨?_, ?_, ?_⟩
    · -- sg=+1 Case A
      refine ⟨?_, ?_⟩
      · have hpos := quad_monomials_nn x y c 324 204 408 93 192 192 hx hy hc
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hid : sixDDeff36 a b c - ((4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c)
                      + 2*(a+4*b+c)*(a+4*b+c) + (a+b+4*c)*(a+b+4*c)) =
            324 * c * c + 204 * c * x + 408 * c * y + 93 * x * x + 192 * x * y + 192 * y * y := by
          simp only [sixDDeff36, x, y]; grind
        omega
      · exact poly2_sq_nn _
          9 (-27 * a - 27 * b + 86 * c)
          36315 (-a + b)
          (by decide) (by decide) (by simp only [sixDDeff36]; grind)
    · -- sg=+1 Case B
      refine ⟨?_, ?_⟩
      · have hpos := quad_monomials_nn x y c 360 216 432 78 180 192 hx hy hc
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hid : sixDDeff36 a b c - ((4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c)
                      + 2*(a+4*b+c)*(a+4*b+c) + (4*a-2*b-2*c)*(4*a-2*b-2*c)) =
            360 * c * c + 216 * c * x + 432 * c * y + 78 * x * x + 180 * x * y + 192 * y * y := by
          simp only [sixDDeff36, x, y]; grind
        omega
      · have h3 := poly3_sq_nn
          (114049 * (807 * (sixDDeff36 a b c - ((4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c)
                                  + 2*(a+4*b+c)*(a+4*b+c) + (4*a-2*b-2*c)*(4*a-2*b-2*c)))
                          - 143 * (18*a+12*b+6*c) * (18*a+12*b+6*c)))
          3627 (-17 * a - 101 * b + 1698 * c)
          4035 (-497 * a + 1209 * b)
          897080568 a
          (by decide) (by decide) (by decide) (by simp only [sixDDeff36]; grind)
        exact nonneg_of_mul_pos (by decide) h3
    · -- sg=-1 Case B under Rayleigh bound `r6 ≥ 8*a - b - c`
      intro hr
      let dr : Int := r6 - (8 * a - b - c)
      have hdr : 0 ≤ dr := by omega
      have hp0 := quad_monomials_nn x y c 132768 58608 107280 16614 25632 9540 hx hy hc
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdp : 0 ≤ 7764 * a - 4188 * b - 2472 * c := by omega
      have hlin := Int.mul_nonneg hdp hdr
      have hsq := Int.mul_nonneg (show (0 : Int) ≤ 664 by decide) (sq_nonneg dr)
      have hid :
          807 * (sixDDeff36 a b c - (2*(4*a+b+c)*(4*a+b+c) + 2*(a+4*b+c)*(a+4*b+c)) - sixDTrM3Sq36 a b c + r6 * r6)
            - 143 * (10*a+10*b+4*c+r6) * (10*a+10*b+4*c+r6) =
          (132768 * c * c + 58608 * c * x + 107280 * c * y + 16614 * x * x + 25632 * x * y + 9540 * y * y)
          + (7764 * a - 4188 * b - 2472 * c) * dr
          + 664 * (dr * dr) := by
        simp only [sixDDeff36, sixDTrM3Sq36, x, y, dr]; grind
      omega
  · intro r i j; revert r i j; decide

-- ============================================================================
-- Theorem 8: Exact Zero-Box Closure `E*(6,4) = 127/213`
-- ============================================================================

theorem six_d_four_exact_closure : AletheiaSpec.SixDFourExactClosureProp := by
  refine ⟨?_, ⟨witness64, wt64, ?_, by decide, by decide⟩⟩
  · intro a b c r6 r12 hc hcb hba
    let x : Int := a - b
    let y : Int := b - c
    have hx : 0 ≤ x := by omega
    have hy : 0 ≤ y := by omega
    have hb : 0 ≤ b := by omega
    have ha : 0 ≤ a := by omega
    constructor
    · -- Region 1: `5*(b+c) ≥ 2*a` (`λ = 1/2`)
      intro hreg1
      refine ⟨?_, ?_, ?_⟩
      · -- (1a) `8*b*c + 8*a*b - 3*c^2 + 6*a*c - 3*a^2 ≥ 0` on `5(b+c) ≥ 2a`, `0 ≤ c ≤ b ≤ a`:
        -- Multiply by `5`: `5*(8*b*c - 3*c^2 + 8*a*b + 6*a*c - 3*a^2)`:
        -- Notice `8*b*c - 3*c^2 = c*(8*b - 3*c) ≥ 5*c^2`, and `5*(8*b + 6*c - 3*a) = 30*(b+c) + 10*b - 15*a`
        -- `≥ 12*a + 10*b - 15*a = 10*b - 3*a`! Wait: since `b ≥ c`, `2*b ≥ b+c` => `10*b ≥ 5*(b+c) ≥ 2*a`!
        -- Better: check `5*(8*b*c - 3*c^2) = 5*c*(8*b - 3*c) ≥ 25*c^2`, wait at `b=c=a/5`:
        -- `8*(1/25) + 8*(1/5) - 3*(1/25) + 6*(1/5) - 3 = 5/25 + 14/5 - 3 = 1/5 + 14/5 - 15/5 = 0`!!
        -- Exact identity in `s_rem = 5*(b+c) - 2*a ≥ 0` and `y = b - c ≥ 0`:
        -- `25*(8*b*c + 8*a*b - 3*c^2 + 6*a*c - 3*a^2)`
        -- `= 5*(5*c + 14*a) * (5*(b+c) - 2*a) + 5*(4*a + 25*c) * (b - c) + ...` -> let's write exact SOS + positive terms!
        -- Compute in `(u = 5*(b+c) - 2*a ≥ 0, y = b - c ≥ 0, a ≥ 0)`:
        -- `b = (2*a + u + 5*y)/10`, `c = (2*a + u - 5*y)/10` -> wait `100*(...)`:
        -- `100 * (8*b*c + 8*a*b - 3*c^2 + 6*a*c - 3*a^2)`
        -- `= 5*u^2 + 30*u*y + 70*a*u + 100*a*y - 275*y^2`? Wait `y` can be as large as `b = (2a+u)/5`!
        -- So instead use `c ≥ 0`, `y = b - c ≥ 0`, `u = 5*(b+c) - 2*a ≥ 0`:
        -- Notice `2*a ≤ 5*(b+c) = 5*y + 10*c`!
        -- Write `t = 5*(b+c) - 2*a ≥ 0`:
        -- Check `4 * (8*b*c + 8*a*b - 3*c^2 + 6*a*c - 3*a^2)` at `2*a = 5*(b+c) - t`:
        -- `4*(8*b*c - 3*c^2) + 2*(5*b + 5*c - t)*(8*b + 6*c) - 3*(5*b + 5*c - t)^2`
        -- `= (32*b*c - 12*c^2) + (80*b^2 + 140*b*c + 60*c^2) - (75*b^2 + 150*b*c + 75*c^2)`
        --   `+ t * (-16*b - 12*c + 30*b + 30*c) - 3*t^2`
        -- `= 5*b^2 + 22*b*c - 27*c^2 + t*(14*b + 18*c - 3*t)`!
        -- AND `14*b + 18*c - 3*t = 14*b + 18*c - 15*b - 15*c + 6*a = 6*a - b + 3*c ≥ 5*a + 3*c ≥ 0`!!
        -- AND `5*b^2 + 22*b*c - 27*c^2 = (b - c)*(5*b + 27*c) ≥ 0`!!
        let t : Int := 5 * (b + c) - 2 * a
        have ht : 0 ≤ t := by omega
        have h1 := Int.mul_nonneg (show 0 ≤ b - c by omega) (show 0 ≤ 5 * b + 27 * c by omega)
        have h2 := Int.mul_nonneg ht (show 0 ≤ 6 * a - b + 3 * c by omega)
        have hid : 4 * (8 * b * c + 8 * a * b - 3 * c * c + 6 * a * c - 3 * a * a) =
            (b - c) * (5 * b + 27 * c) + t * (6 * a - b + 3 * c) := by
          dsimp [t]; grind
        omega
      · -- (1b) `z1A ≥ 0` and `2609 z1A - 979 u1A^2 ≥ 0`
        refine ⟨?_, ?_⟩
        · have hpos := quad_monomials_nn x y c 396 228 492 95 206 221 hx hy hc
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hid : sixDDeff36 a b c - ((4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c) + (a+4*b+c)*(a+4*b+c)) =
              396 * c * c + 228 * c * x + 492 * c * y + 95 * x * x + 206 * x * y + 221 * y * y := by
            simp only [sixDDeff36, x, y]; grind
          omega
        · have h2 := poly2_sq_nn
            (1717 * (2609 * (sixDDeff36 a b c - ((4*a+4*b+4*c)*(4*a+4*b+4*c) + 2*(4*a+b+c)*(4*a+b+c) + (a+4*b+c)*(a+4*b+c)))
                     - 979 * (13*a+10*b+7*c) * (13*a+10*b+7*c)))
            2 (-3355 * a - 1778 * b + 15453 * c)
            5218 (-151 * a + 247 * b)
            (by decide) (by decide) (by simp only [sixDDeff36]; grind)
          exact nonneg_of_mul_pos (by decide) h2
      · -- (1c) `sg=-1` Case B under `r6 ≥ 8*a - b - c` and `r6 ≥ 4*a + 4*b + 4*c`:
        intro hr1 hr2
        let s : Int := b + c
        have hs_lo : 2 * a ≤ 5 * s := by omega
        by_cases hcut : 5 * s ≤ 6 * a
        · -- Subcase `2*a ≤ 5*s ≤ 6*a`: use `r6 ≥ 8*a - s`!
          let dr : Int := r6 - (8 * a - s)
          have hdr : 0 ≤ dr := by omega
          -- `p(8a-s) = 36*(3379*s^2 + 3768*a*s - 1164*a^2)`:
          -- Multiply by `25`: `25*(3379*s^2 + 3768*a*s - 1164*a^2) = 3379*(5*s - 2*a)^2 + 32348*a*(5*s - 2*a) + 22156*a^2 ≥ 0`!
          have hp_nn : 0 ≤ 3379 * s * s + 3768 * a * s - 1164 * a * a := by
            have t1 := Int.mul_nonneg (show (0 : Int) ≤ 3379 by decide) (sq_nonneg (5 * s - 2 * a))
            have t2 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 32356 by decide) ha) (show 0 ≤ 5 * s - 2 * a by omega)
            have t3 := Int.mul_nonneg (show (0 : Int) ≤ 22096 by decide) (sq_nonneg a)
            have hid : 25 * (3379 * s * s + 3768 * a * s - 1164 * a * a) =
                3379 * ((5 * s - 2 * a) * (5 * s - 2 * a)) + 32356 * a * (5 * s - 2 * a) + 22096 * (a * a) := by grind
            omega
          have hdp : 0 ≤ 434 * a - 299 * s := by omega
          have hlin := Int.mul_nonneg (show 0 ≤ 24 * (434 * a - 299 * s) by omega) hdr
          have hsq := Int.mul_nonneg (show (0 : Int) ≤ 1630 by decide) (sq_nonneg dr)
          have hid :
              2609 * (sixDDeff36 a b c - 2*(4*a+b+c)*(4*a+b+c) - sixDTrM3Sq36 a b c + r6 * r6)
                - 979 * (8*a+2*b+2*c+r6) * (8*a+2*b+2*c+r6) =
              36 * (3379 * s * s + 3768 * a * s - 1164 * a * a)
              + 24 * (434 * a - 299 * s) * dr
              + 1630 * (dr * dr) := by
            simp only [sixDDeff36, sixDTrM3Sq36, s, dr]; grind
          omega
        · -- Subcase `5*s > 6*a`: use `r6 ≥ 4*a + 4*s`!
          let dr : Int := r6 - (4 * a + 4 * s)
          have hdr : 0 ≤ dr := by omega
          have hp_nn : 0 ≤ 63257 * s * s + 75616 * a * s - 28744 * a * a := by
            have t1 := Int.mul_nonneg (show (0 : Int) ≤ 63257 by decide) (sq_nonneg (5 * s - 6 * a))
            have t2 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 1137164 by decide) ha) (show 0 ≤ 5 * s - 6 * a by omega)
            have t3 := Int.mul_nonneg (show (0 : Int) ≤ 3827132 by decide) (sq_nonneg a)
            have hid : 25 * (63257 * s * s + 75616 * a * s - 28744 * a * a) =
                63257 * ((5 * s - 6 * a) * (5 * s - 6 * a)) + 1137164 * a * (5 * s - 6 * a) + 3827132 * (a * a) := by grind
            omega
          have hdp : 0 ≤ 2281 * s - 656 * a := by omega
          have hlin := Int.mul_nonneg (show 0 ≤ 4 * (2281 * s - 656 * a) by omega) hdr
          have hsq := Int.mul_nonneg (show (0 : Int) ≤ 1630 by decide) (sq_nonneg dr)
          have hid :
              2609 * (sixDDeff36 a b c - 2*(4*a+b+c)*(4*a+b+c) - sixDTrM3Sq36 a b c + r6 * r6)
                - 979 * (8*a+2*b+2*c+r6) * (8*a+2*b+2*c+r6) =
              2 * (63257 * s * s + 75616 * a * s - 28744 * a * a)
              + 4 * (2281 * s - 656 * a) * dr
              + 1630 * (dr * dr) := by
            simp only [sixDDeff36, sixDTrM3Sq36, s, dr]; grind
          omega
    · -- Region 2: `5*(b+c) ≤ 2*a` (`λ = 1/4`)
      intro hreg2
      refine ⟨?_, ?_, ?_⟩
      · -- (2a) Leading principal minors of `12*(E0_hi*I - M3_q(±1))`:
        refine ⟨by omega, ?_, ?_⟩
        · have t1 := Int.mul_nonneg (show (0 : Int) ≤ 7 by decide) (sq_nonneg b)
          have t2 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 56 by decide) hb) hc
          have t3 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 90 by decide) ha) hb
          have t4 := Int.mul_nonneg hc (show 0 ≤ 126 * a - 95 * c by omega)
          have t5 := Int.mul_nonneg (show (0 : Int) ≤ 72 by decide) (sq_nonneg a)
          have hid : 7 * b * b + 56 * b * c + 90 * a * b - 95 * c * c + 126 * a * c + 72 * a * a =
              7 * (b * b) + 56 * b * c + 90 * a * b + c * (126 * a - 95 * c) + 72 * (a * a) := by grind
          omega
        · -- `m3 = s*(576*a^2 - 1014*a*s - 95*s^2) + p*(216*a - 324*s)` where `s = b+c, p = b*c`!
          let s : Int := b + c
          let p : Int := b * c
          have hs : 0 ≤ s := by omega
          have hp : 0 ≤ p := Int.mul_nonneg hb hc
          have hq1 : 0 ≤ 576 * a * a - 1014 * a * s - 95 * s * s := by
            have t1 := Int.mul_nonneg (show (0 : Int) ≤ 95 by decide) (Int.mul_nonneg (show 0 ≤ 2 * a - 5 * s by omega) (show 0 ≤ 2 * a + 5 * s by omega))
            have t2 := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 5070 by decide) ha) (show 0 ≤ 2 * a - 5 * s by omega)
            have t3 := Int.mul_nonneg (show (0 : Int) ≤ 3880 by decide) (sq_nonneg a)
            have hid : 25 * (576 * a * a - 1014 * a * s - 95 * s * s) =
                95 * ((2 * a - 5 * s) * (2 * a + 5 * s)) + 5070 * a * (2 * a - 5 * s) + 3880 * (a * a) := by grind
            omega
          have hq2 : 0 ≤ 216 * a - 324 * s := by omega
          have term1 := Int.mul_nonneg hs hq1
          have term2 := Int.mul_nonneg hp hq2
          have hid :
              576 * a * a * (b + c) - 1014 * a * (b * b + c * c) - 1812 * a * b * c
                - 95 * (b * b * b + c * c * c) - 609 * b * c * (b + c) =
              s * (576 * a * a - 1014 * a * s - 95 * s * s) + p * (216 * a - 324 * s) := by
            dsimp [s, p]; grind
          omega
      · -- (2b) Case 2A: `z2A ≥ 0` and `2609 z2A - 979 u2A^2 ≥ 0`
        refine ⟨?_, ?_⟩
        · have hpos := quad_monomials_nn x y c 1760 824 2064 491 894 1068 hx hy hc
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          have hid : sixDDeffQ144 a b c - ((10*a+5*b+5*c)*(10*a+5*b+5*c) + 2*(10*a+b+c)*(10*a+b+c) + (a+10*b+c)*(a+10*b+c)) =
              1760 * c * c + 824 * c * x + 2064 * c * y + 491 * x * x + 894 * x * y + 1068 * y * y := by
            simp only [sixDDeffQ144, x, y]; grind
          omega
        · have hslack : 0 ≤ 57600 * a * (2 * a - 5 * b - 5 * c) :=
            Int.mul_nonneg (Int.mul_nonneg (by decide) ha) (by omega)
          have h3 := poly3_sq_nn
            (7375380521085380 * (2609 * (sixDDeffQ144 a b c - ((10*a+5*b+5*c)*(10*a+5*b+5*c) + 2*(10*a+b+c)*(10*a+b+c) + (a+10*b+c)*(a+10*b+c)))
                                  - 979 * (31*a+17*b+8*c) * (31*a+17*b+8*c)
                                  - 57600 * a * (2 * a - 5 * b - 5 * c)))
            34381921191 (-63369 * a - 45251 * b + 643540 * c)
            81 (-3973235957 * a + 11460640397 * b)
            242680615946691684480 a
            (by decide) (by decide) (by decide) (by simp only [sixDDeffQ144]; grind)
          have hsub := nonneg_of_mul_pos (by decide) h3
          omega
      · -- (2c) Case 2B under Rayleigh `r12 ≥ 14*a - b - c`
        intro hr12
        let dr : Int := r12 - (14 * a - b - c)
        have hdr : 0 ≤ dr := by omega
        have hp0 := quad_monomials_nn x y c 2863872 233280 2980512 110160 226800 1365372 hx hy hc
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hdp : 0 ≤ 24 * (270 * a - 299 * b - 299 * c) := by omega
        have hlin := Int.mul_nonneg hdp hdr
        have hsq := Int.mul_nonneg (show (0 : Int) ≤ 1630 by decide) (sq_nonneg dr)
        have hid :
            2609 * (sixDDeffQ144 a b c - 2*(10*a+b+c)*(10*a+b+c) - sixDTrM3QSq144 a b c + r12 * r12)
              - 979 * (20*a+2*b+2*c+r12) * (20*a+2*b+2*c+r12) =
            (2863872 * c * c + 233280 * c * x + 2980512 * c * y + 110160 * x * x + 226800 * x * y + 1365372 * y * y)
            + 24 * (270 * a - 299 * b - 299 * c) * dr
            + 1630 * (dr * dr) := by
          simp only [sixDDeffQ144, sixDTrM3QSq144, x, y, dr]; grind
        omega
  · intro r i j; revert r i j; decide

-- ============================================================================
-- Theorem 9: Non-Vacuity & Equality-Obstruction Control
-- ============================================================================

theorem non_vacuity_and_impostor_control : AletheiaSpec.NonVacuityAndImpostorControlProp := by
  refine ⟨⟨vStar55, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩
