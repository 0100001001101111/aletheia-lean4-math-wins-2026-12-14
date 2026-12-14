import Init
import Spec
import Warmup

/-!
Verified proofs for `Pilot1_CA57638241_HiddenBit11` (`PILOT1-CA57638241-W11`).
Standalone Lean 4.36.0 core (`import Init` ONLY — zero Mathlib, zero `sorry`,
zero `native_decide`, zero custom axioms).
-/

open AletheiaSpec

namespace Pilot1Proof

/-! ### 1. Finite Color Exhaustion Combinators (Kernel `rfl`, Zero Axioms) -/

private def allC (p : Color → Bool) : Bool :=
  p .c0 && p .c1 && p .c2

private theorem allC_elim {p : Color → Bool} (h : allC p = true) (c : Color) : p c = true := by
  cases c <;> simp only [allC, Bool.and_eq_true] at h
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-! ### 2. Exact Parity & Brickwork Unfolding Helpers on ℤ -/

private theorem two_mul_emod_two (k : Int) : (2 * k) % 2 = 0 := by omega
private theorem two_mul_add_one_emod_two (k : Int) : (2 * k + 1) % 2 = 1 := by omega

private theorem isEven_two_mul (k : Int) : isEvenInt (2 * k) = true := by
  simp only [isEvenInt, two_mul_emod_two, beq_self_eq_true]

private theorem isEven_two_mul_add_one (k : Int) : isEvenInt (2 * k + 1) = false := by
  simp only [isEvenInt, two_mul_add_one_emod_two]; rfl

private theorem evenStep_even (g : Color → Color → Color × Color) (x : Config) (k : Int) :
    evenStep g x (2 * k) = (g (x (2 * k)) (x (2 * k + 1))).1 := by
  simp only [evenStep, isEven_two_mul, ↓reduceIte]

private theorem evenStep_odd (g : Color → Color → Color × Color) (x : Config) (k : Int) :
    evenStep g x (2 * k + 1) = (g (x (2 * k)) (x (2 * k + 1))).2 := by
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  simp only [evenStep, isEven_two_mul_add_one, Bool.false_eq_true, ↓reduceIte, hsub]

private theorem oddStep_odd (g : Color → Color → Color × Color) (y : Config) (k : Int) :
    oddStep g y (2 * k + 1) = (g (y (2 * k + 1)) (y (2 * k + 2))).1 := by
  have hadd : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  simp only [oddStep, isEven_two_mul_add_one, Bool.false_eq_true, ↓reduceIte, hadd]

private theorem oddStep_even (g : Color → Color → Color × Color) (y : Config) (k : Int) :
    oddStep g y (2 * k) = (g (y (2 * k - 1)) (y (2 * k))).2 := by
  simp only [oddStep, isEven_two_mul, ↓reduceIte]

private theorem tick_odd (g : Color → Color → Color × Color) (x : Config) (k : Int) :
    tick g x (2 * k + 1) =
      (g (g (x (2 * k)) (x (2 * k + 1))).2 (g (x (2 * k + 2)) (x (2 * k + 3))).1).1 := by
  unfold tick
  rw [oddStep_odd, evenStep_odd]
  have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
  have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  rw [h2, evenStep_even, h3]

private theorem tick_even (g : Color → Color → Color × Color) (x : Config) (k : Int) :
    tick g x (2 * k) =
      (g (g (x (2 * k - 2)) (x (2 * k - 1))).2 (g (x (2 * k)) (x (2 * k + 1))).1).2 := by
  unfold tick
  rw [oddStep_even, evenStep_even]
  have hm1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have hm2 : 2 * (k - 1) = 2 * k - 2 := by omega
  rw [hm1, evenStep_odd, hm2]

/-! ### 3. Theorem 1: General All-Time Induction -/

private theorem all_time_induction_aux
    {α : Type} (g : Color → Color → Color × Color) (w : Nat) (m : Int) (f : List Color → α)
    (hstep : ∀ (x : Config) (k : Int),
      f (window (tick g x) (2 * k + 1 + 2 * m) w) = f (window x (2 * k + 1) w)) :
    ∀ (n : Nat) (x : Config) (k : Int),
      f (window (iterTick g n x) (2 * k + 1 + (n : Int) * (2 * m)) w) =
        f (window x (2 * k + 1) w) := by
  intro n
  induction n with
  | zero =>
    intro x k
    have h0 : 2 * k + 1 + ((0 : Nat) : Int) * (2 * m) = 2 * k + 1 := by simp
    rw [h0]
    rfl
  | succ n ih =>
    intro x k
    change f (window (tick g (iterTick g n x)) (2 * k + 1 + ((n + 1 : Nat) : Int) * (2 * m)) w) = _
    have hmul : (n : Int) * (2 * m) = 2 * ((n : Int) * m) := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) 2, Int.mul_assoc]
    have hidx : 2 * k + 1 + ((n + 1 : Nat) : Int) * (2 * m) =
        2 * (k + (n : Int) * m) + 1 + 2 * m := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, hmul, Int.mul_add]
      omega
    rw [hidx, hstep (iterTick g n x) (k + (n : Int) * m)]
    have hidx2 : 2 * (k + (n : Int) * m) + 1 = 2 * k + 1 + (n : Int) * (2 * m) := by
      rw [hmul, Int.mul_add]; omega
    rw [hidx2]
    exact ih x k

/-! ### 4. Calibration Controls (Swap, Identity, Published w=3 Charge) -/

private theorem gate576_left_inv : ∀ a b : Color, let p := gate576 a b; gateInv576 p.1 p.2 = (a, b) := by
  intro a b; cases a <;> cases b <;> rfl

private theorem gate576_right_inv : ∀ a b : Color, let p := gateInv576 a b; gate576 p.1 p.2 = (a, b) := by
  intro a b; cases a <;> cases b <;> rfl

private theorem swap_even_step (x : Config) (k : Int) :
    tick gateSwap x (2 * k + 2) = x (2 * k) := by
  have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [h2, tick_even]
  have hm2 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [hm2]; rfl

private theorem swap_odd_step (x : Config) (k : Int) :
    tick gateSwap x (2 * k - 1) = x (2 * k + 1) := by
  have hm1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hm1, tick_odd]
  have h3 : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
  rw [h3]; rfl

private theorem swap_even_all_time (n : Nat) (x : Config) (k : Int) :
    iterTick gateSwap n x (2 * k + 2 * (n : Int)) = x (2 * k) := by
  induction n with
  | zero =>
    have h0 : 2 * k + 2 * ((0 : Nat) : Int) = 2 * k := by omega
    rw [h0]; rfl
  | succ n ih =>
    change tick gateSwap (iterTick gateSwap n x) (2 * k + 2 * ((n + 1 : Nat) : Int)) = x (2 * k)
    have h1 : 2 * k + 2 * ((n + 1 : Nat) : Int) = 2 * (k + (n : Int)) + 2 := by
      rw [Int.natCast_succ]; omega
    rw [h1, swap_even_step]
    have h2 : 2 * (k + (n : Int)) = 2 * k + 2 * (n : Int) := by omega
    rw [h2]; exact ih

private theorem swap_odd_all_time (n : Nat) (x : Config) (k : Int) :
    iterTick gateSwap n x (2 * k + 1 - 2 * (n : Int)) = x (2 * k + 1) := by
  induction n with
  | zero =>
    have h0 : 2 * k + 1 - 2 * ((0 : Nat) : Int) = 2 * k + 1 := by omega
    rw [h0]; rfl
  | succ n ih =>
    change tick gateSwap (iterTick gateSwap n x) (2 * k + 1 - 2 * ((n + 1 : Nat) : Int)) = x (2 * k + 1)
    have h1 : 2 * k + 1 - 2 * ((n + 1 : Nat) : Int) = 2 * (k - (n : Int)) - 1 := by
      rw [Int.natCast_succ]; omega
    rw [h1, swap_odd_step]
    have h2 : 2 * (k - (n : Int)) + 1 = 2 * k + 1 - 2 * (n : Int) := by omega
    rw [h2]; exact ih

private theorem tick_id_pointwise (x : Config) (i : Int) : tick gateId x i = x i := by
  unfold tick oddStep evenStep gateId
  cases h : isEvenInt i <;> simp

private theorem window_congr {x y : Config} {j : Int} {w : Nat}
    (h : ∀ r : Nat, r < w → x (j + (r : Int)) = y (j + (r : Int))) :
    window x j w = window y j w := by
  induction w generalizing j with
  | zero => rfl
  | succ w ih =>
    simp only [window]
    have h0 : x j = y j := by
      have := h 0 (Nat.zero_lt_succ w)
      simpa using this
    rw [h0]
    congr 1
    apply ih
    intro r hr
    have h1 := h (r + 1) (Nat.succ_lt_succ hr)
    have hidx : j + 1 + (r : Int) = j + ((r + 1 : Nat) : Int) := by
      rw [Int.natCast_succ]; omega
    rw [hidx]; exact h1

private theorem window_tick_id (x : Config) (j : Int) (w : Nat) :
    window (tick gateId x) j w = window x j w :=
  window_congr (fun r _ => tick_id_pointwise x (j + (r : Int)))

private def listGetD (xs : List Color) (i : Nat) : Color :=
  match xs, i with
  | [], _ => .c0
  | c :: _, 0 => c
  | _ :: rest, i + 1 => listGetD rest i

private theorem window_of_list (u : List Color) (j0 : Int) (x : Config)
    (h : ∀ r : Nat, r < u.length → x (j0 + (r : Int)) = listGetD u r) :
    window x j0 u.length = u := by
  induction u generalizing j0 with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.length_cons, window]
    have h0 : x j0 = a := by
      have := h 0 (Nat.zero_lt_succ rest.length)
      simpa [listGetD] using this
    rw [h0]
    congr 1
    apply ih (j0 + 1)
    intro r hr
    have h1 := h (r + 1) (Nat.succ_lt_succ hr)
    have hidx : j0 + 1 + (r : Int) = j0 + ((r + 1 : Nat) : Int) := by
      rw [Int.natCast_succ]; omega
    rw [hidx]; exact h1

private theorem id_shift_multi {w : Nat} {f : List Color → Bool} {d : Int}
    (h : ∀ (x : Config) (j : Int), f (window x (j + d) w) = f (window x j w)) :
    ∀ (n : Nat) (x : Config) (j : Int), f (window x (j + (n : Int) * d) w) = f (window x j w) := by
  intro n
  induction n with
  | zero =>
    intro x j
    have h0 : j + ((0 : Nat) : Int) * d = j := by simp
    rw [h0]
  | succ n ih =>
    intro x j
    have h1 : j + ((n + 1 : Nat) : Int) * d = (j + (n : Int) * d) + d := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega
    rw [h1, h x (j + (n : Int) * d)]
    exact ih x j

private theorem identity_rejects_moving (w : Nat) (f : List Color → Bool)
    (h : (∀ (x : Config) (j : Int), f (window (tick gateId x) (j + 2) w) = f (window x j w)) ∨
         (∀ (x : Config) (j : Int), f (window (tick gateId x) (j - 2) w) = f (window x j w)))
    (u v : List Color) (hu : u.length = w) (hv : v.length = w) : f u = f v := by
  have hshift2 : ∀ (x : Config) (j : Int), f (window x (j + 2) w) = f (window x j w) := by
    cases h with
    | inl hp =>
      intro x j; have := hp x j; rw [window_tick_id] at this; exact this
    | inr hm =>
      intro x j; have := hm x (j + 2); rw [window_tick_id] at this
      have hsub : j + 2 - 2 = j := by omega
      rw [hsub] at this; exact this.symm
  let xuv : Config := fun i =>
    if 0 ≤ i ∧ i < (w : Int) then listGetD u i.toNat
    else if (2 * (w : Int)) ≤ i ∧ i < (3 * (w : Int)) then listGetD v (i - 2 * (w : Int)).toNat
    else .c0
  have hwu : window xuv 0 w = u := by
    have h1 := window_of_list u 0 xuv (fun r hr => by
      have hrw : (r : Int) < (w : Int) := by omega
      have hr0 : (0 : Int) ≤ (r : Int) := Int.natCast_nonneg r
      simp only [xuv, Int.zero_add, hr0, hrw, and_self, ↓reduceIte, Int.toNat_natCast])
    rw [hu] at h1; exact h1
  have hwv : window xuv (0 + (w : Int) * 2) w = v := by
    have h1 := window_of_list v (0 + (w : Int) * 2) xuv (fun r hr => by
      have hlo : (2 * (w : Int)) ≤ 0 + (w : Int) * 2 + (r : Int) := by omega
      have hhi : 0 + (w : Int) * 2 + (r : Int) < 3 * (w : Int) := by omega
      have hnot1 : ¬ (0 ≤ 0 + (w : Int) * 2 + (r : Int) ∧ 0 + (w : Int) * 2 + (r : Int) < (w : Int)) := by omega
      have hsub : (0 + (w : Int) * 2 + (r : Int) - 2 * (w : Int)).toNat = r := by
        have : 0 + (w : Int) * 2 + (r : Int) - 2 * (w : Int) = (r : Int) := by omega
        rw [this, Int.toNat_natCast]
      simp only [xuv, hnot1, ↓reduceIte, hlo, hhi, and_self, hsub])
    rw [hv] at h1; exact h1
  have heq := id_shift_multi hshift2 w xuv 0
  rw [hwu, hwv] at heq
  exact heq.symm

/-! ### 5. Published Width-3 Travelling Charge Conservation (Rule 57638241) -/

private def b3StepCheck : Bool :=
  allC fun ym1 => allC fun x0 => allC fun x1 => allC fun y2 =>
    let y01 := gate576 x0 x1
    let zm1z0 := gate576 ym1 y01.1
    let z1 := (gate576 y01.2 y2).1
    let rOld := Color.add x1 y2
    let rNew := Color.add zm1z0.1 (gate576 zm1z0.2 z1).1
    (rNew != Color.c0) == (rOld != Color.c0)

private theorem b3StepCheck_ok : b3StepCheck = true := by rfl

private theorem res3_step_invariant (ym1 x0 x1 y2 : Color) :
    let y01 := gate576 x0 x1
    let zm1z0 := gate576 ym1 y01.1
    let z1 := (gate576 y01.2 y2).1
    (Color.add zm1z0.1 (gate576 zm1z0.2 z1).1 != Color.c0) =
      (Color.add x1 y2 != Color.c0) := by
  have h := allC_elim (allC_elim (allC_elim (allC_elim b3StepCheck_ok ym1) x0) x1) y2
  exact beq_iff_eq.mp h

private theorem b3_one_step (x : Config) (k : Int) :
    b3 (window (tick gate576 x) (2 * k + 1 + 2 * (-1)) 3) = b3 (window x (2 * k + 1) 3) := by
  simp only [window, b3, res3]
  have h1  : 2 * k + 1 + 2 * (-1) + 1 + 1 = 2 * k + 1 := by omega
  have h0  : 2 * k + 1 + 2 * (-1) + 1 = 2 * k := by omega
  have hm1 : 2 * k + 1 + 2 * (-1) = 2 * (k - 1) + 1 := by omega
  have ha2 : 2 * k + 1 + 1 + 1 = 2 * k + 3 := by omega
  have ha1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [h1, h0, hm1, ha2, ha1, tick_odd, tick_even, tick_odd]
  have hp4 : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
  have hp3 : 2 * (k - 1) + 2 = 2 * k := by omega
  have hp2 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have hp1 : 2 * (k - 1) = 2 * k - 2 := by omega
  rw [hp4, hp3, hp2, hp1]
  exact res3_step_invariant
    (gate576 (x (2 * k - 2)) (x (2 * k - 1))).2
    (x (2 * k))
    (x (2 * k + 1))
    (gate576 (x (2 * k + 2)) (x (2 * k + 3))).1

private theorem b3_all_time (n : Nat) (x : Config) (k : Int) :
    b3 (window (iterTick gate576 n x) (2 * k + 1 - 2 * (n : Int)) 3) =
      b3 (window x (2 * k + 1) 3) := by
  have h := all_time_induction_aux gate576 3 (-1) b3 b3_one_step n x k
  have hidx : 2 * k + 1 - 2 * (n : Int) = 2 * k + 1 + (n : Int) * (2 * (-1)) := by omega
  rw [hidx]; exact h

/-! ### 6. Theorem 3: Exact 5-Step Local Telescoping Proof of Width-11 Hidden Bit Conservation -/

private def iface1 : Color → Color → Color → Bool
  | .c0, .c0, .c1 => true
  | .c0, .c0, .c2 => true
  | .c0, .c1, .c1 => true
  | .c0, .c2, .c0 => true
  | .c1, .c0, .c0 => true
  | .c1, .c0, .c2 => true
  | .c1, .c1, .c0 => true
  | .c1, .c2, .c1 => true
  | .c2, .c0, .c0 => true
  | .c2, .c1, .c1 => true
  | .c2, .c1, .c2 => true
  | .c2, .c2, .c0 => true
  | _, _, _ => false

private def iface2 : Color → Color → Color → Bool
  | .c0, .c0, .c1 => true
  | .c0, .c0, .c2 => true
  | .c0, .c1, .c1 => true
  | .c0, .c2, .c2 => true
  | .c1, .c0, .c1 => true
  | .c1, .c1, .c0 => true
  | .c1, .c2, .c0 => true
  | .c1, .c2, .c2 => true
  | .c2, .c0, .c2 => true
  | .c2, .c1, .c0 => true
  | .c2, .c1, .c1 => true
  | .c2, .c2, .c0 => true
  | _, _, _ => false

private def iface3 : Color → Color → Color → Bool
  | .c0, .c0, .c1 => true
  | .c0, .c0, .c2 => true
  | .c0, .c1, .c0 => true
  | .c0, .c2, .c2 => true
  | .c1, .c0, .c0 => true
  | .c1, .c1, .c0 => true
  | .c1, .c2, .c1 => true
  | .c1, .c2, .c2 => true
  | .c2, .c0, .c0 => true
  | .c2, .c0, .c1 => true
  | .c2, .c1, .c2 => true
  | .c2, .c2, .c0 => true
  | _, _, _ => false

private def iface4 : Color → Color → Color → Color → Bool
  | .c0, .c0, .c1, .c2 => true
  | .c0, .c0, .c2, .c1 => true
  | .c0, .c1, .c1, .c0 => true
  | .c0, .c2, .c2, .c0 => true
  | .c1, .c0, .c0, .c2 => true
  | .c1, .c0, .c1, .c1 => true
  | .c1, .c1, .c0, .c0 => true
  | .c1, .c2, .c1, .c0 => true
  | .c2, .c0, .c0, .c1 => true
  | .c2, .c0, .c2, .c2 => true
  | .c2, .c1, .c2, .c0 => true
  | .c2, .c2, .c0, .c0 => true
  | _, _, _, _ => false

private def tele0Check : Bool :=
  allC fun ym1 => allC fun e2 => allC fun w0 => allC fun w1 => allC fun w2 =>
    let y01 := gate576 e2 w0
    let y23 := gate576 w1 w2
    let r0 := Color.add w0 y23.1
    if r0 == Color.c0 then true
    else
      let zm1z0 := gate576 ym1 y01.1
      let z1z2 := gate576 y01.2 y23.1
      let r0p := Color.add zm1z0.1 (gate576 zm1z0.2 z1z2.1).1
      (xor (xor (r0 == Color.c2) (r0p == Color.c2)) (xor (w1 == Color.c0) (zm1z0.2 == Color.c0))) ==
        iface1 w2 y23.2 z1z2.2

private theorem tele0Check_ok : tele0Check = true := by rfl

private def tele1Check : Bool :=
  allC fun w2 => allC fun y3 => allC fun z2 => allC fun w3 => allC fun w4 =>
    let y45 := gate576 w3 w4
    if Color.add w2 y45.1 != Color.c0 then true
    else
      let z3z4 := gate576 y3 y45.1
      let y45p := gate576 z2 z3z4.1
      (xor (iface1 w2 y3 z2) (xor (y45.1 == y45.2) (y45p.1 == y45p.2))) ==
        iface2 w4 y45.2 z3z4.2

private theorem tele1Check_ok : tele1Check = true := by rfl

private def tele2Check : Bool :=
  allC fun w4 => allC fun y5 => allC fun z4 => allC fun w5 => allC fun w6 =>
    let y67 := gate576 w5 w6
    if Color.add w4 y67.1 != Color.c0 then true
    else
      let z5z6 := gate576 y5 y67.1
      (xor (iface2 w4 y5 z4) (xor (w5 == w6) (z4 == z5z6.1))) ==
        iface3 w6 y67.2 z5z6.2

private theorem tele2Check_ok : tele2Check = true := by rfl

private def tele3Check : Bool :=
  allC fun w6 => allC fun y7 => allC fun z6 => allC fun w7 => allC fun w8 =>
    let y89 := gate576 w7 w8
    if Color.add w6 y89.1 != Color.c0 then true
    else
      let z7z8 := gate576 y7 y89.1
      let y89p := gate576 z6 z7z8.1
      (xor (iface3 w6 y7 z6) (xor (y89.2 == Color.c0) (y89p.2 == Color.c0))) ==
        iface4 w8 y89.2 z7z8.1 z7z8.2

private theorem tele3Check_ok : tele3Check = true := by rfl

private def tele4Check : Bool :=
  allC fun y7 => allC fun w7 => allC fun w8 => allC fun y10 =>
    let y89 := gate576 w7 w8
    let r4 := Color.add w8 y10
    if r4 == Color.c0 then true
    else
      let z7z8 := gate576 y7 y89.1
      let z9 := (gate576 y89.2 y10).1
      let r4p := Color.add z7z8.1 (gate576 z7z8.2 z9).1
      (xor (iface4 w8 y89.2 z7z8.1 z7z8.2) (xor (r4 == Color.c1) (r4p == Color.c1))) == false

private theorem tele4Check_ok : tele4Check = true := by rfl

/-- Pure algebraic Bool-XOR cancellation (ZERO case-split explosion!). -/
private theorem xor_eq_of_xor_false {x y : Bool} (h : xor x y = false) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

private theorem xor_pair_combine (a a' b b' : Bool) :
    xor (xor a b) (xor a' b') = xor (xor a a') (xor b b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> rfl

private theorem xor_cancel_eq {a b c d e f a' b' c' d' e' f' i1 i2 i3 i4 : Bool}
    (h0 : xor (xor a a') (xor b b') = i1)
    (h1 : xor i1 (xor c c') = i2)
    (h2 : xor i2 (xor d d') = i3)
    (h3 : xor i3 (xor e e') = i4)
    (h4 : xor i4 (xor f f') = false) :
    xor a' (xor b' (xor c' (xor d' (xor e' f')))) =
      xor a (xor b (xor c (xor d (xor e f)))) := by
  have hall : xor (xor a (xor b (xor c (xor d (xor e f)))))
                  (xor a' (xor b' (xor c' (xor d' (xor e' f'))))) = false := by
    rw [xor_pair_combine a a', xor_pair_combine b b', xor_pair_combine c c',
        xor_pair_combine d d', xor_pair_combine e e']
    rw [← Bool.xor_assoc (xor a a') (xor b b'), h0]
    rw [← Bool.xor_assoc i1 (xor c c'), h1]
    rw [← Bool.xor_assoc i2 (xor d d'), h2]
    rw [← Bool.xor_assoc i3 (xor e e'), h3]
    exact h4
  exact (xor_eq_of_xor_false hall).symm

private theorem hiddenBit11_local_step
    (ym1 e2 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : Color) :
    let y01 := gate576 e2 w0
    let y23 := gate576 w1 w2
    let y45 := gate576 w3 w4
    let y67 := gate576 w5 w6
    let y89 := gate576 w7 w8
    let y10 := (gate576 w9 w10).1
    let zm1z0 := gate576 ym1 y01.1
    let z1z2 := gate576 y01.2 y23.1
    let z3z4 := gate576 y23.2 y45.1
    let z5z6 := gate576 y45.2 y67.1
    let z7z8 := gate576 y67.2 y89.1
    let z9 := (gate576 y89.2 y10).1
    hiddenBit11 [zm1z0.1, zm1z0.2, z1z2.1, z1z2.2, z3z4.1, z3z4.2, z5z6.1, z5z6.2, z7z8.1, z7z8.2, z9] =
      hiddenBit11 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10] := by
  dsimp only [hiddenBit11]
  have hb0 := res3_step_invariant ym1 e2 w0 (gate576 w1 w2).1
  have hb1 := res3_step_invariant (gate576 e2 w0).2 w1 w2 (gate576 w3 w4).1
  have hb2 := res3_step_invariant (gate576 w1 w2).2 w3 w4 (gate576 w5 w6).1
  have hb3 := res3_step_invariant (gate576 w3 w4).2 w5 w6 (gate576 w7 w8).1
  have hb4 := res3_step_invariant (gate576 w5 w6).2 w7 w8 (gate576 w9 w10).1
  have hB :
      let y01 := gate576 e2 w0
      let y23 := gate576 w1 w2
      let y45 := gate576 w3 w4
      let y67 := gate576 w5 w6
      let y89 := gate576 w7 w8
      let y10 := (gate576 w9 w10).1
      let zm1z0 := gate576 ym1 y01.1
      let z1z2 := gate576 y01.2 y23.1
      let z3z4 := gate576 y23.2 y45.1
      let z5z6 := gate576 y45.2 y67.1
      let z7z8 := gate576 y67.2 y89.1
      let z9 := (gate576 y89.2 y10).1
      ((Color.add zm1z0.1 (gate576 zm1z0.2 z1z2.1).1 != Color.c0) &&
       (Color.add z1z2.1 (gate576 z1z2.2 z3z4.1).1 == Color.c0) &&
       (Color.add z3z4.1 (gate576 z3z4.2 z5z6.1).1 == Color.c0) &&
       (Color.add z5z6.1 (gate576 z5z6.2 z7z8.1).1 == Color.c0) &&
       (Color.add z7z8.1 (gate576 z7z8.2 z9).1 != Color.c0)) =
      ((Color.add w0 y23.1 != Color.c0) &&
       (Color.add w2 y45.1 == Color.c0) &&
       (Color.add w4 y67.1 == Color.c0) &&
       (Color.add w6 y89.1 == Color.c0) &&
       (Color.add w8 y10 != Color.c0)) := by
    have heq1 : (Color.add (gate576 (gate576 e2 w0).2 (gate576 w1 w2).1).1
        (gate576 (gate576 (gate576 e2 w0).2 (gate576 w1 w2).1).2
          (gate576 (gate576 w1 w2).2 (gate576 w3 w4).1).1).1 == Color.c0) =
        (Color.add w2 (gate576 w3 w4).1 == Color.c0) := by
      have := congrArg Bool.not hb1; simpa [bne] using this
    have heq2 : (Color.add (gate576 (gate576 w1 w2).2 (gate576 w3 w4).1).1
        (gate576 (gate576 (gate576 w1 w2).2 (gate576 w3 w4).1).2
          (gate576 (gate576 w3 w4).2 (gate576 w5 w6).1).1).1 == Color.c0) =
        (Color.add w4 (gate576 w5 w6).1 == Color.c0) := by
      have := congrArg Bool.not hb2; simpa [bne] using this
    have heq3 : (Color.add (gate576 (gate576 w3 w4).2 (gate576 w5 w6).1).1
        (gate576 (gate576 (gate576 w3 w4).2 (gate576 w5 w6).1).2
          (gate576 (gate576 w5 w6).2 (gate576 w7 w8).1).1).1 == Color.c0) =
        (Color.add w6 (gate576 w7 w8).1 == Color.c0) := by
      have := congrArg Bool.not hb3; simpa [bne] using this
    dsimp only; rw [hb0, heq1, heq2, heq3, hb4]
  rw [hB]
  cases hIn : ((Color.add w0 (gate576 w1 w2).1 != Color.c0) &&
               (Color.add w2 (gate576 w3 w4).1 == Color.c0) &&
               (Color.add w4 (gate576 w5 w6).1 == Color.c0) &&
               (Color.add w6 (gate576 w7 w8).1 == Color.c0) &&
               (Color.add w8 (gate576 w9 w10).1 != Color.c0))
  · rfl
  · simp only [Bool.true_and]
    simp only [Bool.and_eq_true] at hIn
    have hr0 : (Color.add w0 (gate576 w1 w2).1 == Color.c0) = false := by
      have h := hIn.1.1.1.1; simpa [bne] using h
    have hr1 : (Color.add w2 (gate576 w3 w4).1 != Color.c0) = false := by
      have h := hIn.1.1.1.2; simp [bne, h]
    have hr2 : (Color.add w4 (gate576 w5 w6).1 != Color.c0) = false := by
      have h := hIn.1.1.2; simp [bne, h]
    have hr3 : (Color.add w6 (gate576 w7 w8).1 != Color.c0) = false := by
      have h := hIn.1.2; simp [bne, h]
    have hr4 : (Color.add w8 (gate576 w9 w10).1 == Color.c0) = false := by
      have h := hIn.2; simpa [bne] using h
    have ht0 := allC_elim (allC_elim (allC_elim (allC_elim (allC_elim tele0Check_ok ym1) e2) w0) w1) w2
    dsimp only at ht0; rw [hr0] at ht0; have e0 := beq_iff_eq.mp ht0
    have ht1 := allC_elim (allC_elim (allC_elim (allC_elim (allC_elim tele1Check_ok w2)
      (gate576 w1 w2).2) (gate576 (gate576 e2 w0).2 (gate576 w1 w2).1).2) w3) w4
    dsimp only at ht1; rw [hr1] at ht1; have e1 := beq_iff_eq.mp ht1
    have ht2 := allC_elim (allC_elim (allC_elim (allC_elim (allC_elim tele2Check_ok w4)
      (gate576 w3 w4).2) (gate576 (gate576 w1 w2).2 (gate576 w3 w4).1).2) w5) w6
    dsimp only at ht2; rw [hr2] at ht2; have e2' := beq_iff_eq.mp ht2
    have ht3 := allC_elim (allC_elim (allC_elim (allC_elim (allC_elim tele3Check_ok w6)
      (gate576 w5 w6).2) (gate576 (gate576 w3 w4).2 (gate576 w5 w6).1).2) w7) w8
    dsimp only at ht3; rw [hr3] at ht3; have e3 := beq_iff_eq.mp ht3
    have ht4 := allC_elim (allC_elim (allC_elim (allC_elim tele4Check_ok
      (gate576 w5 w6).2) w7) w8) (gate576 w9 w10).1
    dsimp only at ht4; rw [hr4] at ht4; have e4 := beq_iff_eq.mp ht4
    exact xor_cancel_eq e0 e1 e2' e3 e4

private theorem hiddenBit11_one_step (x : Config) (k : Int) :
    hiddenBit11 (window (tick gate576 x) (2 * k + 1 + 2 * (-1)) 11) =
      hiddenBit11 (window x (2 * k + 1) 11) := by
  simp only [window]
  have a10 : 2 * k + 1 + 2 * (-1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * (k + 4) + 1 := by omega
  have a9  : 2 * k + 1 + 2 * (-1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * (k + 4) := by omega
  have a8  : 2 * k + 1 + 2 * (-1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * (k + 3) + 1 := by omega
  have a7  : 2 * k + 1 + 2 * (-1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * (k + 3) := by omega
  have a6  : 2 * k + 1 + 2 * (-1) + 1 + 1 + 1 + 1 + 1 + 1 = 2 * (k + 2) + 1 := by omega
  have a5  : 2 * k + 1 + 2 * (-1) + 1 + 1 + 1 + 1 + 1 = 2 * (k + 2) := by omega
  have a4  : 2 * k + 1 + 2 * (-1) + 1 + 1 + 1 + 1 = 2 * (k + 1) + 1 := by omega
  have a3  : 2 * k + 1 + 2 * (-1) + 1 + 1 + 1 = 2 * (k + 1) := by omega
  have a2  : 2 * k + 1 + 2 * (-1) + 1 + 1 = 2 * k + 1 := by omega
  have a1  : 2 * k + 1 + 2 * (-1) + 1 = 2 * k := by omega
  have a0  : 2 * k + 1 + 2 * (-1) = 2 * (k - 1) + 1 := by omega
  have b10 : 2 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * k + 11 := by omega
  have b9  : 2 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * k + 10 := by omega
  have b8  : 2 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * k + 9 := by omega
  have b7  : 2 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * k + 8 := by omega
  have b6  : 2 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 2 * k + 7 := by omega
  have b5  : 2 * k + 1 + 1 + 1 + 1 + 1 + 1 = 2 * k + 6 := by omega
  have b4  : 2 * k + 1 + 1 + 1 + 1 + 1 = 2 * k + 5 := by omega
  have b3  : 2 * k + 1 + 1 + 1 + 1 = 2 * k + 4 := by omega
  have b2  : 2 * k + 1 + 1 + 1 = 2 * k + 3 := by omega
  have b1  : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0,
      b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
  rw [tick_odd, tick_even, tick_odd, tick_even, tick_odd, tick_even,
      tick_odd, tick_even, tick_odd, tick_even, tick_odd]
  have n27 : 2 * (k + 4) + 3 = 2 * k + 11 := by omega
  have n26 : 2 * (k + 4) + 2 = 2 * k + 10 := by omega
  have n25 : 2 * (k + 4) + 1 = 2 * k + 9 := by omega
  have n24 : 2 * (k + 4) - 1 = 2 * k + 7 := by omega
  have n23 : 2 * (k + 4) - 2 = 2 * k + 6 := by omega
  have n22 : 2 * (k + 4) = 2 * k + 8 := by omega
  have n21 : 2 * (k + 3) + 3 = 2 * k + 9 := by omega
  have n20 : 2 * (k + 3) + 2 = 2 * k + 8 := by omega
  have n19 : 2 * (k + 3) + 1 = 2 * k + 7 := by omega
  have n18 : 2 * (k + 3) - 1 = 2 * k + 5 := by omega
  have n17 : 2 * (k + 3) - 2 = 2 * k + 4 := by omega
  have n16 : 2 * (k + 3) = 2 * k + 6 := by omega
  have n15 : 2 * (k + 2) + 3 = 2 * k + 7 := by omega
  have n14 : 2 * (k + 2) + 2 = 2 * k + 6 := by omega
  have n13 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
  have n12 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have n11 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
  have n10 : 2 * (k + 2) = 2 * k + 4 := by omega
  have n9  : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
  have n8  : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
  have n7  : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  have n6  : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have n5  : 2 * (k + 1) - 2 = 2 * k := by omega
  have n4  : 2 * (k + 1) = 2 * k + 2 := by omega
  have n3  : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
  have n2  : 2 * (k - 1) + 2 = 2 * k := by omega
  have n1  : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have n0  : 2 * (k - 1) = 2 * k - 2 := by omega
  rw [n27, n26, n25, n24, n23, n22, n21, n20, n19, n18, n17, n16,
      n15, n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  exact hiddenBit11_local_step
    (gate576 (x (2 * k - 2)) (x (2 * k - 1))).2
    (x (2 * k))
    (x (2 * k + 1)) (x (2 * k + 2)) (x (2 * k + 3)) (x (2 * k + 4))
    (x (2 * k + 5)) (x (2 * k + 6)) (x (2 * k + 7)) (x (2 * k + 8))
    (x (2 * k + 9)) (x (2 * k + 10)) (x (2 * k + 11))

/-! ### 7. Theorem 4: Separating Pair & Universal Impossibility for ALL Strictly Shorter Moving Detectors -/

private theorem subword_window (x : Config) (j : Int) (w s w' : Nat) (h : s + w' ≤ w) :
    subword (window x j w) s w' = window x (j + (s : Int)) w' := by
  induction s generalizing j w with
  | zero =>
    simp only [subword, List.drop_zero, Int.natCast_zero, Int.add_zero]
    induction w' generalizing j w with
    | zero => rfl
    | succ w' ih =>
      cases w with
      | zero => omega
      | succ w =>
        simp only [window, List.take_succ_cons]
        congr 1
        exact ih (j + 1) w (by omega)
  | succ s ih =>
    cases w with
    | zero => omega
    | succ w =>
      simp only [subword, window, List.drop_succ_cons]
      have hidx : j + ((s + 1 : Nat) : Int) = (j + 1) + (s : Int) := by
        rw [Int.natCast_succ]; omega
      rw [hidx]
      exact ih (j + 1) w (by omega)

private theorem subword_eq_of_take_eq {xs ys : List Color} {n s w' : Nat}
    (ht : xs.take n = ys.take n) (h : s + w' ≤ n) :
    subword xs s w' = subword ys s w' := by
  unfold subword
  have h1 : (xs.drop s).take w' = ((xs.take n).drop s).take w' := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have h2 : (ys.drop s).take w' = ((ys.take n).drop s).take w' := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [h1, h2, ht]

private theorem subword_u11_eq_v11_prefix (s w' : Nat) (h : s + w' ≤ 10) :
    subword u11 s w' = subword v11 s w' :=
  subword_eq_of_take_eq (n := 10) rfl h

private def cfg14 (xs : List Color) : Config := fun i =>
  if -2 ≤ i ∧ i < 12 then listGetD xs (i + 2).toNat else .c0

private def step10List : List Color → List Color
  | [em2, em1, e0, e1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] =>
      let ym1 := (gate576 em2 em1).2
      let y01 := gate576 e0 e1
      let y23 := gate576 a0 a1
      let y45 := gate576 a2 a3
      let y67 := gate576 a4 a5
      let y89 := gate576 a6 a7
      let y10 := (gate576 a8 a9).1
      let z0 := (gate576 ym1 y01.1).2
      let z12 := gate576 y01.2 y23.1
      let z34 := gate576 y23.2 y45.1
      let z56 := gate576 y45.2 y67.1
      let z78 := gate576 y67.2 y89.1
      let z9 := (gate576 y89.2 y10).1
      [z0, z12.1, z12.2, z34.1, z34.2, z56.1, z56.2, z78.1, z78.2, z9]
  | _ => []

private theorem window_cfg14_old (em2 em1 e0 e1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Color) :
    window (cfg14 [em2, em1, e0, e1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]) 2 10 =
      [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := rfl

private theorem window_cfg14_new (em2 em1 e0 e1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Color) :
    window (tick gate576 (cfg14 [em2, em1, e0, e1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9])) 0 10 =
      step10List [em2, em1, e0, e1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := rfl

private theorem q_edge10 {α : Type} (Q : List Color → α) (pi : α → α)
    (hQ : ∀ (x : Config) (k : Int), Q (window (tick gate576 x) (2 * k) 10) = pi (Q (window x (2 * k + 2) 10)))
    (em2 em1 e0 e1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Color)
    (dst : List Color)
    (hstep : step10List [em2, em1, e0, e1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] = dst) :
    Q dst = pi (Q [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]) := by
  have h := hQ (cfg14 [em2, em1, e0, e1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]) 0
  have h2 : (2 * (0 : Int) + 2) = 2 := rfl
  have h0 : (2 * (0 : Int)) = 0 := rfl
  rw [h2, h0, window_cfg14_old, window_cfg14_new, hstep] at h
  exact h

private theorem width10_cyclic_merge_u_v {α : Type} (Q : List Color → α) (pi : α → α)
    (hpi : ∀ a b : α, pi a = pi b → a = b)
    (hQ : ∀ (x : Config) (k : Int), Q (window (tick gate576 x) (2 * k) 10) = pi (Q (window x (2 * k + 2) 10))) :
    Q [.c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c0] =
      Q [.c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c2] := by
  have e1a := q_edge10 Q pi hQ .c0 .c0 .c1 .c0 .c1 .c1 .c1 .c1 .c1 .c1 .c0 .c1 .c0 .c0
    [.c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c0] rfl
  have e1b := q_edge10 Q pi hQ .c0 .c0 .c0 .c0 .c1 .c1 .c1 .c1 .c1 .c1 .c0 .c1 .c0 .c0
    [.c0, .c1, .c1, .c1, .c0, .c1, .c0, .c1, .c0, .c0] rfl
  have h1 := e1a.trans e1b.symm
  have e2a := q_edge10 Q pi hQ .c0 .c0 .c0 .c2 .c0 .c1 .c1 .c1 .c0 .c1 .c0 .c1 .c0 .c0
    [.c0, .c0, .c2, .c1, .c1, .c1, .c0, .c1, .c1, .c0] rfl
  have e2b := q_edge10 Q pi hQ .c0 .c0 .c0 .c2 .c0 .c1 .c1 .c1 .c0 .c1 .c1 .c1 .c1 .c0
    [.c0, .c0, .c2, .c1, .c1, .c1, .c0, .c1, .c1, .c0] rfl
  have h2 := hpi _ _ (e2a.symm.trans e2b)
  have e3a := q_edge10 Q pi hQ .c0 .c0 .c1 .c1 .c1 .c1 .c1 .c1 .c1 .c1 .c0 .c1 .c0 .c0
    [.c1, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c0] rfl
  have e3b := q_edge10 Q pi hQ .c0 .c0 .c0 .c1 .c1 .c1 .c1 .c1 .c1 .c1 .c0 .c1 .c0 .c0
    [.c1, .c1, .c1, .c1, .c0, .c1, .c0, .c1, .c0, .c0] rfl
  have h3 := e3a.trans e3b.symm
  have e4a := q_edge10 Q pi hQ .c0 .c0 .c0 .c0 .c1 .c1 .c0 .c1 .c0 .c1 .c0 .c1 .c0 .c0
    [.c0, .c1, .c1, .c1, .c0, .c1, .c1, .c1, .c1, .c0] rfl
  have e4b := q_edge10 Q pi hQ .c0 .c0 .c0 .c0 .c1 .c1 .c1 .c1 .c0 .c1 .c0 .c1 .c0 .c0
    [.c0, .c1, .c1, .c1, .c0, .c1, .c0, .c1, .c1, .c0] rfl
  have h4 := e4a.trans ((congrArg pi h3).trans e4b.symm)
  have e5a := q_edge10 Q pi hQ .c0 .c0 .c0 .c0 .c1 .c1 .c1 .c1 .c0 .c1 .c0 .c1 .c0 .c0
    [.c0, .c1, .c1, .c1, .c0, .c1, .c0, .c1, .c1, .c0] rfl
  have e5b := q_edge10 Q pi hQ .c0 .c0 .c1 .c0 .c1 .c1 .c1 .c1 .c0 .c1 .c0 .c1 .c0 .c0
    [.c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c1, .c0] rfl
  have h5 := e5a.trans e5b.symm
  have e6a := q_edge10 Q pi hQ .c0 .c0 .c0 .c2 .c0 .c1 .c0 .c1 .c0 .c1 .c0 .c1 .c1 .c0
    [.c0, .c0, .c2, .c1, .c1, .c1, .c1, .c1, .c1, .c2] rfl
  have e6b := q_edge10 Q pi hQ .c0 .c0 .c0 .c2 .c0 .c1 .c0 .c1 .c0 .c1 .c0 .c1 .c0 .c2
    [.c0, .c0, .c2, .c1, .c1, .c1, .c1, .c1, .c1, .c2] rfl
  have h6 := hpi _ _ (e6a.symm.trans e6b)
  exact h1.trans (h2.trans (h4.trans (h5.trans h6)))

private theorem subword_drop_one (xs : List Color) (s' w' : Nat) :
    subword xs (s' + 1) w' = subword (xs.drop 1) s' w' := by
  simp only [subword, List.drop_drop, Nat.add_comm]

end Pilot1Proof

/-! ### Locked Headline Theorems (Matched 1:1 to `Spec.lean` & `ProofAudit.lean`) -/

theorem all_time_induction : AletheiaSpec.AllTimeInductionProp := by
  intro α g w m f hstep n x k
  exact Pilot1Proof.all_time_induction_aux g w m f hstep n x k

theorem calibration_controls : AletheiaSpec.CalibrationControlsProp := by
  refine ⟨⟨rfl, Pilot1Proof.gate576_left_inv, Pilot1Proof.gate576_right_inv⟩,
          ⟨Pilot1Proof.swap_even_all_time, Pilot1Proof.swap_odd_all_time⟩,
          Pilot1Proof.identity_rejects_moving,
          ⟨⟨rfl, rfl⟩, Pilot1Proof.b3_all_time⟩⟩

theorem hidden_bit_11_all_time : AletheiaSpec.HiddenBitAllTimeProp := by
  intro n x k
  have h := Pilot1Proof.all_time_induction_aux gate576 11 (-1) hiddenBit11 Pilot1Proof.hiddenBit11_one_step n x k
  have hidx : 2 * k + 1 - 2 * (n : Int) = 2 * k + 1 + (n : Int) * (2 * (-1)) := by omega
  rw [hidx]; exact h

theorem separating_pair_and_shorter_impossibility : AletheiaSpec.SeparatingPairAndImpossibilityProp := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro α s w' q pi hw1 hw10 hsw hpi hq
  by_cases hpre : s + w' ≤ 10
  · rw [Pilot1Proof.subword_u11_eq_v11_prefix s w' hpre]
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hsw10 : s' + w' ≤ 10 := by omega
    let Q : List Color → α := fun zs => q (subword zs s' w')
    have hQ : ∀ (x : Config) (k : Int),
        Q (window (tick gate576 x) (2 * k) 10) = pi (Q (window x (2 * k + 2) 10)) := by
      intro x k
      dsimp only [Q]
      rw [Pilot1Proof.subword_window (tick gate576 x) (2 * k) 10 s' w' hsw10,
          Pilot1Proof.subword_window x (2 * k + 2) 10 s' w' hsw10]
      have hL : 2 * k + (s' : Int) = 2 * k + 1 + ((s' + 1 : Nat) : Int) - 2 := by
        rw [Int.natCast_succ]; omega
      have hR : 2 * k + 2 + (s' : Int) = 2 * k + 1 + ((s' + 1 : Nat) : Int) := by
        rw [Int.natCast_succ]; omega
      rw [hL, hR]
      exact hq x k
    have hm := Pilot1Proof.width10_cyclic_merge_u_v Q pi hpi hQ
    rw [Pilot1Proof.subword_drop_one u11 s' w', Pilot1Proof.subword_drop_one v11 s' w']
    exact hm

theorem non_vacuity_control : AletheiaSpec.NonVacuityControlProp := by
  refine ⟨⟨Pilot1Proof.cfg14 ([.c0, .c0, .c0] ++ u11),
           Pilot1Proof.cfg14 ([.c0, .c0, .c0] ++ v11), rfl, rfl⟩,
          ⟨?_, rfl, rfl⟩⟩
  intro x k
  have h := Pilot1Proof.b3_one_step x k
  have hL : 2 * k + 1 + ((0 : Nat) : Int) - 2 = 2 * k + 1 + 2 * (-1) := by omega
  have hR : 2 * k + 1 + ((0 : Nat) : Int) = 2 * k + 1 := by omega
  rw [hL, hR]
  exact h
