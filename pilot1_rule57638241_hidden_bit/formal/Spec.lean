import Init

/-!
Locked specification for `Pilot1_CA57638241_HiddenBit11` (`PILOT1-CA57638241-W11`),
matched 1:1 to `SOURCE.tex`.
Standalone Lean 4.36.0 core (`import Init` ONLY — zero Mathlib, zero custom axioms).
-/

namespace AletheiaSpec

/-- Three local states: c0 = vacuum (white), c1 = minus (blue), c2 = plus (red). -/
inductive Color : Type where
  | c0 : Color
  | c1 : Color
  | c2 : Color
  deriving DecidableEq, Repr

/-- Exact addition mod 3 on Color. -/
def Color.add : Color → Color → Color
  | .c0, b => b
  | a, .c0 => a
  | .c1, .c1 => .c2
  | .c1, .c2 => .c0
  | .c2, .c1 => .c0
  | .c2, .c2 => .c1

/-- Exact Rule 57638241 two-site gate under Fig. 1 of arXiv:2503.16593v1:
    0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1), 4=(0,2), 5=(2,0), 6=(2,2), 7=(1,2), 8=(2,1),
    with 0->0 and 1..8 -> (5, 7, 6, 3, 8, 2, 4, 1). -/
def gate576 : Color → Color → Color × Color
  | .c0, .c0 => (.c0, .c0)
  | .c0, .c1 => (.c2, .c0)
  | .c0, .c2 => (.c1, .c1)
  | .c1, .c0 => (.c1, .c2)
  | .c1, .c1 => (.c2, .c2)
  | .c1, .c2 => (.c0, .c2)
  | .c2, .c0 => (.c2, .c1)
  | .c2, .c1 => (.c0, .c1)
  | .c2, .c2 => (.c1, .c0)

/-- Exact inverse of gate576. -/
def gateInv576 : Color → Color → Color × Color
  | .c0, .c0 => (.c0, .c0)
  | .c2, .c0 => (.c0, .c1)
  | .c1, .c1 => (.c0, .c2)
  | .c1, .c2 => (.c1, .c0)
  | .c2, .c2 => (.c1, .c1)
  | .c0, .c2 => (.c1, .c2)
  | .c2, .c1 => (.c2, .c0)
  | .c0, .c1 => (.c2, .c1)
  | .c1, .c0 => (.c2, .c2)

/-- Calibration control gates: pure swap and identity. -/
def gateSwap (a b : Color) : Color × Color := (b, a)
def gateId (a b : Color) : Color × Color := (a, b)

/-- Infinite 1D lattice configuration on ℤ. -/
abbrev Config : Type := Int → Color

/-- Parity test on ℤ: true iff i is even. -/
def isEvenInt (i : Int) : Bool := (i % 2) == 0

/-- Half-step 1: apply two-site gate on all even bonds (2k, 2k+1). -/
def evenStep (g : Color → Color → Color × Color) (x : Config) (i : Int) : Color :=
  if isEvenInt i then (g (x i) (x (i + 1))).1
  else (g (x (i - 1)) (x i)).2

/-- Half-step 2: apply two-site gate on all odd bonds (2k+1, 2k+2). -/
def oddStep (g : Color → Color → Color × Color) (y : Config) (i : Int) : Color :=
  if isEvenInt i then (g (y (i - 1)) (y i)).2
  else (g (y i) (y (i + 1))).1

/-- One full brickwork tick T = oddStep ∘ evenStep. -/
def tick (g : Color → Color → Color × Color) (x : Config) : Config :=
  oddStep g (evenStep g x)

/-- n-fold iterate T^n of the brickwork tick. -/
def iterTick (g : Color → Color → Color × Color) : Nat → Config → Config
  | 0, x => x
  | n + 1, x => tick g (iterTick g n x)

/-- Contiguous width-w window W(x, j, w) = [x(j), x(j+1), ..., x(j+w-1)]. -/
def window (x : Config) (j : Int) : Nat → List Color
  | 0 => []
  | w + 1 => x j :: window x (j + 1) w

/-- Contiguous subword starting at offset s of width w'. -/
def subword (xs : List Color) (s w' : Nat) : List Color :=
  (xs.drop s).take w'

/-- Published width-3 travelling charge on Rule 57638241 (odd anchor, d = -2):
    r(w0, w1, w2) = (w0 + g_L(w1, w2)) mod 3 != 0. -/
def res3 (w0 w1 w2 : Color) : Color :=
  Color.add w0 (gate576 w1 w2).1

def b3 : List Color → Bool
  | [w0, w1, w2] => res3 w0 w1 w2 != Color.c0
  | _ => false

/-- Exact 6-term compact algebraic decoder for the width-11 hidden bit on Rule 57638241:
    B(w) = (1, 0, 0, 0, 1) AND
    ([r0 = 2] XOR [w1 = 0] XOR [y4 = y5] XOR [w5 = w6] XOR [y9 = 0] XOR [r4 = 1]). -/
def hiddenBit11 : List Color → Bool
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10] =>
      let y2 := (gate576 w1 w2).1
      let y45 := gate576 w3 w4
      let y6 := (gate576 w5 w6).1
      let y89 := gate576 w7 w8
      let y10 := (gate576 w9 w10).1
      let r0 := Color.add w0 y2
      let r1 := Color.add w2 y45.1
      let r2 := Color.add w4 y6
      let r3 := Color.add w6 y89.1
      let r4 := Color.add w8 y10
      let inB10001 :=
        (r0 != Color.c0) && (r1 == Color.c0) && (r2 == Color.c0) &&
        (r3 == Color.c0) && (r4 != Color.c0)
      let parity :=
        xor (r0 == Color.c2)
          (xor (w1 == Color.c0)
            (xor (y45.1 == y45.2)
              (xor (w5 == w6)
                (xor (y89.2 == Color.c0) (r4 == Color.c1)))))
      inB10001 && parity
  | _ => false

/-- Explicit width-11 separating witness pair (u11, v11). -/
def u11 : List Color :=
  [.c0, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c0]

def v11 : List Color :=
  [.c0, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c2]

/-- Theorem 1: General all-time local-to-global induction on ℤ for any even shift d = 2m. -/
def AllTimeInductionProp : Prop :=
  ∀ {α : Type} (g : Color → Color → Color × Color) (w : Nat) (m : Int) (f : List Color → α),
    (∀ (x : Config) (k : Int),
      f (window (tick g x) (2 * k + 1 + 2 * m) w) = f (window x (2 * k + 1) w)) →
    ∀ (n : Nat) (x : Config) (k : Int),
      f (window (iterTick g n x) (2 * k + 1 + (n : Int) * (2 * m)) w) =
        f (window x (2 * k + 1) w)

/-- Theorem 2: Mandatory calibration controls (bijectivity, pure swap streams,
    identity impossibility for all widths w, and published w=3 Rule 57638241 charge). -/
def CalibrationControlsProp : Prop :=
  -- (a) Rule 57638241 gate is bijective and fixes vacuum (c0, c0)
  (gate576 .c0 .c0 = (.c0, .c0) ∧
    (∀ a b : Color, let p := gate576 a b; gateInv576 p.1 p.2 = (a, b)) ∧
    (∀ a b : Color, let p := gateInv576 a b; gate576 p.1 p.2 = (a, b))) ∧
  -- (b) Pure swap gate preserves both pure color streams at exact parities for all time n
  ((∀ (n : Nat) (x : Config) (k : Int),
      iterTick gateSwap n x (2 * k + 2 * (n : Int)) = x (2 * k)) ∧
   (∀ (n : Nat) (x : Config) (k : Int),
      iterTick gateSwap n x (2 * k + 1 - 2 * (n : Int)) = x (2 * k + 1))) ∧
  -- (c) Identity gate rejects every nonconstant finite moving readout of any width w for d = ±2
  (∀ (w : Nat) (f : List Color → Bool),
    ((∀ (x : Config) (j : Int), f (window (tick gateId x) (j + 2) w) = f (window x j w)) ∨
     (∀ (x : Config) (j : Int), f (window (tick gateId x) (j - 2) w) = f (window x j w))) →
    ∀ (u v : List Color), u.length = w → v.length = w → f u = f v) ∧
  -- (d) Published width-3 travelling charge on Rule 57638241 is nonconstant and all-time invariant
  ((b3 [.c0, .c0, .c0] = false ∧ b3 [.c0, .c0, .c1] = true) ∧
   (∀ (n : Nat) (x : Config) (k : Int),
      b3 (window (iterTick gate576 n x) (2 * k + 1 - 2 * (n : Int)) 3) =
        b3 (window x (2 * k + 1) 3)))

/-- Theorem 3: Exact width-11 hidden bit on Rule 57638241 is pointwise conserved for ALL time n : Nat
    and ALL infinite configurations x : ℤ → Color. -/
def HiddenBitAllTimeProp : Prop :=
  ∀ (n : Nat) (x : Config) (k : Int),
    hiddenBit11 (window (iterTick gate576 n x) (2 * k + 1 - 2 * (n : Int)) 11) =
      hiddenBit11 (window x (2 * k + 1) 11)

/-- Theorem 4: u11 and v11 are separated by hiddenBit11, yet EVERY strictly shorter moving detector
    (1 <= w' <= 10, any offset s with s + w' <= 11, any label type α, any injective tick relabeling π)
    MUST output the exact same label on u11 and v11! -/
def SeparatingPairAndImpossibilityProp : Prop :=
  (hiddenBit11 u11 = false ∧ hiddenBit11 v11 = true) ∧
  (∀ {α : Type} (s w' : Nat) (q : List Color → α) (pi : α → α),
    1 ≤ w' → w' ≤ 10 → s + w' ≤ 11 →
    (∀ a b : α, pi a = pi b → a = b) →
    (∀ (x : Config) (k : Int),
      q (window (tick gate576 x) (2 * k + 1 + (s : Int) - 2) w') =
        pi (q (window x (2 * k + 1 + (s : Int)) w'))) →
    q (subword u11 s w') = q (subword v11 s w'))

/-- Non-vacuity control: u11 and v11 extend to infinite configs and b3 inhabits the shorter-detector hypothesis. -/
def NonVacuityControlProp : Prop :=
  (∃ xu xv : Config, window xu 1 11 = u11 ∧ window xv 1 11 = v11) ∧
  ((∀ (x : Config) (k : Int),
      b3 (window (tick gate576 x) (2 * k + 1 + (0 : Nat) - 2) 3) =
        id (b3 (window x (2 * k + 1 + (0 : Nat)) 3))) ∧
   b3 (subword u11 0 3) = true ∧ b3 (subword v11 0 3) = true)

/-- Calibration fixture retained for referee regression tests (`Warmup.lean`). -/
def LagrangeEquilateralBalanceProp : Prop :=
  ∀ (m1 m2 m3 x1 x2 x3 : Int),
    m2 * (x2 - x1) + m3 * (x3 - x1) =
      (m1 * x1 + m2 * x2 + m3 * x3) - (m1 + m2 + m3) * x1

end AletheiaSpec
