import Init

/-!
Locked Formal Specification for Pilot 5 (`PILOT5-BORN-CRUCIBLE-LEAN`).
Standalone zero-Mathlib Lean 4.36.0 (`import Init` only).
Formalizes the exact theorems of `run_v1a_born_crucible`:
  1. Unrestricted Born-rule uniqueness (`UnrestrictedBornUniquenessProp`)
  2. Universal Born flag-conservation <=> orthogonality (`BornFlagConservationIffOrthogonalProp`)
  3. Non-mixing k=1 signed-permutation total blindness (`NonmixingK1TotalBlindnessProp`)
  4. All-depth four-squares mod-8 power-of-two invariant (`FourSquaresMod8Pow2InvariantProp`)
  5. Complete finite classification of all 14 orthogonal canonical 4x4 ternary matrices
     out of all C(40,4) = 91,390 presentations (`FiniteTernaryOrthogonalityClassificationProp`)
  6. Restricted Born-rule uniqueness on all 8 k=3 orthogonal mixing tables (`K3BornRuleUniquenessAll8Prop`)
  7. Exact k=2 & k=4 prime-exponent locking, masked 3-path barrier break & Sorkin I3
     (`K2AndK4LockingAndMaskedBreakProp`)
  8. Non-vacuity and impostor controls (`NonVacuityAndImpostorControlsProp`)
-/

namespace AletheiaSpec

/-- A 4-component integer amplitude vector. -/
structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

/-- A 4x4 integer matrix stored by its four rows. -/
structure Mat4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4
  deriving DecidableEq, Repr

/-- Standard basis vectors e0, e1, e2, e3 in Z^4. -/
def e0 : Vec4 := ⟨1, 0, 0, 0⟩
def e1 : Vec4 := ⟨0, 1, 0, 0⟩
def e2 : Vec4 := ⟨0, 0, 1, 0⟩
def e3 : Vec4 := ⟨0, 0, 0, 1⟩

def basisVec : Fin 4 → Vec4
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨2, _⟩ => e2
  | ⟨3, _⟩ => e3

def Vec4.get (v : Vec4) : Fin 4 → Int
  | ⟨0, _⟩ => v.x0
  | ⟨1, _⟩ => v.x1
  | ⟨2, _⟩ => v.x2
  | ⟨3, _⟩ => v.x3

def dot (u v : Vec4) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def sqNorm (v : Vec4) : Int :=
  dot v v

def sqNormNat (v : Vec4) : Nat :=
  v.x0.natAbs * v.x0.natAbs +
  v.x1.natAbs * v.x1.natAbs +
  v.x2.natAbs * v.x2.natAbs +
  v.x3.natAbs * v.x3.natAbs

def matVec (M : Mat4) (v : Vec4) : Vec4 :=
  ⟨dot M.r0 v, dot M.r1 v, dot M.r2 v, dot M.r3 v⟩

def transpose (M : Mat4) : Mat4 :=
  ⟨⟨M.r0.x0, M.r1.x0, M.r2.x0, M.r3.x0⟩,
   ⟨M.r0.x1, M.r1.x1, M.r2.x1, M.r3.x1⟩,
   ⟨M.r0.x2, M.r1.x2, M.r2.x2, M.r3.x2⟩,
   ⟨M.r0.x3, M.r1.x3, M.r2.x3, M.r3.x3⟩⟩

/-- Construct a 4x4 matrix from its four columns c0, c1, c2, c3. -/
def matOfCols (c0 c1 c2 c3 : Vec4) : Mat4 :=
  transpose ⟨c0, c1, c2, c3⟩

def matMul (A B : Mat4) : Mat4 :=
  let Bt := transpose B
  ⟨⟨dot A.r0 Bt.r0, dot A.r0 Bt.r1, dot A.r0 Bt.r2, dot A.r0 Bt.r3⟩,
   ⟨dot A.r1 Bt.r0, dot A.r1 Bt.r1, dot A.r1 Bt.r2, dot A.r1 Bt.r3⟩,
   ⟨dot A.r2 Bt.r0, dot A.r2 Bt.r1, dot A.r2 Bt.r2, dot A.r2 Bt.r3⟩,
   ⟨dot A.r3 Bt.r0, dot A.r3 Bt.r1, dot A.r3 Bt.r2, dot A.r3 Bt.r3⟩⟩

def scaleId (k : Int) : Mat4 :=
  ⟨⟨k, 0, 0, 0⟩,
   ⟨0, k, 0, 0⟩,
   ⟨0, 0, k, 0⟩,
   ⟨0, 0, 0, k⟩⟩

/-- Both Gram identities M^T M = k I_4 and M M^T = k I_4. -/
def BothGramId (M : Mat4) (k : Int) : Prop :=
  matMul (transpose M) M = scaleId k ∧ matMul M (transpose M) = scaleId k

/-! ### Signed Permutations (Hyperoctahedral Group B_4, order 384) -/

structure SignedPerm where
  p0 : Fin 4
  p1 : Fin 4
  p2 : Fin 4
  p3 : Fin 4
  s0 : Bool
  s1 : Bool
  s2 : Bool
  s3 : Bool
  deriving DecidableEq, Repr

def SignedPerm.isValid (sp : SignedPerm) : Bool :=
  (sp.p0 != sp.p1) && (sp.p0 != sp.p2) && (sp.p0 != sp.p3) &&
  (sp.p1 != sp.p2) && (sp.p1 != sp.p3) && (sp.p2 != sp.p3)

def signOfBool (neg : Bool) (x : Int) : Int :=
  if neg then -x else x

def applySignedPerm (sp : SignedPerm) (v : Vec4) : Vec4 :=
  ⟨signOfBool sp.s0 (v.get sp.p0),
   signOfBool sp.s1 (v.get sp.p1),
   signOfBool sp.s2 (v.get sp.p2),
   signOfBool sp.s3 (v.get sp.p3)⟩

def SignedPerm.rowVec (idx : Fin 4) (neg : Bool) : Vec4 :=
  let s : Int := if neg then -1 else 1
  match idx with
  | ⟨0, _⟩ => ⟨s, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, s, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, s, 0⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, s⟩

def SignedPerm.toMat (sp : SignedPerm) : Mat4 :=
  ⟨rowVec sp.p0 sp.s0, rowVec sp.p1 sp.s1, rowVec sp.p2 sp.s2, rowVec sp.p3 sp.s3⟩

/-- Signed-permutation equivalence: M_dst = P_L * M_src * P_R with valid signed permutations. -/
def SignedPermEquiv (M_src M_dst : Mat4) : Prop :=
  ∃ (pL pR : SignedPerm),
    pL.isValid = true ∧ pR.isValid = true ∧
    matMul (matMul pL.toMat M_src) pR.toMat = M_dst

/-! ### Finite Detector-Law Family (81 laws: exponents in {1,2,3} for primes 2,3,5,7) -/

structure DetectorLaw where
  e2 : Nat
  e3 : Nat
  e5 : Nat
  e7 : Nat
  deriving DecidableEq, Repr

def IsValidExp (e : Nat) : Prop := e = 1 ∨ e = 2 ∨ e = 3

def IsValidLaw (L : DetectorLaw) : Prop :=
  IsValidExp L.e2 ∧ IsValidExp L.e3 ∧ IsValidExp L.e5 ∧ IsValidExp L.e7

def bornLaw : DetectorLaw := ⟨2, 2, 2, 2⟩

def stripPrimeAux (p : Nat) : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | fuel + 1, n =>
      if n % p == 0 then
        let (k, r) := stripPrimeAux p fuel (n / p)
        (k + 1, r)
      else
        (0, n)

def stripPrime (p n : Nat) : Nat × Nat :=
  if n == 0 then (0, 0) else stripPrimeAux p n n

/-- Exact detector weight for an unsigned integer amplitude a = |z|. -/
def lawWeightNat (L : DetectorLaw) (a : Nat) : Nat :=
  if a == 0 then 0
  else
    let (v2, r1) := stripPrime 2 a
    let (v3, r2) := stripPrime 3 r1
    let (v5, r3) := stripPrime 5 r2
    let (v7, r4) := stripPrime 7 r3
    (2 ^ (L.e2 * v2)) * (3 ^ (L.e3 * v3)) * (5 ^ (L.e5 * v5)) * (7 ^ (L.e7 * v7)) * (r4 * r4)

def lawWeight (L : DetectorLaw) (z : Int) : Nat :=
  lawWeightNat L z.natAbs

def vecMass (L : DetectorLaw) (v : Vec4) : Nat :=
  lawWeight L v.x0 + lawWeight L v.x1 + lawWeight L v.x2 + lawWeight L v.x3

def listMass (L : DetectorLaw) : List Int → Nat
  | [] => 0
  | x :: xs => lawWeight L x + listMass L xs

/-! ### Primitive Circuit Words & Remote-Flag Conservation -/

inductive PrimStep where
  | applyM : PrimStep
  | applyMT : PrimStep
  | signPerm : SignedPerm → PrimStep
  deriving DecidableEq, Repr

def PrimStep.isValid : PrimStep → Bool
  | .applyM => true
  | .applyMT => true
  | .signPerm sp => sp.isValid

def WordValid : List PrimStep → Bool
  | [] => true
  | s :: rest => s.isValid && WordValid rest

def evalStep (M : Mat4) : PrimStep → Vec4 → Vec4
  | .applyM, v => matVec M v
  | .applyMT, v => matVec (transpose M) v
  | .signPerm sp, v => applySignedPerm sp v

/-- Evaluate a primitive word from left to right starting from initial state v. -/
def evalWord (M : Mat4) : List PrimStep → Vec4 → Vec4
  | [], v => v
  | s :: rest, v => evalWord M rest (evalStep M s v)

/-- Vertex depth: counts applications of M and M^T; signed permutations cost 0. -/
def vertexDepth : List PrimStep → Nat
  | [] => 0
  | .applyM :: rest => vertexDepth rest + 1
  | .applyMT :: rest => vertexDepth rest + 1
  | .signPerm _ :: rest => vertexDepth rest

/-- Remote-flag conservation under intervention A (either M or M^T) on state v with reference e0. -/
def FlagConserved (A : Mat4) (L : DetectorLaw) (v : Vec4) : Prop :=
  vecMass L (matVec A v) = vecMass L v * vecMass L (matVec A e0)

/-- Remote-flag conservation under both orientations M and M^T on state v. -/
def PreservesBothFlags (M : Mat4) (L : DetectorLaw) (v : Vec4) : Prop :=
  FlagConserved M L v ∧ FlagConserved (transpose M) L v

def IsZeroOrPow2 (n : Nat) : Prop :=
  n = 0 ∨ ∃ m : Nat, n = 2 ^ m

def AllZeroOrPow2 (v : Vec4) : Prop :=
  IsZeroOrPow2 v.x0.natAbs ∧ IsZeroOrPow2 v.x1.natAbs ∧
  IsZeroOrPow2 v.x2.natAbs ∧ IsZeroOrPow2 v.x3.natAbs

/-! ### Canonical Ternary Columns (40 columns) & Exact 14 Orthogonal Presentations -/

def tritList : List Int := [-1, 0, 1]

def vecLexGt (u v : Vec4) : Bool :=
  if u.x0 != v.x0 then u.x0 > v.x0
  else if u.x1 != v.x1 then u.x1 > v.x1
  else if u.x2 != v.x2 then u.x2 > v.x2
  else u.x3 > v.x3

def isTernaryEntry (x : Int) : Bool :=
  x == -1 || x == 0 || x == 1

def isCanonTernaryCol (v : Vec4) : Bool :=
  isTernaryEntry v.x0 && isTernaryEntry v.x1 &&
  isTernaryEntry v.x2 && isTernaryEntry v.x3 &&
  vecLexGt v ⟨-v.x0, -v.x1, -v.x2, -v.x3⟩

def allCanonCols : List Vec4 :=
  (tritList.flatMap fun a =>
   tritList.flatMap fun b =>
   tritList.flatMap fun c =>
   tritList.map fun d => ⟨a, b, c, d⟩).filter isCanonTernaryCol

def colL1Support (v : Vec4) : Nat :=
  v.x0.natAbs + v.x1.natAbs + v.x2.natAbs + v.x3.natAbs

/-- The exact 14 canonical orthogonal 4x4 ternary matrices (matching presentations.csv IDs). -/
-- k = 1 (1 non-mixing table: table 890)
def M_890 : Mat4 :=
  ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩

-- k = 2 (3 mixing tables: 10199, 41634, 51239)
def M_10199 : Mat4 :=
  ⟨⟨0, 0, 1, 1⟩, ⟨0, 0, -1, 1⟩, ⟨1, 1, 0, 0⟩, ⟨-1, 1, 0, 0⟩⟩

def M_41634 : Mat4 :=
  ⟨⟨0, 0, 1, 1⟩, ⟨1, 1, 0, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨0, 0, -1, 1⟩⟩

def M_51239 : Mat4 :=
  ⟨⟨0, 0, 1, 1⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, -1, 1⟩, ⟨-1, 1, 0, 0⟩⟩

-- k = 3 (8 mixing tables: 36671, 37152, 48128, 49002, 65824, 66530, 72447, 72760)
def M_36671 : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨-1, -1, 1, 0⟩, ⟨-1, 0, -1, 1⟩⟩

def M_37152 : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨-1, 0, -1, 1⟩, ⟨-1, -1, 1, 0⟩⟩

def M_48128 : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨-1, -1, 1, 0⟩, ⟨1, 0, 1, -1⟩⟩

def M_49002 : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨-1, 0, -1, 1⟩, ⟨1, 1, -1, 0⟩⟩

def M_65824 : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨1, 0, 1, -1⟩, ⟨-1, -1, 1, 0⟩⟩

def M_66530 : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨1, 1, -1, 0⟩, ⟨-1, 0, -1, 1⟩⟩

def M_72447 : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨1, 0, 1, -1⟩, ⟨1, 1, -1, 0⟩⟩

def M_72760 : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, 0, 1⟩, ⟨1, 1, -1, 0⟩, ⟨1, 0, 1, -1⟩⟩

-- k = 4 (2 mixing tables: 75606, 79595)
def M_75606 : Mat4 :=
  ⟨⟨1, 1, 1, 1⟩, ⟨-1, -1, 1, 1⟩, ⟨-1, 1, -1, 1⟩, ⟨-1, 1, 1, -1⟩⟩

def M_79595 : Mat4 :=
  ⟨⟨1, 1, 1, 1⟩, ⟨-1, -1, 1, 1⟩, ⟨-1, 1, -1, 1⟩, ⟨1, -1, -1, 1⟩⟩

def k1Tables : List Mat4 := [M_890]
def k2Tables : List Mat4 := [M_10199, M_41634, M_51239]
def k3Tables : List Mat4 := [M_36671, M_37152, M_48128, M_49002, M_65824, M_66530, M_72447, M_72760]
def k4Tables : List Mat4 := [M_75606, M_79595]

def allOrthogonalTernary14 : List (Nat × Mat4) :=
  [(1, M_890),
   (2, M_10199), (2, M_41634), (2, M_51239),
   (3, M_36671), (3, M_37152), (3, M_48128), (3, M_49002),
   (3, M_65824), (3, M_66530), (3, M_72447), (3, M_72760),
   (4, M_75606), (4, M_79595)]

/-- Non-orthogonal equal-support mixing tables for impostor controls (11347, 36459, 74217). -/
def M_11347_nonorth : Mat4 :=
  ⟨⟨0, 0, 1, 1⟩, ⟨0, 1, -1, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-1, 0, 0, 1⟩⟩

def M_36459_nonorth : Mat4 :=
  ⟨⟨0, 1, 1, 1⟩, ⟨1, -1, -1, 0⟩, ⟨-1, -1, 0, -1⟩, ⟨-1, 0, -1, -1⟩⟩

def M_74217_nonorth : Mat4 :=
  ⟨⟨1, 1, 1, 1⟩, ⟨-1, -1, -1, 1⟩, ⟨-1, -1, 1, -1⟩, ⟨-1, 1, -1, -1⟩⟩

/-! ### Three-Path Tagged-Mask Apparatus & Exact Rational Sorkin Residual I_3 -/

def bitSet (mask b : Nat) : Bool :=
  (mask / (2 ^ b)) % 2 == 1

def matEntry (M : Mat4) (r c : Fin 4) : Int :=
  match r with
  | ⟨0, _⟩ => M.r0.get c
  | ⟨1, _⟩ => M.r1.get c
  | ⟨2, _⟩ => M.r2.get c
  | ⟨3, _⟩ => M.r3.get c

def splitBlockEntry (M : Mat4) (u : Vec4) (mask flips block : Nat) (r : Fin 4) : Int :=
  let contrib (b : Fin 4) : Int :=
    let opened := (b.val < 3) && bitSet mask b.val
    let tgtBlock := if opened then 0 else 1 + b.val
    if tgtBlock == block then
      let ph : Int := if opened && bitSet flips b.val then -1 else 1
      ph * matEntry M r b * u.get b
    else 0
  contrib ⟨0, by decide⟩ + contrib ⟨1, by decide⟩ +
  contrib ⟨2, by decide⟩ + contrib ⟨3, by decide⟩

/-- Exact 20-slot amplitude vector for the 3-path tagged-mask apparatus. -/
def splitPaths (M : Mat4) (v : Vec4) (mask flips : Nat) : List Int :=
  let u := matVec M v
  let blk (b : Nat) : List Int :=
    [splitBlockEntry M u mask flips b ⟨0, by decide⟩,
     splitBlockEntry M u mask flips b ⟨1, by decide⟩,
     splitBlockEntry M u mask flips b ⟨2, by decide⟩,
     splitBlockEntry M u mask flips b ⟨3, by decide⟩]
  blk 0 ++ blk 1 ++ blk 2 ++ blk 3 ++ blk 4

/-- Exact unreduced rational number num / den. -/
structure RatQ where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

def ratAdd (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩

def ratSub (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩

def ratEq (a b : RatQ) : Prop :=
  0 < a.den ∧ 0 < b.den ∧ a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def maskBinProb (M : Mat4) (L : DetectorLaw) (v : Vec4) (mask flips : Nat) (r : Fin 4) : RatQ :=
  let out := splitPaths M v mask flips
  let u := matVec M v
  let amp := splitBlockEntry M u mask flips 0 r
  ⟨Int.ofNat (lawWeight L amp), listMass L out⟩

/-- Exact third-order Sorkin residual I_3 = p7 - p6 - p5 - p3 + p4 + p2 + p1 - p0. -/
def sorkinI3 (M : Mat4) (L : DetectorLaw) (v : Vec4) (flips : Nat) (r : Fin 4) : RatQ :=
  let p (m : Nat) := maskBinProb M L v m flips r
  ratSub
    (ratAdd (ratAdd (ratAdd (p 7) (p 4)) (p 2)) (p 1))
    (ratAdd (ratAdd (ratAdd (p 6) (p 5)) (p 3)) (p 0))

/-! ============================================================================
    THE 8 LOCKED HEADLINE PROPOSITIONS
    ============================================================================ -/

/-- Theorem 1: Unrestricted Born-rule uniqueness (Nat overlap + generic additive cancellative weights). -/
def UnrestrictedBornUniquenessProp : Prop :=
  (∀ (f : Nat → Nat) (p q t : Nat),
    0 < p + q → 0 < f 2 → f 0 = 0 → f 1 = 1 →
    p * f 2 = 2 * (p + q) → q * f 2 = 2 * (p + q) →
    (p = q → ∀ n, p * (f (n + 2) + f n) + t * (f (n + 1) + 1) = (2 * p + t) * (f (n + 1) + 1)) →
    p = q ∧ f 2 = 4 ∧ ∀ n, f n = n * n)
  ∧
  (∀ {A : Type} (add : A → A → A) (nat : Nat → A),
    (∀ i j, add (nat i) (nat j) = nat (i + j)) →
    (∀ a b c, add a c = add b c → a = b) →
    ∀ (f : Nat → A),
      f 0 = nat 0 → f 1 = nat 1 →
      (∀ n, add (f (n + 2)) (f n) = add (add (f (n + 1)) (f (n + 1))) (nat 2)) →
      ∀ n, f n = nat (n * n))

/-- Theorem 2: Universal equivalence between Born flag conservation on depth-1 basis states
    and column orthogonality M^T M = k I_4, plus universal Born quadratic law identity. -/
def BornFlagConservationIffOrthogonalProp : Prop :=
  (∀ a : Nat, lawWeightNat bornLaw a = a * a)
  ∧
  (∀ (M : Mat4) (k : Int),
    0 < k →
    sqNorm (matVec M e0) = k → sqNorm (matVec M e1) = k →
    sqNorm (matVec M e2) = k → sqNorm (matVec M e3) = k →
    sqNorm (matVec (transpose M) e0) = k →
    ((∀ j : Fin 4, sqNorm (matVec (transpose M) (matVec M (basisVec j))) = k * k) ↔
      matMul (transpose M) M = scaleId k))
  ∧
  (∀ (M : Mat4) (k : Int),
    BothGramId M k →
    ∀ v : Vec4, sqNorm (matVec M v) = k * sqNorm v ∧ sqNorm (matVec (transpose M) v) = k * sqNorm v)

/-- Theorem 3: Non-mixing k=1 total blindness — every signed permutation preserves branch mass
    and remote flags identically for all 81 laws and all vectors in Z^4. -/
def NonmixingK1TotalBlindnessProp : Prop :=
  (∀ (sp : SignedPerm) (L : DetectorLaw) (v : Vec4),
    sp.isValid = true →
    vecMass L (applySignedPerm sp v) = vecMass L v ∧
    vecMass L (applySignedPerm sp e0) = 1 ∧
    FlagConserved sp.toMat L v)
  ∧
  (∀ (L : DetectorLaw) (v : Vec4),
    PreservesBothFlags M_890 L v)

/-- Theorem 4: All-depth four-squares mod-8 power-of-two invariant and odd-prime blindness
    on primitive words for any k in {2, 4} orthogonal integer matrix. -/
def FourSquaresMod8Pow2InvariantProp : Prop :=
  (∀ a b c d : Nat,
    (a * a + b * b + c * c + d * d) % 8 = 0 →
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0)
  ∧
  (∀ e a b c d : Nat,
    a * a + b * b + c * c + d * d = 2 ^ e →
    IsZeroOrPow2 a ∧ IsZeroOrPow2 b ∧ IsZeroOrPow2 c ∧ IsZeroOrPow2 d)
  ∧
  (∀ (M : Mat4) (k : Nat),
    (k = 2 ∨ k = 4) →
    BothGramId M (Int.ofNat k) →
    ∀ (j : Fin 4) (w : List PrimStep),
      WordValid w = true →
      let v := evalWord M w (basisVec j)
      sqNormNat v = k ^ (vertexDepth w) ∧
      AllZeroOrPow2 v ∧
      ∀ (L : DetectorLaw), L.e2 = 2 →
        lawWeight L v.x0 = v.x0.natAbs * v.x0.natAbs ∧
        lawWeight L v.x1 = v.x1.natAbs * v.x1.natAbs ∧
        lawWeight L v.x2 = v.x2.natAbs * v.x2.natAbs ∧
        lawWeight L v.x3 = v.x3.natAbs * v.x3.natAbs ∧
        vecMass L v = vecMass bornLaw v ∧
        PreservesBothFlags M L v)

/-- Theorem 5: Complete exhaustive finite classification of all canonical 4x4 orthogonal
    ternary matrices across all C(40,4) = 91,390 presentations, plus single signed-permutation
    equivalence class per support k in {1, 2, 3, 4}. -/
def FiniteTernaryOrthogonalityClassificationProp : Prop :=
  allCanonCols.length = 40
  ∧
  (allCanonCols.filter (fun c => colL1Support c == 1)).length = 4 ∧
  (allCanonCols.filter (fun c => colL1Support c == 2)).length = 12 ∧
  (allCanonCols.filter (fun c => colL1Support c == 3)).length = 16 ∧
  (allCanonCols.filter (fun c => colL1Support c == 4)).length = 8
  ∧
  (∀ (c0 c1 c2 c3 : Vec4) (k : Nat),
    isCanonTernaryCol c0 = true → isCanonTernaryCol c1 = true →
    isCanonTernaryCol c2 = true → isCanonTernaryCol c3 = true →
    vecLexGt c1 c0 = true → vecLexGt c2 c1 = true → vecLexGt c3 c2 = true →
    (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) →
    (matMul (transpose (matOfCols c0 c1 c2 c3)) (matOfCols c0 c1 c2 c3) = scaleId (Int.ofNat k) ↔
      (k, matOfCols c0 c1 c2 c3) ∈ allOrthogonalTernary14))
  ∧
  (∀ pair ∈ allOrthogonalTernary14, BothGramId pair.2 (Int.ofNat pair.1))
  ∧
  (∀ M ∈ k2Tables, SignedPermEquiv M_10199 M) ∧
  (∀ M ∈ k3Tables, SignedPermEquiv M_36671 M) ∧
  (∀ M ∈ k4Tables, SignedPermEquiv M_75606 M)

/-- Theorem 6: Restricted Ternary Born-Rule Uniqueness across ALL 8 orthogonal k=3 mixing tables
    at exact preparation depth <= 3 (locking e3, e2 at depth 1; e5 at depth 2; e7 at depth 3). -/
def K3BornRuleUniquenessAll8Prop : Prop :=
  (∀ M ∈ k3Tables, ∀ L : DetectorLaw, IsValidLaw L →
    ((∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ 3 →
        PreservesBothFlags M L (evalWord M w e0)) ↔
      L = bornLaw))
  ∧
  (∀ M ∈ k3Tables, ∀ w : List PrimStep, WordValid w = true →
    PreservesBothFlags M bornLaw (evalWord M w e0))

/-- Theorem 7: Exact exponent locking on all 3 k=2 and both k=4 orthogonal tables,
    masked 3-path barrier break (forcing e3=2) and exact Sorkin I_3 residuals on k=4,
    and exact 107-survivor census accounting (81 + 8 + 18 = 107). -/
def K2AndK4LockingAndMaskedBreakProp : Prop :=
  -- (a) k = 2: depth-1 primitive flag conservation <=> e2 = 2, and all-depth primitive equivalence
  (∀ M ∈ k2Tables, ∀ L : DetectorLaw, IsValidLaw L →
    ((∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ 1 →
        PreservesBothFlags M L (evalWord M w e0)) ↔
      L.e2 = 2))
  ∧
  -- (b) k = 4: depth-1 primitive flag conservation <=> e2 = 2
  (∀ M ∈ k4Tables, ∀ L : DetectorLaw, IsValidLaw L →
    ((∀ w : List PrimStep, WordValid w = true → vertexDepth w ≤ 1 →
        PreservesBothFlags M L (evalWord M w e0)) ↔
      L.e2 = 2))
  ∧
  -- (c) k = 4 masked 3-path compound-flag break: forces e3 = 2 on BOTH 75606 and 79595
  (∀ M ∈ k4Tables, ∃ v : Vec4,
    (∃ w : List PrimStep, WordValid w = true ∧ vertexDepth w = 1 ∧ evalWord M w e0 = v) ∧
    ∀ L : DetectorLaw, IsValidLaw L → L.e2 = 2 →
      (listMass L (splitPaths M v 7 0) = vecMass L v * listMass L (splitPaths M e0 7 0) ↔
        L.e3 = 2))
  ∧
  -- (d) k = 4 exact Sorkin I_3 on e0, phase=0, bin=3 for BOTH 75606 and 79595
  (∀ M ∈ k4Tables, ∀ L : DetectorLaw, IsValidLaw L → L.e2 = 2 →
    (L.e3 = 2 → ratEq (sorkinI3 M L e0 0 ⟨3, by decide⟩) ⟨0, 1⟩) ∧
    (L.e3 = 1 → ratEq (sorkinI3 M L e0 0 ⟨3, by decide⟩) ⟨-21, 80⟩ ∧
                ¬ ratEq (sorkinI3 M L e0 0 ⟨3, by decide⟩) ⟨0, 1⟩) ∧
    (L.e3 = 3 → ratEq (sorkinI3 M L e0 0 ⟨3, by decide⟩) ⟨63, 272⟩ ∧
                ¬ ratEq (sorkinI3 M L e0 0 ⟨3, by decide⟩) ⟨0, 1⟩))
  ∧
  -- (e) All surviving k=4 laws (e2=2, e3=2) agree with Born rule on all masked counts {0,1,2,3,4,6}
  (∀ L : DetectorLaw, L.e2 = 2 → L.e3 = 2 →
    ∀ a ∈ ([0, 1, 2, 3, 4, 6] : List Nat), lawWeightNat L a = a * a)
  ∧
  -- (f) Exact survivor accounting across the 13 orthogonal mixing tables: 3*27 + 8*1 + 2*9 = 107
  (k2Tables.length * 27 + k3Tables.length * 1 + k4Tables.length * 9 = 107 ∧
   k2Tables.length + k3Tables.length + k4Tables.length = 13)

/-- Theorem 8: Explicit non-vacuity and impostor controls across k=2, k=3, k=4, and non-orthogonal tables. -/
def NonVacuityAndImpostorControlsProp : Prop :=
  -- (a) k=2 impostor e2=1 fails depth-1 flag conservation on M_10199
  (¬ FlagConserved M_10199 ⟨1, 2, 2, 2⟩ ⟨0, 0, 1, 1⟩)
  ∧
  -- (b) k=3 depth-by-depth impostors on M_36671
  (¬ FlagConserved (transpose M_36671) ⟨2, 1, 2, 2⟩ ⟨0, 1, -1, -1⟩) ∧
  (¬ FlagConserved M_36671 ⟨1, 2, 2, 2⟩ ⟨0, 1, -1, -1⟩) ∧
  (FlagConserved (transpose M_36671) ⟨2, 2, 1, 2⟩ ⟨0, 1, -1, -1⟩ ∧
   FlagConserved M_36671 ⟨2, 2, 1, 2⟩ ⟨0, 1, -1, -1⟩ ∧
   ¬ FlagConserved (transpose M_36671) ⟨2, 2, 1, 2⟩ ⟨1, -2, -2, 0⟩) ∧
  (FlagConserved (transpose M_36671) ⟨2, 2, 2, 3⟩ ⟨1, -2, -2, 0⟩ ∧
   ¬ FlagConserved (transpose M_36671) ⟨2, 2, 2, 3⟩ ⟨0, 5, -1, -1⟩)
  ∧
  -- (c) k=4 impostor (2,1,2,2) on M_75606 passes ALL primitive words at ALL depths yet fails masked flag & Sorkin
  ((∀ w : List PrimStep, WordValid w = true →
      PreservesBothFlags M_75606 ⟨2, 1, 2, 2⟩ (evalWord M_75606 w e0)) ∧
   listMass ⟨2, 1, 2, 2⟩ (splitPaths M_75606 ⟨-1, -1, -1, -1⟩ 7 0) ≠
     vecMass ⟨2, 1, 2, 2⟩ ⟨-1, -1, -1, -1⟩ * listMass ⟨2, 1, 2, 2⟩ (splitPaths M_75606 e0 7 0) ∧
   ¬ ratEq (sorkinI3 M_75606 ⟨2, 1, 2, 2⟩ e0 0 ⟨3, by decide⟩) ⟨0, 1⟩)
  ∧
  -- (d) Non-orthogonal equal-support mixing tables fail Born-rule flag conservation at depth 1
  (¬ FlagConserved (transpose M_11347_nonorth) bornLaw (matVec M_11347_nonorth e0)) ∧
  (¬ FlagConserved (transpose M_36459_nonorth) bornLaw (matVec M_36459_nonorth e0)) ∧
  (¬ FlagConserved (transpose M_74217_nonorth) bornLaw (matVec M_74217_nonorth e0))

end AletheiaSpec
