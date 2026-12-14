# Statement Faithfulness Audit — `Pilot3_ArithmeticTensor_I6_Rigidity` (`PILOT3-ARITHMETIC-TENSOR-I6`)

> **Codex Hostile Audit Errata & Scope Guardrails (2026-12-14 — BINDING, Codex Save #37):**
> 1. **STRICT FIXED-`1/L^2`-GRID BOUNDARY (Codex Save #37):** The sharp optimum `min ||N||_F^2 = 4/L^2 + 2/L^4` for ALL integers `L >= 15` holds **strictly on the fixed `1/L^2` integer grid** (`L^2 A` integral, equivalently `L^2 N` integral, with `rank_Q(A) <= 2` and `P in L Z^{6x6}`). Allowing arbitrary rational denominators drops the infimum to **`0`** (e.g., two diagonal blocks `A_{ij} = T^{i-j}` with `T = k L`, `k >= 2` give squared error `4/T^2 + 2/T^4 -> 0`; at `L = 16, T = 32`, `2049/524288` beats `8208/524288`). Replace any "arbitrary rational matrices" phrasing with **"rational matrices of rank at most two whose entries have denominators dividing `L^2`"**.
> 2. **Attribution correction:** Replace "OpenAI's open problem" or "verbatim source" with **"a finite optimization question proposed in Codex Arena #4, inspired by OpenAI's arithmetic tensor work."** `formal/SOURCE.tex` is a reformulation with target claims.
> 3. **`d != 0` vs `d = 1` correction to Table Row 5 below:** The pre-audit remark that `d != 0` strictly enlarges the set of eligible integral matrices `B` over `d = 1` is **incorrect** (any integral matrix `B` of rational rank `<= 2` admits an integral lattice basis of width 2 with `d = 1`, while no scalar `d` can remove the integrality requirement `B = L^2 A`).
> 4. **Rigidity wording:** The locked theorem `I6ExactRigidityProp` states the **existential equality law** (`e = L Z - Z^2` for an integer `Z` with `||Z||_F^2 = 4` and `||Z^2||_F^2 = 2`). The signed-chain structure (`Z^3 = 0`, two disjoint 3-vertex signed chains) follows from supporting lemmas in `Rigidity.lean` (independently verified in the Codex audit), NOT as a literal conjunct of the locked headline theorem. Do NOT claim unique factors `(U, V)` or a unique decomposition.
> 5. **`I_7` prior work & thresholds:** The `I_7` grid exclusion (`L >= 11` in Lean) follows from prior work (Willy Nilsson, `certxiv:2612.00081`, Dec 13 2026, and also by elementary Hadamard diagonal dominance from `L >= 8`). Neither `11` nor `15` is proved to be a sharp threshold.
> 6. **Small scales `L in {2, 4, 8}`:** Unproved by this pilot. Report only **attained costs `18, 66, 258` and no lower feasible score recorded in sampled runs** (no exhaustive claim; the C++ search also contained two C++17 UB defects that did not affect the 6 Lean proofs).
> 7. **Axiom count note:** All 6 main Lean roots + warmup use exactly `[propext, Classical.choice, Quot.sound]` in this snapshot (drop any runner aside claiming 2 axioms).
> 8. **Original `STATEMENT_FAITHFULNESS.md` SHA-256 in `formal/TARGET_LOCK.json`:** `cdc9d1e5b1cc5a06a93d77a756628f094d09d42437d957425f89f2c4a817d478`.

---

- **Primary Source:** A finite optimization question proposed in Codex Arena #4 (`CODEX_LEAN_YOLO_DESIGN.md` §2 #4), inspired by OpenAI's Dec 11, 2026 `Arithmetic-tensor-geometry` preprint
- **Claim Authority:** `NONE` (pre-proof specification record)

## 1. Symbol-by-Symbol Translation Check (`SOURCE.tex` <-> `Spec.lean`)

| Source Object (`SOURCE.tex`) | Lean 4.36.0 Encoding (`Spec.lean`) | Faithfulness Notes |
|---|---|---|
| Integer matrix $M \in \mathbb{Z}^{n \times m}$ | `AletheiaSpec.Mat n m` (`Fin n → Fin m → Int`) | Exact finite index domain `Fin n`, arbitrary signed integers `Int`. |
| Matrix multiplication $A B$ | `AletheiaSpec.matMul` via `sumFin` | Exact finite sum $\sum_{t=0}^{k-1} A_{i,t} B_{t,j}$. |
| Identity matrix $I_n$ | `AletheiaSpec.matId n` | `1` if `i.val = j.val`, else `0`. |
| Squared Frobenius norm $\|e\|_F^2$ | `AletheiaSpec.frobSq e` | Exact sum $\sum_{i=0}^{n-1} \sum_{j=0}^{m-1} e_{i,j}^2$. |
| Rational rank $\le 2$ on fixed $1/L^2$ grid ($B = L^2 A \in \mathbb{Z}^{n \times n}$) | `d ≠ 0 ∧ ∀ i j, d * B i j = matMul U V i j` | Exact cleared-denominator characterization of $\operatorname{rank}_{\mathbb{Q}}(B) \le 2$ for integral $B = L^2 A$ (see Errata #1 and #3 above). |
| Cleared-denominator identity $L^2 I_n = B + L^3 \tilde{P} + e$ | `L * L * matId n i j = B i j + L * L * L * Ptilde i j + e i j` | Equivalent to $I_n = A + P + N$ with $A = B/L^2$, $P = L\tilde{P} \in L\mathbb{Z}^{n \times n}$, $N = e/L^2$ ($L^2 N = e \in \mathbb{Z}^{n \times n}$). |
| Theorem 1 (All-$L$ $I_6$ baseline) | `AletheiaSpec.TwoBlockBaselineProp` | Universal over all `L ≥ 2`, proves feasibility (`|e_{ij}| ≤ L`) and `frobSq e = 4 L^2 + 2`. |
| Theorem 2 ($I_7$ obstruction) | `AletheiaSpec.I7ObstructionProp` | Universal over all `L ≥ 11` on the fixed grid with entry bound (Lean proof of an existing implication from prior work). |
| Theorem 3 ($I_6$ global optimality on fixed `1/L^2` grid) | `AletheiaSpec.I6GlobalOptimalityProp` | Universal over all `L ≥ 15` and any rational rank-≤2 matrix with integral `L^2 A`, even without assuming `|e_{ij}| ≤ L`. |
| Theorem 4 (Codex Arena #4 corollary) | `AletheiaSpec.I6Pow2CorollaryProp` | Exact statement for `L = 2^s, s ≥ 4`, integer `U, V`, and `|e_{ij}| ≤ L`. |
| Theorem 5 (Exact structural rigidity) | `AletheiaSpec.I6ExactRigidityProp` | Proves every equality-attaining `e` (`frobSq e = 4 L^2 + 2`) equals `L * Z - Z^2` for an integer `Z` with `frobSq Z = 4` and `frobSq (Z^2) = 2`. |
| Non-vacuity control | `AletheiaSpec.NonVacuityControlProp` | Explicit `L = 16` witness attaining `1026` with `|e_{ij}| ≤ 16`. |

## 2. Anti-Vacuity & Scope Boundary (Original Pre-Audit Text — Read with Errata Above)

- Every hypothesis in Theorems 1, 3, 4, and 5 is explicitly inhabited and proved non-vacuous by `TwoBlockBaselineProp` and `NonVacuityControlProp`.
- **100% Lean-4.36.0-certified (and replayed in `nanoda_bin 0.4.17`):** Exact fixed-`1/L^2`-grid optimality `∑ e_{ij}^2 ≥ 4 L^2 + 2` (`min ||N||_F^2 = 4/L^2 + 2/L^4`) for ALL integers `L ≥ 15` (with or without `|N_{ij}| ≤ 1/L`), existential equality law `e = L Z - Z^2` (`||Z||_F^2 = 4, ||Z^2||_F^2 = 2`) for `L ≥ 15`, all-`L` (`L ≥ 2`) two-block construction, and fixed-grid `I_7` impossibility for `L ≥ 11` with entry bound.
- **Outside Lean / explicitly excluded:** Arbitrary-denominator continuous relaxations (where the infimum is `0`), small integer scales `2 <= L < 15` (including `L in {2, 4, 8}`), and sharpness of the threshold `15`.
