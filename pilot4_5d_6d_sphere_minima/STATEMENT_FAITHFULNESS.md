# Statement Faithfulness Audit — `Pilot4_DimR3Minima_5_5_And_6D` (`PILOT4-DIM-R3-MINIMA-5-5`)

> **Codex Hostile Audit Errata & Scope Guardrails (2026-12-14 — BINDING):**
> 1. **Exact scope of Lean 4.36.0 + `nanoda_bin 0.4.17` certification:** Lean and Nanoda independently checked all 10 locked integer/cleared-denominator inequalities and constructive witness statements. They do **not** by themselves certify any of the four global minima over real matrices.
> 2. **Real spectral reductions & exact 5D algebraic equality:** The real spectral reductions, passage to the sphere-averaged Gram error objective, and exact algebraic equality in 5D (closing the `(5,5)` gap via a continuous `T >= 14` family of lower bounds matched by an explicit real 5-field frame at `T* ≈ 14.012758549...`) rely on additional real/symbolic mathematics outside Lean, proved and checked in the independent Codex hostile audit.
> 3. **Correction to Section 2 below:** Section 2 of the original pre-audit note attributed too much to continuity and the Python recount (`code/02_recount.py` alone checks `T = 14`, grid signs, witnesses, and three principal square identities; it does not prove the `981/70` bound, equality at `T*`, or the full spectral case split). The 5D grid witness alone strictly beats the prior upper bound (`160735169841120263159417121331397 / 109375000000000000000000000000000`), but does **not** attain the irrational quartic optimum (`unique root of P_4 in [1.469578, 1.469579], ~1.4695786956902422159120860595468632`). The 5D zero-slack integer point is a minimizer of a relaxed quadratic form, not a frame at that value.
> 4. **Minor notation notes:** The scale symbol in `SOURCE.tex` Theorem 5 means `tr G` (half the opening field trace). In `Conjectures/SixD.lean`, the checked equalities use `32356` and `22096` (an adjacent comment reads `32348` and `22156`).
> 5. **Open boundary:** With these 4 closures, all `45/45` cells for `d = 2..6, k = 1..9` are resolved (`72/110` exact and `38` open in the full forbidden table). `(7,4)` stays honestly open between `52/175` and `296179126675376211685221098189/831895706399775544732211478528`. No claim covers nonlinear tangent fields, uniqueness of minimizers, or global priority.
> 6. **Sanitization note:** Original pre-sanitization SHA-256 of `formal/STATEMENT_FAITHFULNESS.md` in `formal/TARGET_LOCK.json` is `fea71da175885a5d35a82768c60835729e3db8c138bb1e517b8d73ec12e45f94` (internal local filesystem path removed below).

---

- **Primary Source:** `higher_dim_agents_4d10d_2026-12-10/run_r3_minima_9d` (`PROOFS.md`, `COLD_CASES.md`, `RESULTS_DIM_R3_MINIMA_9D.md`, `tables/forbidden_110.csv`, `tables/frame_witnesses.json`)
- **Claim Authority:** `NONE` (pre-proof specification record)

## 1. Symbol-by-Symbol Translation Check (`SOURCE.tex` <-> `Spec.lean`)

| Source Object (`SOURCE.tex`) | Lean 4.36.0 Encoding (`Spec.lean`) | Faithfulness Notes |
|---|---|---|
| Skew-symmetric matrix $B \in \mathfrak{so}(d,\mathbb{Z})$ | `AletheiaSpec.isSkew B` (`∀ i j, B i j + B j i = 0`) | Exact entrywise skew-symmetry on `Fin d × Fin d`. |
| Sphere-averaged frame error $L(A_1,\dots,A_k)$ for $A_r = \sqrt{c_r / D}\, B_r$ | `frameErrorNum d k D c B / frameErrorDen d D` | Exact cleared-denominator integer evaluation directly from `B_i^T B_j`, `tr(B_i^T B_j)`, and `\|B_i^T B_j + B_j^T B_i\|_F^2`. |
| Ordered 5D spectral cone ($\lambda_1 \ge \dots \ge \lambda_5 \ge 0$, $r_1 \ge \dots \ge r_4 \ge 0$) | `coneLam v`, `coneR v`, `coneRho v` for `v : Fin 9 → Int`, `∀ i, 0 ≤ v i` | Exact bijection between nonnegative gap coordinates `v` and the ordered 9D eigenvalue cone. |
| Theorem 1 (Calibration & strict improvement) | `AletheiaSpec.CalibrationOld55LowerProp` | Reproduces prior `(5,5)` scalar lower bound `46/29` (`169/115`) and proves strict rational chain `169/115 < 79216117/53903965 < L_{5,5}^{new} < L_{5,5}^{old}`. |
| Theorem 2 (5D Exact Spectral Bridge) | `AletheiaSpec.SpectralBridge5DProp` | Universal over all integers `a_n > a_d > 0`, `y_n ≥ Y_lo ≥ 0`, `M_hi ≥ M`, `a_n|t| + a_d|x| ≤ a_d M`. |
| Theorem 3 (`(5,5)` universal 9D cone lower bound) | `AletheiaSpec.FiveFiveGlobalLowerBoundProp` | Universal over all `v ≥ 0` in BOTH Case 1 (`W_1 ≥ c δ_2`) and Case 2 (`W_1 ≤ c δ_2`) at Pythagorean `α = 195/28`, proving `q ≥ 10780793/6796561` (`E*(5,5) ≥ 79216117/53903965`). |
| Theorem 4 (Sharper `(5,5)` witness & quartic bracket) | `AletheiaSpec.FiveFiveSharperWitnessAndQuarticProp` | Direct evaluation of explicit 5×5 skew-symmetric grid matrices (`den = 10^8`) strictly beating the prior UB, plus strict sign change of exact quartic `P_4` across `[79216117/53903965, L_{5,5}^{new}]`. |
| Theorem 5 (6D coupled 4-form + Ricci bridge) | `AletheiaSpec.SixDRicciBridgeProp` | Universal cleared-denominator proofs of the 2-plane trace identity, Ricci quadratic completion, and rank-`k` Schur-complement inequality. |
| Theorem 6 (Exact closure `E*(6,5) = 20/21`) | `AletheiaSpec.SixDFiveExactClosureProp` | Universal over all `0 ≤ c ≤ b ≤ a` (zero dyadic boxes), all `σ = ±1` eigenvalue subcases + Rayleigh bound, plus direct verification of the `20/21` 6×6 skew-matrix witness. |
| Theorem 7 (Exact closure `E*(6,6) = 61/41`) | `AletheiaSpec.SixDSixExactClosureProp` | Universal over all `0 ≤ c ≤ b ≤ a` (zero dyadic boxes), all `σ = ±1` eigenvalue subcases + Rayleigh bound, plus direct verification of the `61/41` 6×6 skew-matrix witness. |
| Theorem 8 (Exact closure `E*(6,4) = 127/213`) | `AletheiaSpec.SixDFourExactClosureProp` | Universal over all `0 ≤ c ≤ b ≤ a` (zero dyadic boxes), Region 1 (`λ=1/2`) & Region 2 (`λ=1/4`), all `σ = ±1` eigenvalue subcases + principal minors + Rayleigh bounds, plus direct verification of the `127/213` 6×6 skew-matrix witness. |
| Theorem 9 (Non-vacuity & equality-obstruction control) | `AletheiaSpec.NonVacuityAndImpostorControlProp` | Explicit zero-slack equality witnesses for all four cells plus the old `(5,5)` obstruction `149 ≠ 146`. |

## 2. Anti-Vacuity & Scope Boundary (Original Pre-Audit Text — Read with Errata Above)

- Every universal hypothesis is explicitly inhabited by concrete integer witnesses verified in Theorems 4, 6, 7, 8, and 9.
- **100% Lean-4.36.0-certified (cleared-denominator `Int`):** All algebraic bridges (5D spectral bridge, 6D Ricci-decoupling & Schur bridge), all universal cone/triangle SOS lower bounds for `(5,5)` (`α = 195/28`), `(6,4) = 127/213`, `(6,5) = 20/21`, `(6,6) = 61/41`, all constructive skew-matrix witness evaluations, and the exact quartic sign-change bracket for `E*(5,5)`.
- **Analytical real-matrix bridges outside zero-Mathlib `Int` core:** Real orthogonal diagonalization, von Neumann trace rearrangement (`tr(P H) ≤ ∑ δ_j μ_j`), the 4-form curvature identity `N = ||C||^2 + 6||G||^2 - 6||Proj_{Λ^4} G||^2` (separately verified exhaustively over all 1,540 5D and 7,260 6D bilinear coefficients), and the exact `T >= 14` real certificate + matching attaining 5-field real frame proving exact algebraic equality at the unique root of `P_4` in `[1.469578, 1.469579]` (supplied and symbolically verified in the Codex hostile audit; see `SUMMARY_RECEIPT.md`).
