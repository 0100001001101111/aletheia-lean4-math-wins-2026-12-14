# Statement Faithfulness Audit — `Pilot1_CA57638241_HiddenBit11` (`PILOT1-CA57638241-W11`)

> **Codex Hostile Audit Errata & Scope Guardrails (2026-12-14 — BINDING):**
> 1. **Published charge count sequence is `0, 1, 2, 4, 8, 17` (`8` then `17`), NOT `16` then `17`:** `16` is the product prediction at range 12 (absent from the measured sequence). The `33` classes of local width-11 words count a different object (local conserved-window partitions vs extensive translation-equivalence charges).
> 2. **Palindromic mask `10001`, NOT reversal-symmetric overall:** Both `00101012001` and its reverse `10021010100` satisfy mask `10001`, yet `H` evaluates to `0` and `1` respectively (reversal changes `1,440` of `177,147` values). Describe `H` strictly as a **6-predicate XOR gated by palindromic mask `10001`**. The Lean theorems assert no reflection symmetry, optimal formula size, or minimal decision diagram.
> 3. **Window count (`65` proper contiguous windows):** There are `65` proper contiguous windows (`1 <= w' <= 10`, `s + w' <= 11`); `40` admit nonconstant moving detectors; `55` match as strings between `u` and `v`; `10` suffixes differ; all `65` detector signatures agree on `(u, v)`. An ordinary raw sensor of the last site distinguishes `(u, v)` immediately, but fails the transport law.
> 4. **Helper tables qualification:** The decoder formula uses no word lookup table, but the Lean proof in `formal/Conjectures.lean` (lines 309–369) uses `4` finite Boolean helper tables.
> 5. **Non-vacuity scope:** `NonVacuityControlProp` exhibits one nonconstant instance (`b3` at width 3, offset 0, identity relabeling); constant detectors exist at every width, and some choices of `pi` admit no detector at all. The theorem excludes raw non-transport observations, wider context, time-dependent encoders, and unrestricted histories.
> 6. **Novelty boundary (`PARTIAL_SUBCASE_NOVEL`, bounded):** The charge count `8 -> 17` and existence of extra glider structure are already public (`arXiv:2503.16593` / `SciPost Phys. 20, 145` / Zenodo `17117722`; `REDISCOVERY_NOT_NOVEL`). Only the explicit 6-predicate decoder, explicit separating pair `(u, v)`, and formal Lean/Nanoda cyclic-label impossibility proof were not found in the inspected sources. No claim of worldwide priority.
> 7. **Original `STATEMENT_FAITHFULNESS.md` SHA-256 in `formal/TARGET_LOCK.json`:** `25cecf3ff86fd3416f1d5dda4ed14e8137f39d6eb319519264f23919eb571ac9`.

---

- **Primary Source:** `arXiv:2503.16593v1` (Rule `57638241`, Fig. 1, Eq. 52) + Codex Pilot 1 Design (`CODEX_LEAN_YOLO_DESIGN.md` §4 Pilot 1)
- **Claim Authority:** `NONE` (pre-proof specification record)

## 1. Symbol-by-Symbol Translation Check (`SOURCE.tex` <-> `Spec.lean`)

| Source Object (`SOURCE.tex`) | Lean 4.36.0 Encoding (`Spec.lean`) | Faithfulness Notes |
|---|---|---|
| Local states $\{0,1,2\}$ | `AletheiaSpec.Color` (`c0`, `c1`, `c2`) | Exact 3-element inductive type with decidable equality. |
| Infinite 1D lattice $x : \mathbb{Z} \to \mathcal{C}$ | `AletheiaSpec.Config` (`Int -> Color`) | Exact infinite integer line, no finite truncation or boundary cutoffs. |
| Rule `57638241` Fig. 1 two-site gate $g$ | `AletheiaSpec.gate576` | Vacuum $(0,0) \mapsto (0,0)$; labels $1\dots 8$ mapped to $(5,7,6,3,8,2,4,1)$ under canonical Fig. 1 pair ordering `00, 01, 10, 11, 02, 20, 22, 12, 21`. |
| Brickwork tick $T = U_{\mathrm{odd}} \circ U_{\mathrm{even}}$ | `AletheiaSpec.tick` (`oddStep g (evenStep g x)`) | Even bonds $(2k, 2k+1)$ followed by odd bonds $(2k+1, 2k+2)$ via `isEvenInt i := (i % 2) == 0`. |
| $n$-tick iterate $T^n$ | `AletheiaSpec.iterTick` | Structural recursion on `n : Nat`. |
| Width-$w$ window $W(x, j, w)$ | `AletheiaSpec.window` | Exact contiguous slice `[x j, ..., x (j+w-1)]`. |
| Contiguous subword | `AletheiaSpec.subword` | `(xs.drop s).take w'`. |
| Published $w=3$ charge $b_3$ | `AletheiaSpec.b3` | `res3 w0 w1 w2 != c0` where `res3 = (w0 + g_L(w1, w2)) mod 3`. |
| New width-11 hidden bit $H_{11}$ | `AletheiaSpec.hiddenBit11` | Exact 6-predicate `GF(2)` XOR formula gated by palindromic mask `B = (1,0,0,0,1)` (overall bit is NOT reversal-symmetric). |
| Witness pair $(u_{11}, v_{11})$ | `AletheiaSpec.u11`, `AletheiaSpec.v11` | `[0,0,1,0,1,0,1,0,1,0,0]` vs `[0,0,1,0,1,0,1,0,1,0,2]`. |
| Theorem 1 (All-Time Induction) | `AletheiaSpec.AllTimeInductionProp` | Universal over any gate `g`, width `w`, even shift `2m`, readout `f`, time `n : Nat`, config `x`, anchor `2k+1`. |
| Theorem 2 (Calibration Controls) | `AletheiaSpec.CalibrationControlsProp` | Bijectivity + vacuum fix, pure swap streams, identity impossibility for all widths `w`, published `w=3` charge. |
| Theorem 3 (Width-11 Conservation) | `AletheiaSpec.HiddenBitAllTimeProp` | Pointwise `H11(W(T^n x, 2k+1-2n, 11)) = H11(W(x, 2k+1, 11))` for all `n, x, k`. |
| Theorem 4 (Separation & Impossibility) | `AletheiaSpec.SeparatingPairAndImpossibilityProp` | Separates `u11, v11` while proving `q(subword u11 s w') = q(subword v11 s w')` for ALL `1 <= w' <= 10`, `s + w' <= 11`, ANY label type `α`, ANY injective relabeling `pi`. |
| Non-Vacuity Control | `AletheiaSpec.NonVacuityControlProp` | Explicit infinite configs realizing `u11, v11` and explicit witness `b3` inhabiting the shorter-detector hypothesis. |

## 2. Anti-Vacuity & Scope Boundary (Original Pre-Audit Text — Read with Errata Above)

- Every hypothesis in Theorems 1–4 is explicitly inhabited and proved non-vacuous in `NonVacuityControlProp`.
- What is 100% Lean-4.36.0-certified (and replayed in `nanoda_bin 0.4.17`): the exact infinite-lattice dynamics of Rule `57638241`, all four calibration controls, all-time conservation of `hiddenBit11` for all `n : Nat` and all infinite configurations `x : Int -> Color`, separation of `(u11, v11)`, and universal impossibility for every strictly shorter moving detector (`1 <= w' <= 10`, `s + w' <= 11`, fixed or cyclic with injective relabeling `pi`) on all `65` proper contiguous subwindows.
- External paper bridge (outside Lean): direct reading of `arXiv:2503.16593v1` Figure 1 (p. 5) confirms all 9 pair mappings of `gate576`, and direct substitution in Eqs. (47)/(52) confirms `q^(4) = 8 - 12 b_3`.
