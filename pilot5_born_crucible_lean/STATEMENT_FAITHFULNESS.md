# Statement Faithfulness Audit — Pilot 5 (`PILOT5-BORN-CRUCIBLE-LEAN`)

> **Codex Hostile Audit Errata & Scope Guardrails (2026-12-14 — BINDING):**
> 1. **Strictly within canonical 4×4 ternary signed-path model and stated instruments:** All conclusions concern ONLY canonical 4×4 ternary (`{-1, 0, +1}`) signed-path circuits (`14` scaled-orthogonal tables), the `81` prime-exponent detector laws `(e_2, e_3, e_5, e_7) in {1,2,3}^4`, and the stated primitive/masked/Bell test instruments. **They do NOT derive a physical law of nature.**
> 2. **What Lean certifies vs. what the separate computational replay certifies:** All 8 locked theorems pass Lean 4.36.0, `leanchecker --fresh`, and `nanoda_bin 0.4.17` (`unrestricted_born_uniqueness` with `[]` axioms; the other 7 with `[propext, Classical.choice, Quot.sound]`). However, the 8 Lean theorems do **not** certify the entire registered scan end-to-end:
>    - The final `107`-pair census conjunct in Theorem 7 (`Spec.lean:541-543`) multiplies list lengths by the literals `27`, `1`, and `9` (`3*27 + 8*1 + 2*9 = 107`); it does not count a set dynamically filtered by the experiment.
>    - All Bell/CHSH tests (`89,375` ordered CHSH scores, max `|S| = 2`), rejection of all `328` nonorthogonal mixing tables under all `26,240` non-Born pairs, the `k = 2` mask bank, and proof that `depth = 3` is the *minimal* sufficient depth on `k = 3` lie **outside** the Lean proofs and are instead established by independent exact Python replay of the registered scan (`107` surviving mixing pairs = `13` Born + `94` Born-identical on all tested programs; `0` surviving pairs altered any tested probability).
> 3. **Clause (e) of Theorem 7:** Proves agreement on the supplied list `{0, 1, 2, 3, 4, 6}`; it does not prove inside Lean that the entire device library exposes only those magnitudes.
> 4. **Sanitization note:** Original pre-sanitization SHA-256 of `formal/STATEMENT_FAITHFULNESS.md` in `formal/TARGET_LOCK.json` is `7aaf4fdd6b8bafb38a1e05a0d111db9877e7ec896c3ded3f25a0d7e372fcd0f2` (internal local filesystem path removed below).

---

This document maps each mathematical definition and theorem in `SOURCE.tex` and the read-only source investigation `emergent_physics_2026-12-10/run_v1a_born_crucible` (`RESULTS_EMERGENT_V1A_SCAN.md`, `Unrestricted.lean`, `receipts/experiment_contract.md`, `receipts/power_of_two_invariant.md`) to its exact Lean 4.36.0 formalization in `Spec.lean`.

## 1. Faithful Definition Mapping

| Source Concept (`run_v1a_born_crucible` / `SOURCE.tex`) | Exact Lean 4.36.0 Definition (`Spec.lean`) | Faithfulness Notes |
|---|---|---|
| 4-port integer amplitudes $v \in \mathbb{Z}^4$ & squared norm $\|v\|_2^2$ | `Vec4`, `dot`, `sqNorm`, `sqNormNat` | Exact 4-coordinate `Int` structure; `sqNormNat` uses `natAbs` so `sqNorm v = Int.ofNat (sqNormNat v)`. |
| $4 \times 4$ integer mixing matrix $M$, $M^T$, $M^T M = k I_4$, $M M^T = k I_4$ | `Mat4`, `transpose`, `matVec`, `matMul`, `scaleId`, `BothGramId` | Exact row-major $4\times 4$ matrix arithmetic with `matOfCols c0 c1 c2 c3 = transpose ⟨c0, c1, c2, c3⟩`. |
| Signed permutations $P \in B_4$ ($|B_4| = 384$) | `SignedPerm`, `SignedPerm.isValid`, `applySignedPerm`, `SignedPerm.toMat`, `SignedPermEquiv` | `isValid` enforces pairwise distinctness of `(p0,p1,p2,p3) : Fin 4` (bijection of 4 ports), with 4 independent sign booleans `(s0,s1,s2,s3)`. |
| 40 canonical ternary columns ($v \in \{-1,0,1\}^4$, $v >_{\mathrm{lex}} -v$) | `isCanonTernaryCol`, `vecLexGt`, `allCanonCols`, `colL1Support` | Matches source canonical column order identically (`4 + 12 + 16 + 8 = 40`). |
| 81 detector laws $L = (e_2, e_3, e_5, e_7) \in \{1,2,3\}^4$ and Born law $(2,2,2,2)$ | `DetectorLaw`, `IsValidExp`, `IsValidLaw`, `bornLaw`, `stripPrime`, `lawWeightNat`, `lawWeight`, `vecMass` | Exact prime-valuation weight $2^{e_2 v_2} 3^{e_3 v_3} 5^{e_5 v_5} 7^{e_7 v_7} r^2$; structurally recursive on `fuel = a` with zero Mathlib and zero well-founded recursion axioms. |
| Primitive circuit word $w$ and vertex depth $h(w)$ | `PrimStep`, `WordValid`, `evalWord`, `vertexDepth` | Each `applyM` / `applyMT` increments depth by 1; each valid `signPerm` costs depth 0 (matches `experiment_contract.md`). |
| Remote-flag conservation $W_L(Av) / (W_L(Av) + W_L(Ae_0)) = W_L(v) / (W_L(v) + 1)$ | `FlagConserved`, `PreservesBothFlags` | Exact cross-multiplied integer equivalence $W_L(Av) = W_L(v) \cdot W_L(Ae_0)$. |
| 3-path tagged-mask apparatus (20 bins: 4 transmitted + 16 dumps) & Sorkin $I_3$ | `splitBlockEntry`, `splitPaths`, `RatQ`, `ratEq`, `maskBinProb`, `sorkinI3` | Matches exact 20-slot tagged-mask and $I_3 = \sum_{m=0}^7 (-1)^{3 - \mathrm{popcount}(m)} p_m$. |
| The 14 canonical orthogonal ternary presentations & 3 non-orthogonal controls | `M_890`, `M_10199`..`M_79595`, `allOrthogonalTernary14`, `M_11347_nonorth`, `M_36459_nonorth`, `M_74217_nonorth` | Verified byte-for-byte against `presentations.csv` (all `91,390` rows checked in independent audit). |

## 2. Locked Headline Theorem Mapping

| # | `ProofAudit.lean` / `Conjectures.lean` Theorem | Locked `Spec.lean` Proposition | What Is Certified |
|---|---|---|---|
| 1 | `unrestricted_born_uniqueness` | `AletheiaSpec.UnrestrictedBornUniquenessProp` | Exact unrestricted overlap & recurrence theorem (`∀ n, f n = n*n`), plus generic additive right-cancellative weight system (`[]` axioms). |
| 2 | `born_flag_conservation_iff_orthogonal` | `AletheiaSpec.BornFlagConservationIffOrthogonalProp` | Universal Born quadratic identity `lawWeightNat bornLaw a = a * a`, universal depth-1 Born flag conservation $\iff M^T M = k I_4$, and converse norm scaling on all $\mathbb{Z}^4$. |
| 3 | `nonmixing_k1_total_blindness` | `AletheiaSpec.NonmixingK1TotalBlindnessProp` | Every signed permutation $P \in B_4$ and table `890` preserve branch mass and remote flags for all 81 laws and all $v \in \mathbb{Z}^4$. |
| 4 | `four_squares_mod8_pow2_invariant` | `AletheiaSpec.FourSquaresMod8Pow2InvariantProp` | Four-squares mod-8 descent, all-depth $k \in \{2,4\}$ power-of-two coordinate invariant for arbitrary `w : List PrimStep`, and all-depth bin-by-bin Born equivalence for all 27 laws with `e2 = 2`. |
| 5 | `finite_ternary_orthogonality_classification` | `AletheiaSpec.FiniteTernaryOrthogonalityClassificationProp` | Complete exhaustive classification over ALL ordered quadruples of canonical ternary columns (`4 + 12 + 16 + 8 = 40`): $M^T M = k I_4 \iff (k, M) \in$ exact 14 tables, all satisfy $M M^T = k I_4$, and each $k \in \{2,3,4\}$ forms one signed-permutation class. |
| 6 | `k3_born_rule_uniqueness_all_8` | `AletheiaSpec.K3BornRuleUniquenessAll8Prop` | For ALL 8 orthogonal $k=3$ tables and ALL 81 valid laws $L$, depth $\le 3$ primitive remote-flag conservation holds $\iff L = L_{\mathrm{Born}} = (2,2,2,2)$ (and `bornLaw` passes all depths). |
| 7 | `k2_and_k4_locking_and_masked_break` | `AletheiaSpec.K2AndK4LockingAndMaskedBreakProp` | Exact $e_2=2$ locking on $k=2$ (`3` tables) and $k=4$ (`2` tables); 3-path masked compound-flag break locking $e_3=2$ on BOTH `75606` and `79595`; exact Sorkin $I_3 \in \{0, -21/80, +63/272\}$; agreement on `{0,1,2,3,4,6}`; arithmetic identity `3*27 + 8*1 + 2*9 = 107` (see Errata #2 above for scan-level replay). |
| 8 | `non_vacuity_and_impostor_controls` | `AletheiaSpec.NonVacuityAndImpostorControlsProp` | Explicit failing non-Born witnesses at $k=2$ (depth 1), $k=3$ (depths 1,1,2,3), $k=4$ (all-depth primitive pass + masked flag & Sorkin fail), and 3 non-orthogonal mixing tables (`11347`, `36459`, `74217`) failing Born flag conservation at depth 1. |
