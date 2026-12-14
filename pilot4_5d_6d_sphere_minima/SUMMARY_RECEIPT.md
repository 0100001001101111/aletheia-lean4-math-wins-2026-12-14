# Summary Receipt — Pilot 4: 5D & 6D Sphere-Averaged Linear Skew-Frame Minima

- **Audit Date:** 2026-12-14
- **Verdict:** `4/4 CONFIRMED_EXACT_CLOSURE` (all `2D–6D` cells `d = 2..6, k = 1..9` complete: `45/45` resolved; full forbidden table `72/110` exact, `38` open)
- **Toolchain Verified:** Lean `4.36.0` (zero Mathlib, zero external packages), `leanchecker --fresh`, `lean4export 3.1.0`, `nanoda_bin 0.4.17` (independent Rust type checker)

## 1. Audited Exact Values & Codex-Approved Scope Wording

> For linear tangent fields on the unit sphere with the uniform mean squared Gram error, the four previously open minima in dimensions five and six have exact values. Lean 4.36.0 and Nanoda checked the integer inequalities and constructive witness statements. The real spectral reductions, the passage to the sphere objective, and the exact algebraic equality in five dimensions use additional mathematics outside Lean, proved and symbolically verified in the independent hostile audit. The 5D grid witness alone gives a strict upper improvement; it does not attain the irrational optimum.

| Cell `(d, k)` | Audit Verdict | Exact Minimum | Notes |
|---|---|---|---|
| `(5, 5)` | `CONFIRMED_EXACT_CLOSURE` | Unique root of `P_4` in `[1.469578, 1.469579]` (`≈ 1.4695786956902422159120860595468632`) | Degree-4 irreducible over `Q` (irreducible mod 19). Exact continuous `T >= 14` lower-bound family matches explicit real 5-field frame at `T* ≈ 14.01275854934523729954...`. Lean proves the `T = 14` lower bound `79216117/53903965` (`99.782909916%` of prior gap), strict grid witness `160735169841120263159417121331397/109375000000000000000000000000000`, and strict sign change of `P_4`. |
| `(6, 4)` | `CONFIRMED_EXACT_CLOSURE` | `127/213` (`≈ 0.59624413...`) | Matched by constructive 6×6 skew-matrix witness (`q = 1136/725`, `S = 725/71`, `N = 11600/71`). |
| `(6, 5)` | `CONFIRMED_EXACT_CLOSURE` | `20/21` (`≈ 0.95238095...`) | Matched by constructive 6×6 skew-matrix witness (`q = 112/85`, `S = 85/7`, `N = 1360/7`). |
| `(6, 6)` | `CONFIRMED_EXACT_CLOSURE` | `61/41` (`≈ 1.48780488...`) | Matched by constructive 6×6 skew-matrix witness (`q = 656/555`, `S = 555/41`, `N = 8880/41`). |

Exact irreducible quartic for `(5, 5)`:

```text
P_4(L) = 38373150875 L^4 - 303479243750 L^3 + 893778658320 L^2 - 1159995217754 L + 558647368565
```

### Explicit Scope Boundaries & Open Cells
- `(7, 4)` remains honestly **OPEN** between `52/175` and `296179126675376211685221098189/831895706399775544732211478528`.
- The 5 omitted cells in `d = 2..6` have zero error (complex structures for `k = 1` in `d = 2, 4, 6`; quaternionic `i, j, k` in `d = 4`), accounting for all `45/45` cells through `d = 6`.
- No claim covers nonlinear tangent fields, uniqueness of minimizers, or global priority.

## 2. Independent Kernel & Rust (`nanoda_bin 0.4.17`) Replay

- Fresh clean build (`LEAN_NUM_THREADS=1 lake build`) + `env -u LEAN_NUM_THREADS lake env leanchecker --fresh` passed `7/7` modules (`Spec`, `Warmup`, `Conjectures.Bridges`, `Conjectures.SixD`, `Conjectures.FiveFive`, `Conjectures`, `ProofAudit`).
- Combined NDJSON export: `402,761` lines, `3,651` declarations checked by `nanoda_bin 0.4.17`, `0` errors (`T = [propext, Classical.choice, Quot.sound]`).

| Locked Root Theorem | Axioms | Standalone Nanoda Declarations |
|---|---|---:|
| `calibration_old_55_lower` | `T` | 2,711 |
| `spectral_bridge_5d` | `T` | 3,185 |
| `five_five_global_lower_bound` | `T` | 3,246 |
| `five_five_sharper_witness_and_quartic` | `[]` (zero axioms) | 335 |
| `six_d_ricci_bridge` | `T` | 3,090 |
| `six_d_five_exact_closure` | `T` | 2,784 |
| `six_d_six_exact_closure` | `T` | 2,775 |
| `six_d_four_exact_closure` | `T` | 2,814 |
| `non_vacuity_and_impostor_control` | `[propext]` | 392 |
| `lagrange_equilateral_balance` | `T` | 2,687 |

- **Negative controls verified:** Proof-pointer corruption on 5D cone, 5D grid, and 6D 4-field roots all failed definitional equality (`src/tc.rs:955`, exit `101`); empty allowlist failed on `propext` (exit `1`); injected axiom on the zero-axiom grid theorem failed under `[]` (exit `1`).
- **Additional independent audit stress tests:** `0` violations across `400` dense non-commuting random integer tuples (`100` per cell) plus `200` directional 5D floating-point tests (`600` evaluations across `T = 14, 981/70, T*`), and exact SymPy verification of all `1,540` (5D) and `7,260` (6D) curvature coefficients plus all `T = 14 + u` leading principal determinants.

## 3. SHA-256 Verification Table (`formal/` — Byte-Identical to Hostile Audit)

| Path | Bytes | SHA-256 |
|---|---:|---|
| `formal/Spec.lean` | 19,361 | `1eea628ddf3d53f3e2ab5deff260b83a8de000e4181382ba0d73dc53d1934fb3` |
| `formal/Conjectures.lean` | 279 | `9063225dfed391df62496429ebcc457cec0791910ba6284c35a4cf97c1bd343a` |
| `formal/Conjectures/Bridges.lean` | 22,209 | `9e48a15efcef80706bc5f1247c3178fe2f9ec18eeca8c60b07b2188e059d4434` |
| `formal/Conjectures/FiveFive.lean` | 51,218 | `8e9997d14514ab7b0e0c094aa4b49c3604a306b9ab1cad3f45fdf28b7fd677ca` |
| `formal/Conjectures/SixD.lean` | 23,268 | `c65c8a1d0ae00af0bc3e94f1d78b38033e69fa61ce2cc116d43f85b87370174d` |
| `formal/Warmup.lean` | 225 | `af83af3bc21ed56e0f18e5071114dd514aed8463e80cb88100d82ec936fb26d1` |
| `formal/ProofAudit.lean` | 3,371 | `6a6cbba2a2eb75423cbde3eb87c3c7c6b68b3b4728261ee4d4575c418adcef90` |
| `formal/SOURCE.tex` | 6,277 | `3f76e5d5421cbd9260497969969b2fe1f5eb3f8cde9857aa568ae56a0e5cee7e` |
| `formal/TARGET_LOCK.json` | 1,444 | `0c3072d46f6e3f953731ba33155895c3afa14f382789e0edf3abae11380c00c5` |
| `formal/lakefile.toml` | 237 | `5a568cc5225dae9bce6f47803a384671bd3e1864e903195b372c3d768af2c91f` |
| `formal/lake-manifest.json` | 157 | `1146a5b02d9c769bc632945e6e0b72563ace6b8b87d5fb252c2017cf6505712c` |
| `formal/lean-toolchain` | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
