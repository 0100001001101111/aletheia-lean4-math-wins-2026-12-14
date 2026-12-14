# Summary Receipt — Pilot 1: Rule `57638241` Width-11 Hidden Conserved Bit

- **Audit Date:** 2026-12-14
- **Verdict:** `PARTIAL_SUBCASE_NOVEL` (bounded to sources examined; all 5 locked claims + warmup pass Lean `4.36.0` and `nanoda_bin 0.4.17`)
- **Primary Precedent:** Sharipov et al., `arXiv:2503.16593` / `SciPost Phys. 20, 145` (Rule `57638241`, Fig. 1, Table 6, Zenodo `17117722`)
- **Toolchain Verified:** Lean `4.36.0` (zero Mathlib, zero external packages), `leanchecker --fresh`, `lean4export 3.1.0`, `nanoda_bin 0.4.17`

## 1. Audited Result & Codex-Approved Scope Wording

On the infinite 1D 3-color reversible brickwork cellular automaton Rule `57638241`, the explicit width-11 Boolean readout `H` moves left by 2 sites per full tick (`j -> j - 2n`) for every infinite configuration and every odd starting site `j`:

```text
(y[2i+2], y[2i+3]) = g(w[2i+1], w[2i+2])     for i = 0..4
r[i] = (w[2i] + y[2i+2]) mod 3
B[i] = [r[i] != 0]
H = [B = 10001] AND (
      [r[0]=2] XOR [w[1]=0] XOR [y[4]=y[5]]
      XOR [w[5]=w[6]] XOR [y[9]=0] XOR [r[4]=1])
```

- **Exact formula characterization:** A **6-predicate XOR gated by palindromic mask `10001`**. It is explicitly **NOT reversal-symmetric overall**: both `00101012001` and its reverse `10021010100` have mask `10001`, yet evaluate to `0` and `1` respectively (reversal flips `1,440` of `177,147` words).
- **Explicit separating pair:** `u = 00101010100` (`H = 0`) vs `v = 00101010102` (`H = 1`).
- **Universal shorter-detector impossibility (`65` proper contiguous windows):** Every moving detector (`1 <= w' <= 10`, `s + w' <= 11`) with ANY label type and ANY injective cyclic relabeling `pi` assigns identical outputs to the corresponding subwords of `u` and `v`. Across all `65` proper contiguous windows (`40` admitting nonconstant moving detectors; `55` identical as strings; `10` differing suffixes), all `65` detector signatures agree. (An ordinary raw sensor of the last site separates `u` and `v` immediately, but fails the transport law.)
- **Published count vs. local partition counts:** The published extensive charge count sequence in `SciPost Phys. 20, 145` Table 6 is `0, 1, 2, 4, 8, 17` (`8` then `17`; `16` is the product prediction at range 12, absent from the measured sequence). At width 11 (odd start, `-2`), local moving-detector classes jump from `16` (width 10) to `33` (`32` aligned `b_3`-mask combinations, with the `10001` mask split into `2` equal components of `1,458` words each).
- **Helper tables qualification:** The decoder uses no word table; the Lean proof in `formal/Conjectures.lean` (lines 309–369) uses `4` finite Boolean helper tables.
- **Bounded novelty verdict (`PARTIAL_SUBCASE_NOVEL`):** Treat the charge count (`8 -> 17`) and existence of extra glider structure as `REDISCOVERY_NOT_NOVEL`. Only the explicit 6-predicate decoder, the separating pair `(u, v)`, and the formal Lean/Nanoda cyclic-label impossibility proof were absent from inspected sources (including the Zenodo `17117722` JLD2 deposit). No claim of worldwide priority.

## 2. Independent Kernel, Rust (`nanoda_bin 0.4.17`), SAT & Finite Verification

- Fresh clean build + `lake env leanchecker --fresh` passed on `Spec`, `Warmup`, `Conjectures`, `ProofAudit`.
- All 5 locked roots + warmup (`all_time_induction`, `calibration_controls`, `hidden_bit_11_all_time`, `separating_pair_and_shorter_impossibility`, `non_vacuity_control`, `lagrange_equilateral_balance`) depend only on `[propext, Classical.choice, Quot.sound]` (zero custom axioms, zero `sorry`).
- `leanexport 3.1.0` + `nanoda_bin 0.4.17` checked `3,335` declarations with `0` errors; proof-body corruption failed (`def_eq`), and removing `Classical.choice` from the allowlist failed.
- **Independent finite & SAT cross-checks:** All `4,782,969` transitions (`177,147` words × `27` left exteriors) preserved `B` and `H` (`78,732` on mask `10001`); flipping `H(u)` alone caused `54` violations; Glucose 4 SAT returned `UNSAT` on the 876-clause mismatch formula and `SAT` when deleting the last predicate; `12,288` periodic rings (`L = 32, 64`, `64` ticks, `786,432` checks) passed `100%`.

## 3. SHA-256 Verification Table (`formal/` — Byte-Identical to Hostile Audit)

| Path | Bytes | SHA-256 |
|---|---:|---|
| `formal/Spec.lean` | 8,337 | `0141348aae52c7b67b8b7e1be1066323af8676118351df3f7f00fb502126bea5` |
| `formal/Conjectures.lean` | 35,969 | `dc9842250012fde28557838f13c478f78434a52e74e96216aabeb07b6ca51a43` |
| `formal/Warmup.lean` | 205 | `4104736fe9cefbff75a3cd299314cd6b62bac7836eaafed8aa43ab35a3f60f4e` |
| `formal/ProofAudit.lean` | 2,756 | `1a13752c12909de5a202994c28b93d6e2277bea276e11f0b06baa2ffe69a526c` |
| `formal/SOURCE.tex` | 4,636 | `de8f880f25edd473efd1e05e55496b4cc4d0353015712b52caa5a035b7f13e22` |
| `formal/TARGET_LOCK.json` | 1,327 | `d035e325590e5eff10657cd9da1821951ce51605929bb9f049abe98ae4f6e2a7` |
| `formal/lakefile.toml` | 233 | `cd21e2691511af3ac2b6f03320c1ee667af3f7159780567345e566af1446512f` |
| `formal/lake-manifest.json` | 153 | `44a758660c29fa981464a564a476c08a709c90c64a80cb534d35502a550a2673` |
| `formal/lean-toolchain` | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
