# Summary Receipt — Pilot 5: Born Crucible Restricted Ternary Uniqueness & All-Depth Power-of-Two Invariant

- **Audit Date:** 2026-12-14
- **Verdict:** `CONFIRMED_WITH_SCOPE_CAVEATS`
- **Toolchain Verified:** Lean `4.36.0` (zero Mathlib, zero external packages), `leanchecker --fresh`, `lean4export 3.1.0`, `nanoda_bin 0.4.17`

## 1. Audited Result & Codex-Approved Scope Wording

> For canonical `4×4` ternary signed-path circuits, Lean classifies the `14` scaled-orthogonal tables. Within the `81` prime-exponent laws, preserving both primitive flags through preparation depth three selects the squared law on each of the eight `k = 3` tables. On the five `k = 2` or `k = 4` tables, primitive flags fix only the exponent of `2`. At every finite depth, each nonzero primitive amplitude has absolute value a power of two. A specified three-path mask also fixes the exponent of `3` on both `k = 4` tables. A separate exact replay of the registered scan found `107` surviving mixing pairs (`13` Born + `94` observationally Born-identical on all tested programs; `0` surviving pairs altered any tested probability). **These conclusions concern the stated model and instruments. They do NOT derive a physical law of nature.**

### Mandatory Scope Boundaries (from Hostile Audit)
1. **Strictly within canonical `4×4` ternary signed-path model and stated instruments:** No physical derivation of quantum mechanics or the Born rule is claimed.
2. **Boundary between Lean proofs and external computational census:**
   - The `107`-pair count in Theorem 7 (`Spec.lean:541–543`) is an arithmetic identity (`3*27 + 8*1 + 2*9 = 107`), not a Lean-internal census of filtered experiment rows.
   - All Bell/CHSH tests (`89,375` ordered CHSH scores, max `|S| = 2`), rejection of all `328` nonorthogonal mixing tables under all `26,240` non-Born pairs, the `k = 2` mask bank, and confirmation that depth `3` is minimal on `k = 3` lie **outside** Lean and were verified independently by exact Python replay of the registered scan (`91,390` canonical presentations, `16,166,304` primitive flag comparisons, `18,304` Sorkin `I_3` evaluations).

| Support `k` | Scaled-Orthogonal Mixing Tables | Primitive Laws / Table | Final Laws / Table | Final Surviving Pairs | Born Pairs | Born-Identical on Tested Programs |
|---:|---:|---:|---:|---:|---:|---:|
| `2` | 3 | 27 | 27 | 81 | 3 | 78 |
| `3` | 8 | 1 | 1 | 8 | 8 | 0 |
| `4` | 2 | 27 | 9 | 18 | 2 | 16 |
| **Total** | **13** (`+1` nonmixing `k=1` = `14` total) | — | — | **107** | **13** | **94** |

## 2. Independent Kernel & Rust (`nanoda_bin 0.4.17`) Replay

- Fresh clean build (`LEAN_NUM_THREADS=1 lake build`) + `env -u LEAN_NUM_THREADS lake env leanchecker --fresh` passed `8/8` modules (`Spec`, `Conjectures.Core`, `Warmup`, `Conjectures.Pow2Invariant`, `Conjectures.Classification`, `Conjectures.Locking`, `Conjectures`, `ProofAudit`).
- Combined NDJSON export: `233,546` lines, **`2,940` declarations** checked by `nanoda_bin 0.4.17`, `0` errors (SHA-256 `6f1855c2bc2e402626f04a560162152e2d857e108e0429ef23bfc0b8774290e3`); zero-axiom export (`unrestricted_born_uniqueness` alone): `9,845` lines, `221` declarations, `[]` axioms (SHA-256 `0a07273c5d0f78376dcf3d73fc9a8e83cc6fd563f7e298209ba1a057cc221cf8`).

| Locked Root Theorem | Axioms (`A = [propext, Classical.choice, Quot.sound]`) | Standalone Nanoda Declarations |
|---|---|---:|
| `unrestricted_born_uniqueness` | `[]` (zero axioms) | 221 |
| `born_flag_conservation_iff_orthogonal` | `A` | 1,348 |
| `nonmixing_k1_total_blindness` | `A` | 1,605 |
| `four_squares_mod8_pow2_invariant` | `A` | 2,571 |
| `finite_ternary_orthogonality_classification` | `A` | 2,313 |
| `k3_born_rule_uniqueness_all_8` | `A` | 2,331 |
| `k2_and_k4_locking_and_masked_break` | `A` | 2,686 |
| `non_vacuity_and_impostor_controls` | `A` | 2,601 |

- **Negative controls verified:** Proof substitution on Theorems 4 and 6 failed definitional equality (`src/tc.rs:955`, exit `101`); injected axiom `P5AuditUntrusted` on Theorem 8 failed under policy allowlist (exit `1`); empty allowlist failed on `propext` (exit `1`).

## 3. SHA-256 Verification Table (`formal/` — Lean & TeX Byte-Identical to Hostile Audit)

| Path | Bytes | SHA-256 |
|---|---:|---|
| `formal/Spec.lean` | 23,074 | `1b6833155861e9d8b2b4b35294671f0cc43c84e94e462d98b269ecf8e9e918c5` |
| `formal/Conjectures.lean` | 319 | `9e9f98fa80f5fb28c98b586eb815ba37218ca0b9f93b4b336c04749faa420196` |
| `formal/Conjectures/Core.lean` | 24,578 | `1a201b16a8566835c0f8d5d26b1a6aaf105df68ada482614f1e49de5f1ab6a19` |
| `formal/Conjectures/Pow2Invariant.lean` | 14,681 | `fd1615ad5871577fd62a5f5264c3ab2d107e16f14351bce3ad916e6535f0a7d8` |
| `formal/Conjectures/Classification.lean` | 12,763 | `4ed80032083cc2ce095cc3508db461d51fc80e5fdf483a12c5a1ba8103d45c66` |
| `formal/Conjectures/Locking.lean` | 39,761 | `3bab86a56a393609b7aa58700cd9e91f841215cae9078b8c7a73e7cb05d1c815` |
| `formal/Warmup.lean` | 251 | `39b9a946102328641724bacf7c444d2833573bbd545b9770d317e621fe3ce630` |
| `formal/ProofAudit.lean` | 3,410 | `c34ab19e8481a795289e14af5ba95cac987939ae3619348af236903cdcc96644` |
| `formal/SOURCE.tex` | 9,016 | `41021a630cbca3a5d3e66a224257a2ddccb795a0dd91285f275516f1739f687f` |
| `formal/TARGET_LOCK.json` (sanitized) | 1,460 | `ca4f00aa9e1e97a3dc1937986315151615721f734f3f12997d8fa0a1bdbf6a30` *(pre-sanitization internal path hash: `aaf6b8075881396c3c09f65a04d4415e715f70b012f45895693c18c528849702`)* |
| `formal/lakefile.toml` | 241 | `70f8abea03402acee7e2f79bfe62d3928359eebb555044e33b9a6822d1c0500c` |
| `formal/lake-manifest.json` | 161 | `9613dd8e5526fd0907451caa5c68f9384730fc8b5a8a548913e3b9e8879defdb` |
| `formal/lean-toolchain` | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
