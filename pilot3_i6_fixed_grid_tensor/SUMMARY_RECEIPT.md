# Summary Receipt — Pilot 3: `I_6` Sharp Fixed-Grid Rank-2 Optimality & Rigidity (`L >= 15`)

- **Audit Date:** 2026-12-14
- **Verdict:** `PARTIAL_SUBCASE_NOVEL` (bounded prior-art judgment) + **Codex Save #37 Strict Fixed-`1/L^2`-Grid Scope Boundary**
- **Origin:** A finite optimization question proposed in Codex Arena #4, inspired by OpenAI's Dec 11, 2026 `Arithmetic-tensor-geometry` preprint (and compared against Willy Nilsson, `certxiv:2612.00081`, Dec 13, 2026)
- **Toolchain Verified:** Lean `4.36.0` (zero Mathlib, zero external packages), `leanchecker --fresh`, `lean4export 3.1.0`, `nanoda_bin 0.4.17`

## 1. Audited Result & Codex-Approved Scope Wording (Codex Save #37)

> Let `L >= 15` be an integer. Write `I_6 = A + P + N`, where `L^2 A` is integral, `rank_Q(A) <= 2`, and `P in L Z^{6x6}` (equivalently, require `L^2 N` integral in place of the grid condition on `A`). Then:
>
> `min ||N||_F^2 = 4/L^2 + 2/L^4`
>
> The minimum is the same with or without the entry bound `|N_{ij}| <= 1/L`. For every minimizer, `e = L^2 N = L Z - Z^2` for an integer matrix `Z` with `||Z||_F^2 = 4` and `||Z^2||_F^2 = 2`. The two-block construction attains this value. At `L = 16`, the scaled cost is `1026` and the real squared error is `513/32768`.

### Mandatory Scope Guardrails (Codex Save #37)
1. **Fixed `1/L^2` grid ONLY — continuous relaxation refuted:** Allowing arbitrary rational denominators drops the infimum to **`0`**! Specifically, two diagonal blocks `A_{ij} = T^{i-j}` with `T = k L` (`k >= 2`) give `P/L` integral, `max |N_{ij}| = 1/T <= 1/L`, and squared error `4/T^2 + 2/T^4 -> 0` (at `L = 16, T = 32`: `2049/524288` vs fixed-grid optimum `8208/524288`). Every eligible `A` must be a **rational matrix of rank at most two whose entries have denominators dividing `L^2`**.
2. **Rigidity scope:** The locked theorem `i6_exact_rigidity` states the existential equality law (`e = L Z - Z^2`, `||Z||_F^2 = 4`, `||Z^2||_F^2 = 2`). The signed-chain structure (`Z^3 = 0`, two disjoint 3-vertex signed paths) follows from supporting lemmas in `Conjectures/Rigidity.lean` (verified independently in the Codex audit), not as a literal conjunct of the headline theorem. Do NOT claim unique factors `(U, V)` or a unique decomposition.
3. **`I_7` obstruction follows from prior work:** The `I_7` fixed-grid exclusion (`L >= 11` in Lean with entry bound) is a Lean formalization of an implication already following from Willy Nilsson (`certxiv:2612.00081`) and elementary Hadamard diagonal dominance (`L >= 8`). Neither `11` nor `15` is proved to be a sharp threshold.
4. **Small scales `L in {2, 4, 8}` remain unproved:** Report only **attained costs `18, 66, 258` and no lower feasible score recorded in sampled runs** (`2 <= L < 15` is outside the Lean lower-bound proof; two C++17 UB defects in the exploratory search did not affect the 6 Lean proofs).

## 2. Independent Kernel & Rust (`nanoda_bin 0.4.17`) Replay

- `env -u LEAN_NUM_THREADS lake env leanchecker --fresh` passed `7/7` modules (`Spec`, `Warmup`, `Conjectures.Det`, `Conjectures.Bounds`, `Conjectures.Rigidity`, `Conjectures`, `ProofAudit`).
- All 6 main roots (`two_block_baseline`, `i7_obstruction`, `i6_global_optimality`, `i6_pow2_corollary`, `i6_exact_rigidity`, `non_vacuity_control`) plus warmup use **exactly `[propext, Classical.choice, Quot.sound]`** (zero custom axioms, zero `sorry`).
- `leanexport 3.1.0` + `nanoda_bin 0.4.17` passed with **`3,609` declarations** (`28,403,799` bytes NDJSON, SHA-256 `393208bfd355f6603cb612ec030e0aaaf91395748f8c3eb02bf91198f0f851f2`) and `0` errors; warmup passed with `2,687` declarations.
- **Negative controls verified:** Proof-body corruption on all 6 roots + warmup failed definitional equality (`src/tc.rs:955`, exit `101`); removing `Classical.choice` from the allowlist failed (exit `1`).

## 3. SHA-256 Verification Table (`formal/` — Byte-Identical to Hostile Audit)

| Path | Bytes | SHA-256 |
|---|---:|---|
| `formal/Spec.lean` | 4,101 | `56720211cca091252ddd8af909dd490164192749a76ff338a3b5a2bb9d70ad75` |
| `formal/Conjectures.lean` | 7,634 | `6e46ab62363730aa93b103b73419352e385509e331ad61e95ce14b4ae5787905` |
| `formal/Conjectures/Det.lean` | 91,814 | `ab320eb50a8add36722ab04d44727662820457c8049c1dcf3dbae54319f379dc` |
| `formal/Conjectures/Bounds.lean` | 136,198 | `2e32fa728785625fde645247f551845c55ad90670839e0b44c3afa886c5bcdb6` |
| `formal/Conjectures/Rigidity.lean` | 70,056 | `6a921968884a97f112055a88cb6132d0f89cf2cc217a0bb675c20137d08cae7f` |
| `formal/Warmup.lean` | 205 | `4104736fe9cefbff75a3cd299314cd6b62bac7836eaafed8aa43ab35a3f60f4e` |
| `formal/ProofAudit.lean` | 2,754 | `99197a1c133c055263d3a398cf7c88aaaf8446e069464b2ee0edebf43abc5a52` |
| `formal/SOURCE.tex` | 3,636 | `928040b17426d660527c51a5b6937da36f103911f55ee659576912ba20198e8b` |
| `formal/TARGET_LOCK.json` | 1,370 | `a91f04997fb4f5e82a34b45d71d4a27f3466856e5e089bf0cff4049bf6a25a69` |
| `formal/lakefile.toml` | 233 | `cd21e2691511af3ac2b6f03320c1ee667af3f7159780567345e566af1446512f` |
| `formal/lake-manifest.json` | 153 | `44a758660c29fa981464a564a476c08a709c90c64a80cb534d35502a550a2673` |
| `formal/lean-toolchain` | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
