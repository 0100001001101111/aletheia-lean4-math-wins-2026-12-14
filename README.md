# Project Aletheia — Four Audited Lean 4.36.0 + `nanoda_bin 0.4.17` Mathematical Results (2026-12-14)

This repository packages four independently audited Lean `4.36.0` (zero-Mathlib, zero-external-package) formalizations produced by Project Aletheia and verified through three independent layers:

1. **Clean Lean `4.36.0` build + fresh kernel replay** (`LEAN_NUM_THREADS=1 lake build` and `lake env leanchecker --fresh <MODULE>` on every module).
2. **Independent non-Lean Rust type-checker replay** (`lean4export 3.1.0` piped to `nanoda_bin 0.4.17` with strict axiom allowlists and negative-control proof-corruption tests).
3. **Independent cross-AI hostile mathematical & prior-art audit (Codex, 2026-12-14)**, whose exact scope guardrails, errata, and boundary conditions are enforced verbatim throughout this repository.

Every Lean file (`*.lean`), `SOURCE.tex`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` in this repository is byte-identical to the audited sources. Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero Mathlib dependencies are used anywhere.

---

## Summary of the Four Audited Results

| Directory | Result | Hostile Audit Verdict | Exact Audited Scope & Key Boundary |
|---|---|---|---|
| [`pilot4_5d_6d_sphere_minima/`](pilot4_5d_6d_sphere_minima/) | **5D & 6D Linear Skew-Frame Sphere Minima** (`DIM-R3-MINIMA-9D`) | `4/4 CONFIRMED_EXACT_CLOSURE` (all `2D–6D` complete) | Exact minima: `(5,5)` = unique root of irreducible quartic `P_4` in `[1.469578, 1.469579]` (`≈ 1.4695786956902422...`), `(6,4) = 127/213`, `(6,5) = 20/21`, `(6,6) = 61/41`. Resolves `45/45` cells for `d=2..6, k=1..9` (`72/110` exact, `38` open). Lean/Nanoda certify the integer inequalities & constructive witness statements; real spectral reductions & exact 5D algebraic equality use additional math proved and symbolically verified in the hostile audit. `(7,4)` stays honestly open. |
| [`pilot1_rule57638241_hidden_bit/`](pilot1_rule57638241_hidden_bit/) | **Rule `57638241` Width-11 Hidden Conserved Bit** | `PARTIAL_SUBCASE_NOVEL` (bounded prior-art check) | Explicit 6-predicate `GF(2)` XOR bit gated by palindromic mask `10001` (explicitly **NOT** reversal-symmetric overall), moving left by 2 sites/tick forever on all infinite configurations at odd starts. Separates `00101010100` vs `00101010102`, while every moving detector on all `65` proper contiguous windows (with any label type & injective cyclic relabeling `pi`) must treat them identically. Matches published `8` then `17` extensive charge jump (`arXiv:2503.16593` / `SciPost Phys. 20, 145`; count & existence are `REDISCOVERY_NOT_NOVEL`). Lean proof uses `4` finite Boolean helper tables. |
| [`pilot3_i6_fixed_grid_tensor/`](pilot3_i6_fixed_grid_tensor/) | **`I_6` Sharp Fixed-Grid Rank-2 Optimality & Rigidity** (`L >= 15`) | `PARTIAL_SUBCASE_NOVEL` + **Codex Save #37 Fixed-Grid Boundary** | For ALL integers `L >= 15`, on the **strictly fixed `1/L^2` integer grid** (`L^2 A` integral, `rank_Q(A) <= 2`, `P in L Z^{6x6}`), `min ||N||_F^2 = 4/L^2 + 2/L^4` (with or without `|N_{ij}| <= 1/L`), and every minimizer satisfies `e = L^2 N = L Z - Z^2` (`||Z||_F^2 = 4`, `||Z^2||_F^2 = 2`). **Critical boundary (Save #37):** allowing arbitrary rational denominators drops the infimum to `0`! `I_7` exclusion (`L >= 11`) follows from prior work (`certxiv:2612.00081`); `L in {2, 4, 8}` remain unproved. |
| [`pilot5_born_crucible_lean/`](pilot5_born_crucible_lean/) | **Born Crucible: Canonical 4×4 Ternary Uniqueness & All-Depth Power-of-Two Invariant** | `CONFIRMED_WITH_SCOPE_CAVEATS` | Exhaustively classifies all `14` scaled-orthogonal 4×4 ternary (`{-1,0,+1}`) tables (`1` nonmixing `k=1`, `3` at `k=2`, `8` at `k=3`, `2` at `k=4`). Within the `81` prime-exponent laws `(e_2,e_3,e_5,e_7) in {1,2,3}^4`: depth `<= 3` primitive flags uniquely select Born `(2,2,2,2)` on all `8` `k=3` tables; all `5` `k=2,4` tables obey the all-depth power-of-two coordinate invariant; a 3-path mask fixes `e_3 = 2` on both `k=4` tables. Independent exact scan replay confirms `107` surviving mixing pairs (`13` Born + `94` Born-identical on tested programs). **Strictly within this toy model and stated instruments — does NOT derive a physical law of nature.** Bell tests and nonorthogonal rejections lie outside the Lean proofs. |

---

## Independent Replay Instructions (Lean `4.36.0` + `leanchecker` + `nanoda_bin 0.4.17`)

Each subdirectory has an isolated zero-dependency Lean `4.36.0` project under `formal/`.

### 1. Lean `4.36.0` Build & Fresh Kernel Verification

```bash
# Example: Pilot 4 (repeat inside any pilot's formal/ directory)
cd pilot4_5d_6d_sphere_minima/formal
LEAN_NUM_THREADS=1 lake build

# Fresh kernel replay on every module (unset LEAN_NUM_THREADS for clean checker behavior):
env -u LEAN_NUM_THREADS lake env leanchecker --fresh Spec
env -u LEAN_NUM_THREADS lake env leanchecker --fresh Warmup
env -u LEAN_NUM_THREADS lake env leanchecker --fresh Conjectures.Bridges
env -u LEAN_NUM_THREADS lake env leanchecker --fresh Conjectures.SixD
env -u LEAN_NUM_THREADS lake env leanchecker --fresh Conjectures.FiveFive
env -u LEAN_NUM_THREADS lake env leanchecker --fresh Conjectures
env -u LEAN_NUM_THREADS lake env leanchecker --fresh ProofAudit
```

Modules to check with `env -u LEAN_NUM_THREADS lake env leanchecker --fresh <MOD>` per pilot:
- **Pilot 4 (`pilot4_5d_6d_sphere_minima/formal`):** `Spec`, `Warmup`, `Conjectures.Bridges`, `Conjectures.SixD`, `Conjectures.FiveFive`, `Conjectures`, `ProofAudit`
- **Pilot 1 (`pilot1_rule57638241_hidden_bit/formal`):** `Spec`, `Warmup`, `Conjectures`, `ProofAudit`
- **Pilot 3 (`pilot3_i6_fixed_grid_tensor/formal`):** `Spec`, `Warmup`, `Conjectures.Det`, `Conjectures.Bounds`, `Conjectures.Rigidity`, `Conjectures`, `ProofAudit`
- **Pilot 5 (`pilot5_born_crucible_lean/formal`):** `Spec`, `Conjectures.Core`, `Warmup`, `Conjectures.Pow2Invariant`, `Conjectures.Classification`, `Conjectures.Locking`, `Conjectures`, `ProofAudit`

### 2. Independent Non-Lean Rust Type-Checker Replay (`lean4export 3.1.0` + `nanoda_bin 0.4.17`)

With `leanexport` (`3.1.0`) and `nanoda_bin` (`0.4.17`) installed on your `PATH` (or via `lake env`):

```bash
# Example: Pilot 5 combined export (all 8 locked roots)
cd pilot5_born_crucible_lean/formal
lake env leanexport Conjectures -- \
  unrestricted_born_uniqueness \
  born_flag_conservation_iff_orthogonal \
  nonmixing_k1_total_blindness \
  four_squares_mod8_pow2_invariant \
  finite_ternary_orthogonality_classification \
  k3_born_rule_uniqueness_all_8 \
  k2_and_k4_locking_and_masked_break \
  non_vacuity_and_impostor_controls > /tmp/pilot5_export.jsonl

cat <<'EOF' > /tmp/nanoda_cfg.json
{
  "export_file_path": "/tmp/pilot5_export.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unsafe_permit_all_axioms": false,
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true
}
EOF

nanoda_bin /tmp/nanoda_cfg.json
```

For zero-axiom roots (`five_five_sharper_witness_and_quartic` in Pilot 4; `unrestricted_born_uniqueness` in Pilot 5), set `"permitted_axioms": []` and export that root alone.

---

## Core SHA-256 Verification Anchors

Every staged `.lean`, `SOURCE.tex`, `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` file matches its audited SHA-256 digest byte-for-byte. Complete per-file SHA-256 tables are recorded in each subdirectory's `SUMMARY_RECEIPT.md`. Key root anchors:

| Pilot | `formal/Spec.lean` SHA-256 | `formal/ProofAudit.lean` SHA-256 | `formal/lean-toolchain` SHA-256 | Nanoda Combined Declarations |
|---|---|---|---|---:|
| Pilot 4 (`pilot4_5d_6d_sphere_minima`) | `1eea628ddf3d53f3e2ab5deff260b83a8de000e4181382ba0d73dc53d1934fb3` | `6a6cbba2a2eb75423cbde3eb87c3c7c6b68b3b4728261ee4d4575c418adcef90` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | 3,651 (9 roots) + 2,687 (warmup) |
| Pilot 1 (`pilot1_rule57638241_hidden_bit`) | `0141348aae52c7b67b8b7e1be1066323af8676118351df3f7f00fb502126bea5` | `1a13752c12909de5a202994c28b93d6e2277bea276e11f0b06baa2ffe69a526c` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | 3,335 (5 roots + warmup) |
| Pilot 3 (`pilot3_i6_fixed_grid_tensor`) | `56720211cca091252ddd8af909dd490164192749a76ff338a3b5a2bb9d70ad75` | `99197a1c133c055263d3a398cf7c88aaaf8446e069464b2ee0edebf43abc5a52` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | 3,609 (6 roots) + 2,687 (warmup) |
| Pilot 5 (`pilot5_born_crucible_lean`) | `1b6833155861e9d8b2b4b35294671f0cc43c84e94e462d98b269ecf8e9e918c5` | `c34ab19e8481a795289e14af5ba95cac987939ae3619348af236903cdcc96644` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | 2,940 (8 roots) |

Audited verifier binaries:
- `leanexport` (`3.1.0`): `f636fac376b5e32381aa32aa90e4a51e4092176b2a9ad28bc7d7c74d61237897`
- `nanoda_bin` (`0.4.17`): `85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c`

---

## License

MIT License — see [`LICENSE`](LICENSE).
