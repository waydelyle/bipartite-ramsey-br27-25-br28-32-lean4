# Kernel-Checked Lean 4.36.0 Proofs of BR(2, 7) = 25, BR(2, 8) = 32, and BR(2, 6) >= 19, with an Exact Integer Certificate for BR(2, 9) <= 37

Pure Lean 4.36.0 (zero Mathlib, zero `native_decide`, zero `sorry`) formal proofs establishing the exact bipartite Ramsey numbers

```text
BR(2, 7) = 25
BR(2, 8) = 32
BR(2, 6) >= 19
```

together with a standalone exact pure-integer coupled-flow Farkas certificate proving

```text
BR(2, 9) <= 37
```

outside Lean, plus verified explicit lower-bound witness matrices and independent verification scripts.

Here `BR(2, k)` denotes the least positive integer `N` such that every red-blue edge coloring of the complete bipartite graph `K_{N, N}` contains either a red `K_{2, 2}` (a red 4-cycle) or a blue `K_{k, k}`.

![Three-baseline bounds progression and BR(2, 9) <= 37 terminal exclusion](figures/br2k_bounds_landscape.png)

## Exact Scope of Formalization and Core Deliverables

This repository delivers the **first kernel-checked zero-`native_decide` Lean 4.36.0 proofs of `BR(2, 6) >= 19`, `BR(2, 7) = 25`, and `BR(2, 8) = 32`**, built over the Lean standard library alone (`18` modules, zero Mathlib dependency, axioms strictly `[propext, Classical.choice, Quot.sound]`), while **`BR(2, 9) <= 37` is verified via an exact pure-integer Python certificate outside Lean** (`14,038` distinct claims, `485` exact integer Farkas duals, `9,863` variable coefficients, `2,037` impossible rectangular instances, `0` floating-point values). This hybrid formal-plus-certificate verification pattern parallels recent formalization efforts such as DeepMind `formal-papers` and Davies (`hexagon:2612.04024v1`), with every arithmetic step checked either directly inside the Lean kernel or by exact arbitrary-precision integer replay.

1. **`BR(2, 7) = 25` (Exact Closure, Pure Lean 4.36.0)**:
   - Exported theorem: `main_br_2_7_eq_25 : BipartiteRamseyEq 7 25` in [`lean/Lab22Main.lean`](lean/Lab22Main.lean).
   - Combines a pure kernel-checked lower bound (`BR27Lower.lean`, matching the cyclic `24 x 24` 120-edge witness [`certificates/witnesses/w7_24.txt`](certificates/witnesses/w7_24.txt)), a reflected coupled-flow Farkas certificate proving `(24, 21, 6, 7)` UNSAT (`FlowDual.lean`, `Rect2421.lean`, `1,837` pruned claims), and a self-contained combinatorial quadrangle proof eliminating all rigid degree-`{5, 6}` configurations (`k = 0..5`) at `25 x 25` (`BR27UpperComb.lean`).
2. **`BR(2, 8) = 32` (Exact Formalization, Pure Lean 4.36.0)**:
   - Exported theorem: `main_br_2_8_eq_32 : BipartiteRamseyEq 8 32` in [`lean/Lab22Main.lean`](lean/Lab22Main.lean).
   - Formalizes both the `PG(2, 5)` lower bound (`Ramsey.lean`, matching the `31 x 31` 186-edge witness [`certificates/witnesses/w8_31.txt`](certificates/witnesses/w8_31.txt)) and the complete unconditional upper bound (`Core86.lean`, `Regular.lean`, `Pairing.lean`, `Biplane.lean`, `Normalize.lean`, `QuotData.lean`, `Quotient.lean`, `Coverage.lean`, `BR28Exact.lean`), including full normalization of any 6-regular `32 x 32` `C_4`-free bipartite graph onto the paired `(16, 6, 2)` biplane quotient and exact GF(2) flag-parity refutation.
3. **`BR(2, 6) >= 19` (New Lower Bound, Pure Lean 4.36.0)**:
   - Exported theorem: `main_br_2_6_ge_19 : BipartiteRamseyGe 6 19` in [`lean/Lab22Main.lean`](lean/Lab22Main.lean).
   - Tightens `BR(2, 6)` from `[18, 22]` to `[19, 22]`. Backed by two verified inclusion-maximal `18 x 18` witnesses: [`certificates/witnesses/best18_79.txt`](certificates/witnesses/best18_79.txt) (`79` red edges, bit-identical to Lean `Witness18.matrix`) and [`certificates/witnesses/w6_18.txt`](certificates/witnesses/w6_18.txt) (`78` red edges).
4. **`BR(2, 9) <= 37` (New Upper Bound, Exact Pure-Integer Python Certificate)**:
   - Tightens `BR(2, 9)` from `[34, 38]` to `[34, 37]`.
   - Certified by [`certificates/exact_flow_cert_br27_br29.json`](certificates/exact_flow_cert_br27_br29.json) and verified by [`certificates/verify_all.py`](certificates/verify_all.py) using pure Python integer arithmetic (no floats, no external solver trust).

## Three-Baseline Comparison Table

To maintain strict provenance separation, every bound is reported across three distinct baselines:

| `k` | (a) External Published Literature | (b) Own Prior Public Release (`zenodo.25770140`) | (c) This Work's New Delta | Verification Mode |
|---:|:---|:---|:---|:---|
| 5 | `17` exact (Collins et al. 2016) | `17` exact (control) | Unchanged (`17` exact) | External / prior control |
| 6 | `[18, 25]` (lower: Adsawatithisakul, Summart, Samana *CAST* 2017; upper: Goddard, Henning, Oellermann 2000) | `[18, 22]` (C++20 / integer recurrence) | **`[19, 22]`** (new lower bound `BR(2, 6) >= 19` + two maximal `18 x 18` witnesses) | Pure Lean 4.36.0 (`main_br_2_6_ge_19`) + Python exhaustive witness check |
| 7 | `[25, 35]` (lower: Samana & Intarapaiboon *IMECS* 2017; upper: Goddard, Henning, Oellermann 2000) | `[25, 26]` (1-value gap at `N = 25`) | **`25` exact** (closes `BR(2, 7) <= 25` and formalizes both sides) | Pure Lean 4.36.0 (`main_br_2_7_eq_25`) + Python exhaustive witness check |
| 8 | `[32, 44]` (lower: `PG(2, 5)`, Ure 1996; Elvey Price, Surani, Zhou *EJC* 2018; Heering et al. `arXiv:2605.12030`; upper: Goddard, Henning, Oellermann 2000) | `32` exact (unformalized C++20 / Python proof in `waydelyle/bipartite-ramsey-br28-exact-32`) | **First kernel-checked Lean 4.36.0 formalization of `BR(2, 8) = 32`** (zero `native_decide`, zero Mathlib) | Pure Lean 4.36.0 (`main_br_2_8_eq_32`) + Python exhaustive witness check |
| 9 | `[33, 54]` (lower: `PG(2, 5)` padding; upper: Goddard, Henning, Oellermann 2000) | `[34, 38]` (C++20 / integer recurrence) | **`[34, 37]`** (new upper bound `BR(2, 9) <= 37` via coupled-flow Farkas certificate) | Exact pure-integer Python certificate outside Lean (`verify_all.py`) |
| 10 | `[34, 65]` (lower: `PG(2, 5)` padding; upper: Goddard, Henning, Oellermann 2000) | `[37, 44]` (Sidon Cayley witness + integer recurrence) | Unchanged (`[37, 44]`) | Prior release (`zenodo.25770140`) |

Prior public release reference: `waydelyle/bipartite-ramsey-br28-exact-32`, Zenodo DOI `10.5281/zenodo.25770140`.

## Classical Attributions and Non-Novelty of Intermediate Zarankiewicz Bounds

- **Classical lower and upper bound attributions**:
  - `BR(2, 7) >= 25` is due to **Samana and Intarapaiboon (*IMECS* 2017)** via the cyclic `24 x 24` difference-set construction.
  - `BR(2, 8) >= 32` via the incidence-free number `alpha_5 = 7` of `PG(2, 5)` follows from **Ure (1996)** and **Elvey Price, Surani, and Zhou (*EJC* 2018)** alongside **Heering, Metsch, Taranchuk, and Weiner (`arXiv:2605.12030`)**.
  - Prior `BR(2, 6) >= 18` is due to **Adsawatithisakul, Summart, and Samana (*CAST* 2017)**.
  - Prior external upper bounds (`BR(2, 6) <= 25`, `BR(2, 7) <= 35`, `BR(2, 8) <= 44`, `BR(2, 9) <= 54`, `BR(2, 10) <= 65`) are due to **Goddard, Henning, and Oellermann (2000)**.
  - Exact `BR(2, 5) = 17` is due to **Collins, Riasanovsky, Wallace, and Radziszowski (2016)**.
- **Explicit non-novelty disclaimer on Zarankiewicz side bounds**:
  - **No novelty is claimed** for any intermediate Zarankiewicz numbers or upper bounds (`z(25; 2) = 130`, `z(32..35; 2)`, `z(36; 2) <= 224`, `z(37; 2) <= 233`), which are anticipated or superseded by Collins et al. (2016), Afzaly and McKay, and Jason Davies (`hexagon:2612.04024v1` and `order-six.tex`, which establishes `z(36; 2) <= 223`).
  - **None of the four core theorems rely on those external Zarankiewicz caps.** Every `C_4`-free edge ceiling used inside the Lean proofs (`FlowDual.lean`, `Core86.lean`, `Regular.lean`) and inside the `BR(2, 9) <= 37` integer Farkas replay (`verify_all.py`, e.g., `cap(37, 37) = 239`) is derived strictly from first principles via the elementary Reiman pair inequality and one-vertex deletion averaging.

![Lean-verified lower-bound adjacency matrices](figures/witness_matrices.png)

## Repository Layout

- [`paper/MANUSCRIPT.md`](paper/MANUSCRIPT.md): Full mathematical paper covering definitions, proof architectures for all four theorems, three-baseline comparisons, and complete attributions.
- [`SCOREBOARD.json`](SCOREBOARD.json): Machine-readable summary with strict three-column baseline separation and verification receipts.
- [`lean/`](lean/): All 18 pure Lean 4.36.0 modules (`Ramsey.lean` through `Lab22Main.lean`), `lakefile.toml`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `AuditAxioms.lean`, and `audit_axioms.sh`.
- [`certificates/`](certificates/):
  - `witnesses/w6_18.txt` (`18 x 18`, `78` red edges, maximal, `K_{2,2}`-free and blue-`K_{6,6}`-free)
  - `witnesses/best18_79.txt` (`18 x 18`, `79` red edges, maximal, matches Lean `Witness18.matrix`)
  - `witnesses/w7_24.txt` (`24 x 24`, `120` red edges, cyclic `{0, 1, 3, 11, 20}`, matches Lean `Witness24.matrix`)
  - `witnesses/w8_31.txt` (`31 x 31`, `186` red edges, `PG(2, 5)` `{0, 1, 3, 8, 12, 18}`, matches Lean `pg`)
  - `exact_flow_cert_br27_br29.json` (`14,038` canonical claims, `485` exact integer Farkas duals, `2,037` impossible states, proving `BR(2, 9) <= 37`)
  - `verify_all.py` (standalone stdlib-only Python verifier + 11 hostile negative controls)
- [`figures/`](figures/): Publication PNG figures (`br2k_bounds_landscape.png`, `witness_matrices.png`) and reproducible generator script [`figures/make_figures.py`](figures/make_figures.py).
- [`SHA256SUMS`](SHA256SUMS): SHA-256 cryptographic manifest for all tracked files.
- [`.zenodo.json`](.zenodo.json) and [`LICENSE`](LICENSE): Archival metadata and MIT license.

## Quick Verification

### 1. Lean 4.36.0 Build, Axiom Audit, and Standalone Kernel Replay

Requires `elan` with toolchain `leanprover/lean4:v4.36.0` (no Mathlib download needed):

```sh
cd lean
./audit_axioms.sh
```

This scans all 18 production Lean modules for forbidden tokens (`sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `axiom`, `extern`, `implemented_by`), runs `lake --wfail build`, checks that all four audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, and replays `Lab22Main` through `leanchecker --fresh` when available.

### 2. Witness Verification, Exact Integer Farkas Replay, and Negative Controls

Requires Python 3.10+ (standard library only):

```sh
python3 -B certificates/verify_all.py
```

### 3. Checksum Integrity

```sh
shasum -a 256 -c SHA256SUMS
```

## License

MIT License (see [`LICENSE`](LICENSE)).
