# Kernel-Checked Proofs of BR(2, 7) = 25, BR(2, 8) = 32, and BR(2, 6) >= 19 in Lean 4, and an Exact Coupled-Flow Certificate for BR(2, 9) <= 37

**Author:** Wayde Lyle (Independent, Isle of Man)

## Abstract

The bipartite Ramsey number `BR(2, k)` is the least positive integer `N` such that every two-coloring (red and blue) of the edges of the complete bipartite graph `K_{N, N}` contains either a red `K_{2, 2}` or a blue `K_{k, k}`. We establish four main results with explicit, independently auditable verification boundaries:

1. **Exact closure `BR(2, 7) = 25`**, closing the remaining unit gap `[25, 26]` by combining a reflected coupled bipartite degree-class flow Farkas certificate for the rectangular obstruction `(24, 21, 6, 7)` with a self-contained combinatorial quadrangle argument eliminating all degree-`{5, 6}` configurations at `25 x 25`. Both the lower bound (due to D. Samana and P. Intarapaiboon, *IMECS* 2017, Theorem II.1, formalized here via a verified cyclic `24 x 24` realization) and the new upper bound are formalized end to end in pure Lean 4.36.0 (`main_br_2_7_eq_25`).
2. **First kernel-checked formal proof of `BR(2, 8) = 32` (to our knowledge)**, upgrading our prior unformalized C++20/Python determination (`waydelyle/bipartite-ramsey-br28-exact-32`, Zenodo DOI `10.5281/zenodo.25770140`) to a complete zero-`native_decide`, zero-Mathlib Lean 4.36.0 proof (`main_br_2_8_eq_32`), including formal normalization onto the paired `(16, 6, 2)` biplane quotient and exact GF(2) flag-parity refutation (with the order-5 signed-biplane exclusion due to Schellenberg 1975 and the signed-biplane GF(2) formulation and range summary in Adriaensen, Bamberg, and Williford, `arXiv:2611.17855`).
3. **Improved lower bound `BR(2, 6) >= 19`**, tightening `BR(2, 6)` from `[18, 22]` to `[19, 22]` via two distinct inclusion-maximal `18 x 18` colorings (`78` and `79` red edges), with the 79-edge witness formalized in pure Lean 4.36.0 (`main_br_2_6_ge_19`).
4. **Improved upper bound `BR(2, 9) <= 37`**, tightening `BR(2, 9)` from `[34, 38]` to `[34, 37]` via an exact pure-integer coupled-flow Farkas certificate (`14,038` distinct claims, `485` exact integer Farkas duals, `9,863` variable coefficients, `2,037` impossible rectangular states, zero floating-point operations) verified outside Lean by a standalone Python checker.

All three Lean theorems compile under Lean 4.36.0 (`Init`/`Std` only, zero Mathlib, zero `sorry`, zero `native_decide`) using strictly the standard axioms `[propext, Classical.choice, Quot.sound]`, and pass full kernel replay via `leanchecker`. No novelty is claimed for any intermediate Zarankiewicz bounds, and none of the four core theorems rely on external Zarankiewicz cap tables.

---

## 1. Definitions and Disambiguation

Let `M : N x N -> {0, 1}` be a binary matrix representing a red-blue coloring of `K_{N, N}`, where `1` denotes red and `0` denotes blue. More generally, for positive integers `m, n, a, b`, we say that an `m x n` binary matrix `M` is **(2, 2; a, b)-valid** (written `IsValidMatrix m n a b M` in `lean/Ramsey.lean`) if:

- `M` contains no all-`1` submatrix of size `2 x 2` (equivalently, the red subgraph is `C_4`-free), and
- `M` contains no all-`0` submatrix of size `a x b` (no blue `K_{a, b}` with `a` rows and `b` columns).

The symmetric bipartite Ramsey number is defined by:

- `BipartiteRamseyGe k N`: for every `n` with `0 < n < N`, there exists a `(2, 2; k, k)`-valid `n x n` matrix.
- `BipartiteRamseyLe k N`: `N > 0` and no `(2, 2; k, k)`-valid `N x N` matrix exists.
- `BipartiteRamseyEq k N`: both `BipartiteRamseyGe k N` and `BipartiteRamseyLe k N` hold.

This convention matches Goddard, Henning, and Oellermann (2000), Collins, Riasanovsky, Wallace, and Radziszowski (2016), and Samana and Intarapaiboon (2017). It is distinct from classical Ramsey numbers `R(s, t)` on `K_N`, from monochromatic `K_{2, k}` bipartite Ramsey numbers, and from fixed-side `m`-bipartite Ramsey numbers `BR_m(H_1, H_2)`.

In `lean/Ramsey.lean`, matrices are modeled as total functions `Nat -> Nat -> Bool`, and selections are duplicate-free lists of length `k` inside `List.range n`. Because every finite binary matrix extends to a total function by arbitrary padding outside `n x n` and `Box m n a b M c` inspects only indices strictly below `m` and `n`, this representation is strictly equivalent to finite-domain `Fin m -> Fin n -> Bool` colorings.

---

## 2. Three-Baseline Provenance and Literature Attribution

We strictly separate three historical baselines: (a) external published literature, (b) our own prior public release (`waydelyle/bipartite-ramsey-br28-exact-32`, Zenodo DOI `10.5281/zenodo.25770140`), and (c) the new delta established in the present work.

| `k` | (a) External Published Literature | (b) Own Prior Public Release (`zenodo.25770140`) | (c) This Work's New Delta | Verification Boundary |
|---:|:---|:---|:---|:---|
| 5 | `17` exact (explicitly tabulated: Collins et al. 2016, Theorem 6) | `17` exact (control) | Unchanged (`17` exact) | Prior control |
| 6 | `[18, 25]` (lower: Adsawatithisakul, Summart, Samana *CAST* 2017, Theorem 2.1; upper: explicitly tabulated `25` in Goddard, Henning, Oellermann 2000, Table 2) | `[18, 22]` (C++20 / integer recurrence) | **`[19, 22]`** (new `BR(2, 6) >= 19` + two maximal `18 x 18` witnesses) | Pure Lean 4.36.0 (`main_br_2_6_ge_19`) |
| 7 | `[25, 35]` (lower: Samana & Intarapaiboon *IMECS* 2017, Theorem II.1; upper: `35` derived from `C(k+2, 2) - 1`, Hattingh & Henning 1998, cited in Goddard, Henning, Oellermann 2000) | `[25, 26]` (gap at `N = 25`) | **`25` exact** (new upper bound `BR(2, 7) <= 25` + full formalization) | Pure Lean 4.36.0 (`main_br_2_7_eq_25`) |
| 8 | `[32, 44]` (lower: `PG(2, 5)`, Ure 1996; Elvey Price, Surani, Zhou *EJC* 2018; Heering et al. `arXiv:2605.12030`; upper: `44` derived from `C(k+2, 2) - 1`, Hattingh & Henning 1998) | `32` exact (unformalized C++20 / Python proof) | **First kernel-checked Lean 4.36.0 proof of `BR(2, 8) = 32` (to our knowledge)** | Pure Lean 4.36.0 (`main_br_2_8_eq_32`) |
| 9 | `[33, 54]` (lower: `33` derived by simple 1-step `PG(2, 5)` padding; upper: `54` derived from `C(k+2, 2) - 1`, Hattingh & Henning 1998) | `[34, 38]` (C++20 / integer recurrence) | **`[34, 37]`** (new upper bound `BR(2, 9) <= 37`) | Exact pure-integer Python certificate outside Lean |
| 10 | `[34, 65]` (lower: `34` derived by simple 2-step `PG(2, 5)` padding; upper: `65` derived from `C(k+2, 2) - 1`, Hattingh & Henning 1998) | `[37, 44]` (Sidon Cayley witness + integer recurrence) | Unchanged (`[37, 44]`) | Prior release |

In column (a), we explicitly distinguish tabulated literature values from derived bounds: Goddard, Henning, and Oellermann (*Discrete Mathematics* 219, 2000, Table 2) explicitly tabulate `BR(2, 6) <= 25`, while page 86 (reference 9) credits Hattingh and Henning (*Utilitas Math.* 53, 1998, 217-230) for the general binomial upper bound `BR(2, k) <= C(k+2, 2) - 1`, which yields the derived upper bounds `35, 44, 54, 65` upon substituting `k = 7, 8, 9, 10`. Similarly, `BR(2, 9) >= 33` and `BR(2, 10) >= 34` are derived from `BR(2, 8) >= 32` by simple `PG(2, 5)` padding rather than explicitly tabulated.

### Explicit Non-Novelty of Intermediate Zarankiewicz Bounds

During exploratory analysis, intermediate upper bounds on rectangular and square Zarankiewicz numbers `z(m, n; 2, 2)` naturally arise. **No novelty is claimed for any of these Zarankiewicz side bounds.** Traced prior benchmarks include `z(25; 2) = 130` in Collins, Riasanovsky, Wallace, and Radziszowski (2016, Table 3), the ANU extremal girth-6 bipartite graph table of Afzaly and McKay reaching 64 total vertices with 189 edges (supporting the cap at side 32), and Jason Davies (`hexagon:2612.04024v1`, and separately *A local obstruction at order six*, `order-six.tex`, which establishes `z(36; 2) <= 223`, superseding `z(36; 2) <= 224`).

Crucially, **none of our four core theorems depend on any external Zarankiewicz cap table**. Every upper bound `cap(m, n)` used in the Lean kernel (`FlowDual.lean`, `Core86.lean`, `Regular.lean`) and in the exact-integer replay (`certificates/verify_all.py`, including `cap(37, 37) = 239`) is derived purely internally from the elementary Reiman pair inequality and one-vertex deletion averaging.

---

## 3. Coupled Bipartite Degree-Class Flow Farkas Certificates

The key methodological advance behind both the rectangular obstruction `(24, 21, 6, 7)` (formalized in Lean) and the new upper bound `BR(2, 9) <= 37` (verified in exact Python integer arithmetic) is a coupled linear relaxation over bipartite degree classes with exact integer Farkas dual witnesses.

### 3.1 Elementary Internal Caps and Degree-Class Intervals

For a `(2, 2; a, b)`-valid `m x n` matrix with `e` red edges, let `Q(k, e) = k q^2 + r (2q + 1)` where `e = k q + r` and `0 <= r < k`. Because moving one unit from a larger degree to a smaller degree separated by at least two strictly decreases the sum of squares, `Q(k, e)` is the exact minimum of `sum_{i=1}^k d_i^2` over nonnegative integers summing to `e`. Red `K_{2, 2}`-freeness forbids any column pair from repeating across rows, yielding `Q(m, e) - e <= n(n - 1)` and symmetrically `Q(n, e) - e <= m(m - 1)`. Together with one-row and one-column deletion averaging `(m - 1) e <= m cap(m - 1, n)` and `(n - 1) e <= n cap(m, n - 1)`, this inductively generates an unconditional internal upper-bound table `cap(m, n)` (e.g., `cap(37, 37) = 239`).

Let `L(m, n, a, b)` denote a previously certified lower bound on red edges in any `(2, 2; a, b)`-valid `m x n` matrix (with transpose symmetry `L(m, n, a, b) = L(n, m, b, a)` and singleton base cases `L(m, n, 1, b) = m(n - b + 1)` for `n >= b`, and `L(m, n, a, 1) = n(m - a + 1)` for `m >= a`). Suppose a valid `m x n` matrix has `e` red edges and minimum column degree `c_min`. Deleting a focal row `r` of degree `d` leaves `e - d` red edges in an `(m - 1) x n` valid submatrix, so `L(m - 1, n, a, b) <= e - d <= cap(m - 1, n)`. Deleting `r` together with its `d` red neighbor columns removes exactly `x = sum_{j in N(r)} deg(j)` red edges and leaves a valid `(m - 1) x (n - d)` matrix avoiding blue `K_{a - 1, b}` (since `r` is all-blue on the remaining columns). Because no other row can meet two of those `d` columns, `x <= d + m - 1` (for `d >= 1`; `x = 0` for `d = 0`), while each incident column has degree at least `max(1, c_min)`. Hence every realizable row degree `d` must satisfy:

```text
max(d, d * c_min, e - cap(m - 1, n - d)) <= x <= min(d + m - 1, e - L(m - 1, n - d, a - 1, b)).
```

Iterating this domain filter alternately on rows and columns until fixed-point convergence yields feasible degree sets `D_R, D_C` and per-degree loss intervals `[lo_R(d), hi_R(d)]` and `[lo_C(c), hi_C(c)]`.

### 3.2 Coupled Flow Linear System and Integer Farkas Refutation

For states `(m, n, a, b, e)` that survive single-sided degree-sum checks (either dynamic programming or 3-integer affine hull duals), let `A_d >= 0` count rows of degree `d in D_R`, let `B_c >= 0` count columns of degree `c in D_C`, and let `F_{d, c} >= 0` count red edges joining a degree-`d` row to a degree-`c` column. Any valid realization must satisfy:

1. **Global counts (4 equalities):** `sum_d A_d = m`, `sum_d d A_d = e`, `sum_c B_c = n`, `sum_c c B_c = e`.
2. **Degree-class flow conservation (`|D_R| + |D_C|` equalities):** `sum_c F_{d, c} - d A_d = 0` for all `d in D_R`, and `sum_d F_{d, c} - c B_c = 0` for all `c in D_C`.
3. **Global pair budgets (2 inequalities):** `sum_d binom(d, 2) A_d <= binom(n, 2)` and `sum_c binom(c, 2) B_c <= binom(m, 2)`.
4. **Coupled loss bounds (`2(|D_R| + |D_C|)` inequalities):**
   - `sum_c c F_{d, c} - hi_R(d) A_d <= 0` and `-sum_c c F_{d, c} + lo_R(d) A_d <= 0` for each `d in D_R`;
   - `sum_d d F_{d, c} - hi_C(c) B_c <= 0` and `-sum_d d F_{d, c} + lo_C(c) B_c <= 0` for each `c in D_C`.

An **exact integer Farkas certificate** consists of integer equality weights `y_eq` (arbitrary sign) and nonnegative integer inequality weights `y_ub >= 0` whose weighted combination assigns a **nonnegative integer coefficient** to every variable `A_d, B_c, F_{d, c}` and a **strictly negative integer right-hand side** (`RHS <= -1`). Because all primal counts are nonnegative, this proves unconditional infeasibility over the reals and therefore over binary matrices.

In `lean/FlowDual.lean`, the theorem `FlowDual.farkas_core` proves the soundness of this exact integer dual directly over arbitrary finite lists `R, C : List Nat` satisfying `Good M R C a b`, with a radix-4 kernel trie (`QTree`) for fast reflected table lookups via `decide +kernel`.

---

## 4. Exact Closure of BR(2, 7) = 25 (Pure Lean 4.36.0)

### 4.1 Lower Bound `BR(2, 7) >= 25`

The lower bound `BR(2, 7) >= 25` was established by D. Samana and P. Intarapaiboon (*IMECS* 2017, Vol. II, 976-978, Theorem II.1). Here we formalize a verified `24 x 24` cyclic realization with difference set `{0, 1, 3, 11, 20} (mod 24)` (`120` red edges, 5-regular; file `certificates/witnesses/w7_24.txt`). In `lean/BR27Lower.lean`, `Witness24` formalizes this coloring directly: cyclic symmetry shifts any hypothetical blue `7 x 7` row selection to contain row `23`, and a sound bitmask branch-and-bound checker (`MaskSearch.scan`, proved sound in `BR26Lower.lean`) refutes all completions via kernel reduction (`decide +kernel`), yielding `br_2_7_ge_25 : BipartiteRamseyGe 7 25`.

### 4.2 Rectangular Obstruction `(24, 21, 6, 7)` UNSAT

Demand-driven pruning of the full coupled-flow certificate isolates a self-contained proof that no `(2, 2; 6, 7)`-valid `24 x 21` matrix exists:

- `1,837` canonical rectangular claims,
- `24` domain-emptiness exclusions, `386` 3-integer single-sided affine hull duals, and `75` exact integer coupled-flow Farkas duals,
- `0` uncertified dynamic-programming steps.

`lean/Rect2421.lean` embeds this pruned certificate and verifies it entirely inside the Lean 4.36.0 kernel (`decide +kernel`), exporting `rect_24_21_6_7_unsat : forall M, not (IsValidMatrix 24 21 6 7 M)`.

### 4.3 Combinatorial Quadrangle Proof of `BR(2, 7) <= 25`

Given `rect_24_21_6_7_unsat`, `lean/BR27UpperComb.lean` proves `br_2_7_le_25_of_rect : (forall M, not (IsValidMatrix 24 21 6 7 M)) -> BipartiteRamseyLe 7 25` without further search, so the applied term `br_2_7_le_25_of_rect rect_24_21_6_7_unsat : BipartiteRamseyLe 7 25` discharges the upper bound:

1. **Minimum degree `>= 5` and degree set `{5, 6}`.** Deleting a row of degree `d <= 4` and its `d` red columns leaves a valid `24 x (25 - d)` submatrix with `25 - d >= 21`, contradicting `(24, 21, 6, 7)` UNSAT. By transposition, every row and column has degree at least `5`. Red `C_4`-freeness forces a row of degree `d` to meet at least `4d` distinct other rows, so `4d <= 24` and `d in {5, 6}`.
2. **High-low bipartition and `k <= 5`.** A degree-`6` ("high") row must meet all `24` other rows and therefore can have only degree-`5` ("low") neighbor columns; symmetrically, no edge joins a high row to a high column. Edge counting gives equal counts `k` of high rows and high columns, and the all-blue `k x k` high-by-high block forces `k <= 6`. Counting high-column incidences `t_i` on the `25 - k` low rows gives `sum t_i = 6k` and `sum binom(t_i, 2) = binom(k, 2)`. Since `binom(t, 2) >= t - 1` with equality iff `t in {1, 2}`, we obtain `binom(k, 2) >= 7k - 25`, ruling out `k = 6` (`15 < 17`) and forcing `t_i in {1, 2}` for all `20` low rows when `k = 5`.
3. **Small-rectangle lower bound `L(21, 11, 3, 7) >= 56`.** First, `(20, 10, 2, 7)` is impossible: any row of degree `<= 1` forces the remaining `19` rows to have degree `>= 3` (pair cost `57 > 45`), while degree `>= 2` everywhere allows at most `5` disjoint degree-`2` rows (pair cost `50 > 45`). In any `(21, 11, 3, 7)`-valid matrix, every row thus has degree `>= 2`; bounding degree-`2` overlaps yields at least `56` red edges (`cost2111`).
4. **Forbidden 4-low-row quadrangle.** Suppose four low rows `a, b, c, d` meet pairwise in `6` distinct columns (a `Quad` with no triple incidence) and collectively cover every high column (`H`). Then their red supports cover `4 * 5 - 6 = 14` columns, leaving `11` untouched columns, all of which are low (degree `5`) and retain all `5` red edges on the remaining `21` rows, giving `55 < 56` red edges in a valid `(21, 11, 3, 7)` submatrix, contradiction (`forbidden`).
5. **Exhausting `k = 0..5`.** Any pair of low rows on a common column that already covers `H` has at least `12` common low neighbors outside their line, enough to complete a quadrangle (`pairCover`), disposing of `k = 0` and full-coverage configurations for `k = 1..4`. If one high column `v` remains uncovered, each endpoint misses exactly one row on `v` (`Frame.matching`), allowing completion on `v` (`almostCover`). At `k = 5`, fixing the unique intersection of two high columns leaves missed rows with total high incidence `3`, forcing two remaining high-column intersections to meet the fixed row and complete the quadrangle.

Combining `br_2_7_ge_25`, `br_2_7_le_25_of_rect`, and `rect_24_21_6_7_unsat` in `lean/Lab22Main.lean` produces the unconditional theorem `main_br_2_7_eq_25 : BipartiteRamseyEq 7 25`.

---

## 5. Kernel-Checked Formalization of BR(2, 8) = 32 (Pure Lean 4.36.0)

In our prior public release (`waydelyle/bipartite-ramsey-br28-exact-32`, Zenodo DOI `10.5281/zenodo.25770140`), `BR(2, 8) = 32` was proved using standalone C++20 and Python verifiers. Here we present, to our knowledge, the first complete kernel-checked Lean 4.36.0 formalization of both directions (`main_br_2_8_eq_32 : BipartiteRamseyEq 8 32`) with zero `native_decide` and zero external dependencies:

- **Lower bound (`lean/Ramsey.lean`):** Formalizes the `31 x 31` `PG(2, 5)` difference-set incidence matrix `{0, 1, 3, 8, 12, 18} (mod 31)` (`186` red edges; `certificates/witnesses/w8_31.txt`), matching the lower bound implicit in Ure (1996), Elvey Price, Surani, and Zhou (*EJC* 2018), and Heering et al. (`arXiv:2605.12030`). Four explicit collineation generators compress the `binom(31, 8) = 7,888,725` row subsets into a 7-layer orbit reduction tree checked purely by `decide +kernel`.
- **200-claim core and 6-regularity (`lean/Counting.lean`, `lean/Dual.lean`, `lean/Core86.lean`, `lean/Regular.lean`):** Proves `L(26, 15, 4, 8) >= 86` via exact integer certificates, derives `(27, 15, 4, 8)` and `(28, 15, 4, 8)` UNSAT by averaging against the pair cap, and executes a three-step degree descent forcing every row and column of a hypothetical valid `32 x 32` matrix to have degree exactly `6` (`192` red edges).
- **Pairing and signed biplane quotient (`lean/Pairing.lean`, `lean/Biplane.lean`):** Proves that any 6-regular `32 x 32` `C_4`-free bipartite graph admits unique complementary non-meeting involutions `P, Q` with `PM = MQ`, inducing a 16-point, 16-block signed `(16, 6, 2)` biplane quotient `SignedDesign N S R C`.
- **Complete normalization bridge (`lean/Normalize.lean`, `lean/BR28Exact.lean`):** Proves `Normalize.normalizes`, mapping any `SignedDesign` onto a distinguished column and its `6` incident rows, indexing the remaining `15` columns bijectively by the `binom(6, 2) = 15` row pairs, extracting `10` pairwise compatible candidate row masks (`Quot.candidates`), and transporting the orthogonal sign conditions into linear GF(2) flag equations.
- **Exhaustive GF(2) parity refutation (`lean/QuotData.lean`, `lean/Quotient.lean`, `lean/Coverage.lean`):** Exhausts all compatible 10-row completions and proves via explicit GF(2) linear combinations of flag equations that zero completions are signable (`Quot.noNormalized`).

*Prior method credit for the order-5 signed-biplane obstruction:* The original exclusion of order 5 signed biplanes (balanced orthogonal matrices) is due to P. J. Schellenberg (*A computer construction for balanced orthogonal matrices*, *Congressus Numerantium* 14, 1975, 513-522). Adriaensen, Bamberg, and Williford (*On configurations that are nearly generalised polygons*, `arXiv:2611.17855`, Section 2, Lemma 2.7, and Corollary 2.9) connect regular antipodal planes (including 6-regular `32 x 32` `C_4`-free bipartite graphs at order 5) to signed biplanes via the GF(2) formulation (using binary linear equations to eliminate orders 8 and 10 in Theorem 2.8, citing Schellenberg 1975 for order 5, and assembling the nonexistence range for orders 4 through 14 in Corollary 2.9). Those works anticipate the signed-biplane obstruction subargument in `Pairing.lean` through `Coverage.lean`, whereas they do not supply the bipartite Ramsey degree-descent and 6-regularity deduction (`Counting.lean`, `Dual.lean`, `Core86.lean`, `Regular.lean`) or our complete kernel-checked Lean 4 proof of `BR(2, 8) = 32`.

---

## 6. New Lower Bound BR(2, 6) >= 19 (Pure Lean 4.36.0)

Prior external literature established `BR(2, 6) >= 18` (Adsawatithisakul, Summart, and Samana, *CAST* 2017, Theorem 2.1) and `BR(2, 6) <= 25` (explicitly tabulated in Goddard, Henning, and Oellermann 2000, Table 2), while our prior release (`zenodo.25770140`) lowered the upper bound to `22`. Here we improve the lower bound to `BR(2, 6) >= 19`, narrowing the open interval to `[19, 22]`.

We ship two distinct verified inclusion-maximal `18 x 18` witnesses (every `18 x 18` witness checks `153` row pairs and `binom(18, 6) = 18,564` 6-row subsets):

- `certificates/witnesses/best18_79.txt`: `79` red edges, max red pair overlap `1`, max common blue columns across all 6-row subsets `5`. This matrix is embedded bit-for-bit as `Witness18.matrix` in `lean/BR26Lower.lean` and kernel-checked via `MaskSearch.scan` (`decide +kernel`) to prove `main_br_2_6_ge_19 : BipartiteRamseyGe 6 19`.
- `certificates/witnesses/w6_18.txt`: `78` red edges, max red pair overlap `1`, max common blue columns `5` (non-isomorphic to `best18_79.txt` by edge count), independently verified by `certificates/verify_all.py`.

---

## 7. New Upper Bound BR(2, 9) <= 37 (Exact Pure-Integer Certificate)

Prior external literature gave the derived binomial upper bound `BR(2, 9) <= C(11, 2) - 1 = 54` from Hattingh and Henning (*Utilitas Math.* 53, 1998, 217-230, cited as reference 9 in Goddard, Henning, and Oellermann 2000), and our prior release (`zenodo.25770140`) tightened this to `BR(2, 9) <= 38` (with lower bound `BR(2, 9) >= 34`). Applying the coupled bipartite degree-class flow Farkas framework up to dimension `37` yields `BR(2, 9) <= 37`, narrowing `BR(2, 9)` to `[34, 37]`.

The standalone certificate `certificates/exact_flow_cert_br27_br29.json` is verified outside Lean by `certificates/verify_all.py` using strictly exact Python integer arithmetic (rejecting floats, NaN/Inf, and duplicate JSON keys):

- **Total distinct canonical claims:** `14,038` (including `2,037` impossible rectangular states, among them `(24, 21, 6, 7)` and the root `(37, 37, 9, 9)`).
- **Exact integer Farkas duals consumed:** `485` (every dual used once, `9,863` variable coefficients verified nonnegative, all combined right-hand sides strictly negative with largest RHS `-1`).
- **Root exclusion at `37 x 37`:** The certified dependency `L(36, 37, 9, 9) >= 227` excludes all `e <= 233` by one-row deletion averaging (`ceil(37 * 227 / 36) = 234`), while the internal Reiman/averaging cap gives `cap(37, 37) = 239`. For `e = 234..238`, both sides restrict to degrees `{6, 7}` and the exact maximum aggregate row loss falls strictly below the minimum column square sum `Q(37, e)`:

| Red edges `e` | Max aggregate row loss | Min column square sum `Q(37, e)` | Deficit |
|---:|---:|---:|---:|
| 234 | 1416 | 1488 | -72 |
| 235 | 1447 | 1501 | -54 |
| 236 | 1476 | 1514 | -38 |
| 237 | 1503 | 1527 | -24 |
| 238 | 1528 | 1540 | -12 |
| 239 | Only degree 6 survives (`37 * 6 = 222 < 239`) | 1553 | infeasible |

Thus every edge count `0 <= e <= 1369` is unconditionally excluded, establishing `BR(2, 9) <= 37`.

*Note on formalization scope:* Formalizing the `BR(2, 9) <= 37` certificate inside Lean 4 via `FlowDual.lean` is conceptually straightforward (it uses the identical `farkas_core` soundness theorem), as is formalizing an alternative two-premise terminal reduction using `(36, 32, 8, 9)` UNSAT and `L(36, 31, 8, 9) >= 198`. In the present release, `BR(2, 9) <= 37` is intentionally kept as an exact pure-integer Python certificate outside Lean so that the 18-module Lean build remains fast and compact.

---

## 8. Independent Verification and Hostile Controls

Both verification pipelines are self-contained: the public Lean audit script (`lean/audit_axioms.sh`) verifies forbidden-token absence, zero-warning build, exported theorem types, axioms, and standalone kernel replay, while the standalone Python verifier (`certificates/verify_all.py`) performs exhaustive witness and maximality checks, Lean matrix cross-checks, exact integer Farkas replay, and all `11` automated hostile mutation tests:

1. **Lean 4.36.0 kernel verification (`lean/audit_axioms.sh`):**
   - Static scan across all `18` production modules confirms `0` occurrences of `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `axiom`, `extern`, or `implemented_by`.
   - `lake --wfail build` builds all `18` modules with zero warnings and zero external packages.
   - `AuditAxioms.lean` checks the exported theorem types and confirms that `main_br_2_8_eq_32`, `main_br_2_7_eq_25`, `main_br_2_6_ge_19`, and `rect_24_21_6_7_unsat` depend strictly on `[propext, Classical.choice, Quot.sound]`.
   - `lake env leanchecker --fresh Lab22Main` replays the full environment from scratch with exit code `0`.
2. **Standalone Python certificate and witness verifier (`certificates/verify_all.py`):**
   - Exhaustively verifies all four clean witness files (`w6_18.txt`, `best18_79.txt`, `w7_24.txt`, `w8_31.txt`) for red `K_{2,2}`-freeness, blue `K_{t,t}`-freeness, and explicit inclusion-maximality (`0` addable red edges), confirms bit-for-bit equality between `best18_79.txt`, `w7_24.txt`, `w8_31.txt` and their Lean counterparts `Witness18.matrix`, `Witness24.matrix`, and `pg`, and fails closed if any required Lean comparison file is missing.
   - Replays all `14,038` claims and `485` Farkas duals in exact integer arithmetic.
   - Executes `11` hostile mutation tests in Python (planted red `K_{2,2}`, planted blue `K_{6,6}`, malformed matrix width, JSON float literal, duplicate JSON key, flipped Farkas equality weight, negative Farkas inequality weight, boolean in dual vector, deleted dual, inflated first claim, missing target) and verifies `11/11` rejections.

---

## References

1. S. Adriaensen, J. Bamberg, and J. Williford, *On configurations that are nearly generalised polygons*, `arXiv:2611.17855` (2026), Section 2 and Corollary 2.9.
2. N. Adsawatithisakul, W. Summart, and D. Samana, *Lower Bounds of Some Small Bipartite Ramsey Numbers br(K2,2, Kn,n)*, Current Applied Science and Technology 17(2) (2017), 154-161, Theorem 2.1.
3. N. Afzaly and B. D. McKay, *Extremal girth-6 bipartite graphs and Zarankiewicz tables*, ANU combinatorial data archive (`https://users.cecs.anu.edu.au/~bdm/data/extremal.html`).
4. A. Collins, A. Riasanovsky, J. Wallace, and S. Radziszowski, *Zarankiewicz Numbers and Bipartite Ramsey Numbers*, Journal of Algorithms and Computation 47 (2016), 63-78 (`arXiv:1604.01257`), Theorem 6 and Table 3.
5. J. Davies, *Zarankiewicz numbers near projective planes and bipartite Ramsey bounds for C4*, `hexagon:2612.04024v1` (`https://hexagonmath.org/2612.04024v1`), 2026.
6. J. Davies, *A local obstruction at order six*, `https://github.com/jasondavies/zarankiewicz-ramsey/blob/main/paper/order-six.tex`, 2026.
7. Google DeepMind, *formal-papers*, Lean 4 formalization archive for mathematical papers, `https://github.com/google-deepmind/formal-papers`.
8. A. Elvey Price, M. Surani, and S. Zhou, *The Isoperimetric Number of the Incidence Graph of PG(n,q)*, Electronic Journal of Combinatorics 25(3) (2018), P3.20 (`doi:10.37236/6980`).
9. W. Goddard, M. A. Henning, and O. R. Oellermann, *Bipartite Ramsey numbers and Zarankiewicz numbers*, Discrete Mathematics 219 (2000), 85-95, Table 2.
10. J. H. Hattingh and M. A. Henning, *Bipartite Ramsey theory*, Utilitas Mathematica 53 (1998), 217-230 (cited as reference 9 in Goddard, Henning, and Oellermann 2000).
11. P. Heering, K. Metsch, V. Taranchuk, and Z. Weiner, *A note on the chromatic number of Kneser graphs on chambers of projective planes and incidence-free sets*, `arXiv:2605.12030` (2026), Table 1 and Section 4.
12. W. Lyle, *Exact Determination of the Bipartite Ramsey Number BR(2, 8) = 32 and Unconditional Tighter Bounds on BR(2, 6) through BR(2, 10)*, GitHub repository `waydelyle/bipartite-ramsey-br28-exact-32`, Zenodo DOI `10.5281/zenodo.25770140`, 2026.
13. D. Samana and P. Intarapaiboon, *An Improved Lower Bound for Bipartite Ramsey Numbers br(2,7) and br(2,8)*, Proceedings of the International MultiConference of Engineers and Computer Scientists (IMECS 2017), Vol. II, 976-978, Theorem II.1.
14. P. J. Schellenberg, *A computer construction for balanced orthogonal matrices*, Congressus Numerantium 14 (1975), 513-522.
15. P. K. Ure, *A study of (0,n,n+1)-sets and other solutions of the isoperimetric problem in finite projective planes*, Ph.D. thesis, California Institute of Technology, 1996 (`doi:10.7907/jkr3-f689`).
