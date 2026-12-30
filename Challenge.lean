module

@[expose] public section

/-!
# Bipartite Ramsey Numbers BR(2, 6) >= 19, BR(2, 7) = 25, and BR(2, 8) = 32

For a positive integer `t`, the bipartite Ramsey number `BR(2, t)` is the least
positive integer `N` such that every red-blue edge coloring of the complete
bipartite graph `K_{N, N}` (modeled as a Boolean matrix `M : Nat -> Nat -> Bool`
with `true` = red and `false` = blue) contains either a monochromatic red
`K_{2, 2}` (a red 4-cycle) or a monochromatic blue `K_{t, t}`.

This Challenge states three pure Lean 4.36.0 theorems with zero external
imports:
- `main_br_2_6_ge_19`: `BR(2, 6) >= 19`
- `main_br_2_7_eq_25`: `BR(2, 7) = 25`
- `main_br_2_8_eq_32`: `BR(2, 8) = 32`
-/

abbrev Matrix := Nat → Nat → Bool

def Selection (n k : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ s.length = k ∧ s ⊆ List.range n

def Box (m n a b : Nat) (M : Matrix) (color : Bool) : Prop :=
  ∃ R C, Selection m a R ∧ Selection n b C ∧
    ∀ i ∈ R, ∀ j ∈ C, M i j = color

def IsValidMatrix (m n a b : Nat) (M : Matrix) : Prop :=
  ¬ Box m n 2 2 M true ∧ ¬ Box m n a b M false

def BipartiteRamseyGe (t N : Nat) : Prop :=
  ∀ n, 0 < n → n < N → ∃ M, IsValidMatrix n n t t M

def BipartiteRamseyLe (t N : Nat) : Prop :=
  0 < N ∧ ∀ M, ¬ IsValidMatrix N N t t M

def BipartiteRamseyEq (t N : Nat) : Prop :=
  BipartiteRamseyGe t N ∧ BipartiteRamseyLe t N

/-- Lower bound `BR(2, 6) >= 19`: for every `0 < n < 19`, there exists a
red-`K_{2, 2}`-free, blue-`K_{6, 6}`-free 2-coloring of `K_{n, n}`. -/
theorem main_br_2_6_ge_19 : BipartiteRamseyGe 6 19 := by
  sorry

/-- Exact bipartite Ramsey number `BR(2, 7) = 25`. -/
theorem main_br_2_7_eq_25 : BipartiteRamseyEq 7 25 := by
  sorry

/-- Exact bipartite Ramsey number `BR(2, 8) = 32`. -/
theorem main_br_2_8_eq_32 : BipartiteRamseyEq 8 32 := by
  sorry
