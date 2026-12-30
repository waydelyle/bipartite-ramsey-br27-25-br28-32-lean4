module

public import BR28Exact
public import BR26Lower
public import BR27Lower
public import BR27UpperComb
public import Rect2421

@[expose] public section

-- Unified pure Lean 4.36.0 theorems for BR(2, 8) = 32, BR(2, 7) = 25, and BR(2, 6) >= 19.
-- Zero external libraries; verified solely in the Lean kernel with standard axioms.

theorem main_br_2_8_eq_32 : BipartiteRamseyEq 8 32 :=
  br_2_8_eq_32

theorem main_br_2_7_eq_25 : BipartiteRamseyEq 7 25 :=
  ⟨br_2_7_ge_25, br_2_7_le_25_of_rect rect_24_21_6_7_unsat⟩

theorem main_br_2_6_ge_19 : BipartiteRamseyGe 6 19 :=
  br_2_6_ge_19

#print axioms main_br_2_8_eq_32
#print axioms main_br_2_7_eq_25
#print axioms main_br_2_6_ge_19
