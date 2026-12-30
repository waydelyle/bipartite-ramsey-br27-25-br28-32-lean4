module

public import Lab22Main

@[expose] public section

-- Independent type and axiom audit for all exported Bipartite Ramsey theorems.

example : BipartiteRamseyEq 8 32 := main_br_2_8_eq_32
example : BipartiteRamseyEq 7 25 := main_br_2_7_eq_25
example : BipartiteRamseyGe 6 19 := main_br_2_6_ge_19
example : ∀ M, ¬ IsValidMatrix 24 21 6 7 M := rect_24_21_6_7_unsat

#print axioms main_br_2_8_eq_32
#print axioms main_br_2_7_eq_25
#print axioms main_br_2_6_ge_19
#print axioms rect_24_21_6_7_unsat
