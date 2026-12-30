module

public import Biplane
public import Coverage
public import Normalize

@[expose] public section

-- Normalization bridge for the paired (16, 6, 2) biplane quotient.
def Normalizes : Prop :=
  ∀ N S R C, SignedDesign N S R C →
    ∃ xs flags, xs.Sublist Quot.candidates ∧ xs.length = 10 ∧ xs.Pairwise Quot.Compatible ∧
      Quot.FlagEquations (roots16 ++ xs) flags

theorem normalizes : Normalizes := Normalize.normalizes

theorem upper_if_normalized (bridge : Normalizes) : BipartiteRamseyLe 8 32 := by
  refine ⟨by decide,?_⟩
  intro M h
  obtain ⟨N,S,R,C,design⟩ := pairedQuotient h
  obtain ⟨xs,flags,sub,len,ok,sign⟩ := bridge N S R C design
  exact Quot.noNormalized sub len ok sign

theorem exact_if_normalized (bridge : Normalizes) : BipartiteRamseyEq 8 32 :=
  ⟨lower_bound,upper_if_normalized bridge⟩

-- UNCONDITIONAL main theorems: BR(2, 8) <= 32 and BR(2, 8) = 32!
theorem upper_bound : BipartiteRamseyLe 8 32 := upper_if_normalized normalizes

theorem br_2_8_eq_32 : BipartiteRamseyEq 8 32 := exact_if_normalized normalizes

#print axioms lower_bound
#print axioms upper_bound
#print axioms normalizes
#print axioms br_2_8_eq_32
