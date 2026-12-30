module

public import Quotient

@[expose] public section

namespace Quot
theorem findTail {x : Nat} {xs pool : List Nat} (sub : (x::xs).Sublist pool) :
    ∃ rest, (x,rest) ∈ tailsOf xs.length pool ∧ xs.Sublist rest := by
  induction pool with
  | nil => have := sub.length_le; simp at this
  | cons y ys ih =>
    have len : ¬ ys.length < xs.length := by
      have := sub.length_le
      simp at this
      omega
    rw [tailsOf,ite_eq_right len]
    rcases List.sublist_cons_iff.mp sub with h|⟨r,eq,hr⟩
    · obtain ⟨rest,hmem,hs⟩ := ih h
      exact ⟨rest,List.mem_cons_of_mem _ hmem,hs⟩
    · cases eq
      exact ⟨ys,by simp,hr⟩

def Compatible (x y : Nat) := two (x &&& y) = true

theorem covers {xs pool : List Nat} (rows : List Nat) (sub : xs.Sublist pool)
    (ok : xs.Pairwise Compatible) :
    rows ++ xs ∈ complete xs.length rows pool := by
  induction xs generalizing rows pool with
  | nil => simp [complete]
  | cons x xs ih =>
    obtain ⟨rest,hmem,hs⟩ := findTail sub
    obtain ⟨hx,tail⟩ := List.pairwise_cons.mp ok
    have next := hs.filter (fun y => two (x &&& y))
    rw [List.filter_eq_self.mpr hx] at next
    rw [List.length_cons,complete]
    apply List.mem_flatMap.mpr
    refine ⟨(x,rest),hmem,?_⟩
    simpa using ih (rows++[x]) next tail

-- The parity of any collection of individual flag bits is linear.
def parity : List Nat → Nat → Bool
  | [], _ => false
  | i::is, x => x.testBit i ^^ parity is x

theorem parityZero (s : List Nat) : parity s 0 = false := by
  induction s <;> simp [parity, *]

theorem linear (s : List Nat) (x y : Nat) :
    parity s (x ^^^ y) = (parity s x ^^ parity s y) := by
  induction s with
  | nil => rfl
  | cons i is ih =>
    rw [parity,Nat.testBit_xor,ih,parity,parity]
    simp only [Bool.xor_assoc]
    rw [Bool.xor_left_comm (y.testBit i)]

def FlagEquations (rows flags : List Nat) :=
  ∀ i j, i < j → j < 16 → parity flags (eqMask rows (i,j)) = true

theorem noNormalized {xs flags : List Nat} (sub : xs.Sublist candidates)
    (size : xs.length = 10) (ok : xs.Pairwise Compatible)
    (signs : FlagEquations (roots16 ++ xs) flags) : False := by
  have h := covers roots16 sub ok
  rw [size] at h
  exact noSigning _ h ⟨parity flags,parityZero flags,linear flags,signs⟩
end Quot
#print axioms Quot.noNormalized
