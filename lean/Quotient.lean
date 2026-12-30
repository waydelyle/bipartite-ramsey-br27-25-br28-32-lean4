module

public import QuotData

@[expose] public section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
namespace Quot
def clear (x : Nat) := x &&& (x-1)
def two (x : Nat) : Bool := clear x != 0 && clear (clear x) == 0

def subsets : Nat → Nat → List Nat
  | 0, 0 => [0]
  | 0, _+1 => []
  | _+1, 0 => [0]
  | n+1, k+1 => subsets n (k+1) ++ (subsets n k).map (fun x => x + 2^n)

def candidates := (subsets 15 6).filter fun x => roots16.all fun r => two (r &&& x)
theorem checkPool : candidates = pool70 := by decide +kernel

def tailsOf (k : Nat) : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => if xs.length < k then [] else (x,xs)::tailsOf k xs

def complete : Nat → List Nat → List Nat → List (List Nat)
  | 0, rows, _ => [rows]
  | k+1, rows, pool =>
    (tailsOf k pool).flatMap fun z =>
      complete k (rows ++ [z.1]) (z.2.filter fun y => two (z.1 &&& y))

theorem checkCompletions : complete 10 roots16 pool70 = cert46.map Prod.fst := by decide +kernel
theorem count : cert46.length = 46 ∧ pool70.length = 70 := by decide +kernel

abbrev Pair := Nat × Nat
def eqMask (r : List Nat) (p : Pair) :=
  let c := (r[p.1]?.getD 0) &&& (r[p.2]?.getD 0)
  (c <<< (16*p.1)) ^^^ (c <<< (16*p.2))
def aggregate (r : List Nat) : List Pair → Nat
  | [] => 0
  | p::ps => eqMask r p ^^^ aggregate r ps
def checkDual (r : List Nat) (s : List Pair) :=
  s.all (fun p => decide (p.1 < p.2 ∧ p.2 < 16) &&
    two ((r[p.1]?.getD 0) &&& (r[p.2]?.getD 0))) &&
    s.length % 2 == 1 && aggregate r s == 0

theorem checkDuals : cert46.all (fun z => checkDual z.1 z.2) = true := by decide +kernel

-- An assignment to flags defines a linear functional on equation masks.
def Signing (r : List Nat) : Prop :=
  ∃ f : Nat → Bool, f 0 = false ∧ (∀ x y, f (x ^^^ y) = (f x ^^ f y)) ∧
    ∀ i j, i < j → j < 16 → f (eqMask r (i,j)) = true

theorem obstruction {r s} (h : checkDual r s = true) : ¬ Signing r := by
  rintro ⟨f,hz,lin,sol⟩
  simp only [checkDual,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have eval : ∀ l : List Pair, (∀ p ∈ l, p.1 < p.2 ∧ p.2 < 16) →
      f (aggregate r l) = (l.length % 2 == 1) := by
    intro l
    induction l with
    | nil => simp [aggregate,hz]
    | cons p ps ih =>
      intro ok
      have hp := ok p (by simp)
      rw [aggregate,lin,sol _ _ hp.1 hp.2,ih (fun i hi => ok i (by simp [hi]))]
      by_cases odd : ps.length % 2 = 1
      · have even : (ps.length+1)%2 = 0 := by omega
        simp [odd,even]
      · have ne : (ps.length+1)%2 = 1 := by omega
        simp [odd,ne]
  have bad := eval s (fun p hp => (h.1.1 p hp).1)
  simp [h.2,h.1.2,hz] at bad

theorem noSigning : ∀ r ∈ complete 10 roots16 candidates, ¬ Signing r := by
  rw [checkPool,checkCompletions]
  intro r hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  exact obstruction (List.all_eq_true.mp checkDuals z hz)
#print axioms noSigning
end Quot
