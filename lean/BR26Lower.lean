module

public import Ramsey

@[expose] public section

set_option maxHeartbeats 50000000
set_option maxRecDepth 4096

namespace MaskSearch

-- Removing the least set bit preserves every bit above a set bit.
def clearBit (x : Nat) := x &&& (x-1)

theorem stays {x i j : Nat} (hi : x.testBit i) (hj : x.testBit j) (lt : i < j) :
    (clearBit x).testBit j := by
  have pos : x % 2^j ≠ 0 := by
    have t := Nat.testBit_mod_two_pow x j i
    intro z
    simp [z,lt,hi] at t
  have e := Nat.div_add_mod x (2^j)
  have t := Nat.mod_lt x (show 0 < 2^j from Nat.two_pow_pos _)
  have d : (x-1) / 2^j = x / 2^j := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm]; omega
  rw [clearBit, Nat.testBit_and,hj,Bool.true_and,Nat.testBit_eq_decide_div_mod_eq,d,
    ← Nat.testBit_eq_decide_div_mod_eq]
  exact hj

def drain : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => drain k (clearBit x)

theorem bound {k x : Nat} {C : List Nat} (z : drain k x = 0) (nd : C.Nodup)
    (bits : ∀ i ∈ C, x.testBit i) : C.length ≤ k := by
  induction k generalizing x C with
  | zero =>
    change x = 0 at z
    cases C with
    | nil => simp
    | cons i C => have := bits i (by simp); simp [z] at this
  | succ k ih =>
    by_cases h : ∀ i ∈ C, (clearBit x).testBit i
    · exact Nat.le_succ_of_le (ih z nd h)
    · obtain ⟨i,hi,ni⟩ := Classical.not_forall.mp h |>.imp fun _ => fun a => by
        simpa only [Classical.not_imp] using a
      have p : ∀ j ∈ C.erase i, (clearBit x).testBit j := by
        intro j hj
        have ne : j ≠ i := by intro e; subst j; exact nd.not_mem_erase hj
        have bj := bits j (List.erase_subset hj)
        rcases Nat.lt_or_gt_of_ne ne with lt|lt
        · exact False.elim (ni (stays bj (bits i hi) lt))
        · exact stays (bits i hi) bj lt
      have := ih z (nd.erase i) p
      rw [List.length_erase_of_mem hi] at this
      omega

-- Try including and omitting row n. The mask is the intersection of
-- the blue supports already selected. k is the remaining row quota.
def scan (row : Nat → Nat) (b : Nat) : Nat → Nat → Nat → Bool
  | 0, k, x => k != 0 || drain b x == 0
  | n+1, k, x =>
    decide (n+1 < k) || drain b x == 0 ||
    match k with
    | 0 => false
    | r+1 => scan row b n r (x &&& row n) && scan row b n (r+1) x

theorem sound {row : Nat → Nat} {b n k x : Nat} {R C : List Nat}
    (test : scan row b n k x) (hr : Selection n k R) (nd : C.Nodup)
    (bits : ∀ j ∈ C, x.testBit j) (blue : ∀ i ∈ R, ∀ j ∈ C, (row i).testBit j) :
    C.length ≤ b := by
  have le := hr.1.length_le_of_subset hr.2.2
  rw [hr.2.1,List.length_range] at le
  induction n generalizing R k x with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact bound (by simpa [scan] using test) nd bits
  | succ n ih =>
    rw [scan.eq_def] at test
    dsimp only at test
    rw [Bool.or_eq_true,Bool.or_eq_true] at test
    rcases test with (lt|z)|step
    · exact False.elim ((Nat.not_lt.mpr le) (of_decide_eq_true lt))
    · exact bound (beq_iff_eq.mp z) nd bits
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨yes,no⟩ := splitAnd step
      by_cases h : n ∈ R
      · apply ih yes ⟨hr.1.erase n,by rw [List.length_erase_of_mem h,hr.2.1]; rfl,?_⟩
          (fun j hj => by simp [Nat.testBit_and,bits j hj,blue n h j hj])
          (fun i hi => blue i (List.erase_subset hi)) (by omega)
        intro i hi
        have := List.mem_range.mp (hr.2.2 (List.erase_subset hi))
        have ne : i ≠ n := by intro e; subst i; exact hr.1.not_mem_erase hi
        exact List.mem_range.mpr (by omega)
      · have sub : R ⊆ List.range n := by
          intro i hi
          have := List.mem_range.mp (hr.2.2 hi)
          have ne : i ≠ n := by intro e; subst i; contradiction
          exact List.mem_range.mpr (by omega)
        have sz := hr.1.length_le_of_subset sub
        rw [hr.2.1,List.length_range] at sz
        exact ih no ⟨hr.1,hr.2.1,sub⟩ bits blue sz

def redCheck (n : Nat) (M : Matrix) := (List.range n).all fun i =>
  (List.range n).all fun j => i == j ||
    decide (((List.range n).filter fun c => M i c && M j c).length ≤ 1)

theorem red {n M} (ok : redCheck n M) : ¬ Box n n 2 2 M true := by
  rintro ⟨R,C,⟨nr,lr,sr⟩,⟨nc,lc,sc⟩,all⟩
  match R with
  | [i,j] =>
    have ne : i ≠ j := by simpa using nr
    have t := List.all_eq_true.mp (List.all_eq_true.mp ok i (sr (by simp))) j (sr (by simp))
    simp only [beq_eq_false_iff_ne.mpr ne,Bool.false_or,decide_eq_true_eq] at t
    have le := nc.length_le_of_subset (l₂ := (List.range n).filter fun c => M i c && M j c)
      (fun c hc => List.mem_filter.mpr ⟨sc hc,Bool.and_eq_true_iff.mpr
        ⟨all i (by simp) c hc,all j (by simp) c hc⟩⟩)
    omega
  | [] | [_] | _::_::_::_ => simp at lr

theorem lower {n k M} (r : ¬ Box n n 2 2 M true) (b : ¬ Box n n k k M false) :
    BipartiteRamseyGe k (n+1) := by
  intro m _ lt
  have le : m ≤ n := by omega
  exact ⟨M, fun h => r (h.grow le le), fun h => b (h.grow le le)⟩

end MaskSearch

namespace Witness18
open MaskSearch

-- Column zero is the least significant bit. A set bit means blue.
def row (i : Nat) : Nat :=
  [178157,81887,196594,130987,220142,129525,237495,128894,262044,
   253403,222655,228985,244990,195391,240635,257863,52991,258783][i]?.getD 0
def matrix : Matrix := fun i j => !(row i).testBit j

theorem redOK : redCheck 18 matrix := by decide +kernel
theorem blueOK : scan row 5 18 6 (2^18-1) := by decide +kernel

theorem noBlue : ¬ Box 18 18 6 6 matrix false := by
  rintro ⟨R,C,hr,hc,all⟩
  have le := sound blueOK hr hc.1
    (fun j hj => by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (List.mem_range.mp (hc.2.2 hj)))
    (fun i hi j hj => by simpa [matrix] using all i hi j hj)
  have := hc.2.1
  omega
end Witness18

theorem br_2_6_ge_19 : BipartiteRamseyGe 6 19 :=
  MaskSearch.lower (MaskSearch.red Witness18.redOK) Witness18.noBlue

#print axioms br_2_6_ge_19
