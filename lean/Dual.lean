module

public import Counting

@[expose] public section

set_option maxHeartbeats 1000000

def Table (m n a b : Nat) : L → Prop
  | [] => True
  | x::xs => Bound m n a b x ∧ Table m (n-1) a b xs
variable {m n a b w l t : Nat} {xs : L}

theorem Table.get (p : Table m n a b xs) (d : Nat) :
    Bound m (n-d) a b (xs[d]?.getD 0) := by
  induction xs generalizing d n with
  | nil => exact zeroBound
  | cons x xs ih =>
    rw [Table] at p
    cases d with
    | zero => exact p.1
    | succ d =>
      rw [show n-d.succ = n-1-d by omega]
      exact ih p.2 d

def MinCol (m n a b w t : Nat) :=
  ∀ (M : Matrix) (R C : L), R.length = m → C.length = n → Good M R C a b →
    E M R C < w → ∀ j ∈ C, 0 < deg (tr M) R j → t ≤ deg (tr M) R j

theorem minOne : MinCol m n a b w 1 := fun _ _ _ _ _ _ _ _ _ pos => pos

theorem minTwo {x : Nat} (hb : 0 < b) (bot : Bound (n-1) (m-1) (b-1) a x)
    (le : w ≤ x) : MinCol m n a b w 2 := by
  intro M R C u v h low j hj pos
  by_cases g : deg (tr M) R j = 1
  · have cnt := splitCols (tr M) R j
    have z := bot _ _ _ (by rw [List.length_erase_of_mem hj,v]) (by omega) (h.flip.drop hb hj)
    have r := residualSplit (M:=tr M) (C:=R) hj
    rw [Etr] at r
    omega
  · omega

def DualCheck (n w l t A P Q U V : Nat) (xs : L) :=
  (List.range (n+1)).all fun d =>
    let g := xs[d]?.getD 0
    decide (w ≤ l+d ∨ w ≤ g+t*d ∨ Q*d+V ≤ A*g+P*d+U)

def Budget (m n floor w A P Q U V q : Nat) :=
  (List.range (w-floor)).all fun i =>
    let e := floor+i
    decide (A*(m*e) + A*(n*(q*(q+1))) + P*e + m*U <
      A*((2*q+1)*e) + Q*e + m*V)

theorem weighted {A P Q U V q floor : Nat}
    (ha : 0 < a) (prev : Bound (m-1) n a b l)
    (lower : Bound m n a b floor)
    (opp : MinCol m n a b w t)
    (tab : Table (m-1) n (a-1) b xs)
    (chk : DualCheck n w l t A P Q U V xs = true)
    (bud : Budget m n floor w A P Q U V q = true) :
    Bound m n a b w := by
  intro M R C u v h
  by_cases low : E M R C < w
  · have pointwise : ∀ i ∈ R,
        A*lost M R C i + Q*deg M C i + V ≤ A*E M R C + P*deg M C i + U := by
      intro i hi
      have rest := prev M (R.erase i) C (by rw [List.length_erase_of_mem hi,u]) v
        (h.restrict List.erase_sublist (List.Sublist.refl _))
      have z := edgeSplit (M:=M) (C:=C) hi
      have cnt := splitCols M C i
      have g := tab.get (deg M C i) _ _ _ (by rw [List.length_erase_of_mem hi,u])
        (by omega) (h.drop ha hi)
      have cut := residualSplit (M:=M) (C:=C) hi
      have lb : t * deg M C i ≤ lost M R C i := by
        have each : ∀ j ∈ C.filter (M i), t ≤ deg (tr M) R j := by
          intro j hj
          obtain ⟨jc,ij⟩ := List.mem_filter.mp hj
          apply opp _ _ _ u v h low j jc
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,ij⟩ : i ∈ R.filter ((tr M) j))
        have le := tot_le (f:=fun _ => t) (g:=deg (tr M) R) each
        rw [tot_const,Nat.mul_comm] at le
        exact le
      have y := of_decide_eq_true (List.all_eq_true.mp chk (deg M C i) (List.mem_range.mpr (by omega)))
      rcases y with y|y|y
      · omega
      · omega
      · have k := Nat.mul_le_mul_left A g
        rw [cut,Nat.mul_add]
        omega
    have agg := tot_le (f:=fun i => A*lost M R C i + Q*deg M C i + V)
      (g:=fun i => A*E M R C + P*deg M C i + U) pointwise
    simp only [tot_add,tot_mul,tot_const,u] at agg
    have floorle := lower M R C u v h
    have budget := of_decide_eq_true (List.all_eq_true.mp bud (E M R C-floor)
      (List.mem_range.mpr (by omega)))
    rw [Nat.add_sub_of_le floorle] at budget
    have massle := Nat.mul_le_mul_left A (massLower M R C q)
    rw [Nat.mul_add,v] at massle
    change A*tot R (lost M R C) + Q*E M R C + m*V ≤ A*(m*E M R C) + P*E M R C + m*U at agg
    omega
  · omega

theorem firstCap : Bound 4 8 2 3 10000 := by
  intro M R C u v h
  have le : ∀ i ∈ R, 4 ≤ deg M C i := by
    intro i hi
    have hd := h.drop (by decide) hi
    have cnt := splitCols M C i
    have lower := baseBound (m:=3) (n:=(blueCols M C i).length) _ _ _
      (by rw [List.length_erase_of_mem hi,u]) rfl hd
    have upper' := hd.flip.pairCap 1
    rw [Etr,List.length_erase_of_mem hi,u] at upper'
    omega
  have total := tot_le (f:=fun _ => 4) (g:=deg M C) le
  rw [tot_const,u] at total
  change 4*4 ≤ E M R C at total
  have cap := h.flip.pairCap 1
  rw [Etr,u,v] at cap
  omega
