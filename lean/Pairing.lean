module

public import Regular

@[expose] public section

set_option maxHeartbeats 1000000
def dot (M : Matrix) (i k : Nat) := deg M (I32.filter (M i)) k
variable {M : Matrix} {i k j p : Nat}

theorem dotSym (M i k) : dot M i k = dot M k i := by
  simp [dot,deg,List.filter_filter,Bool.and_comm]
theorem Regular.selfDot (h : Regular M) (hi : i ∈ I32) : dot M i i = 6 := by
  simpa [dot,deg,List.filter_filter] using h.row i hi

theorem Regular.capDot (h : Regular M) (hi : i ∈ I32) (hk : k ∈ I32) (ne : i ≠ k) :
    dot M i k ≤ 1 := by
  let s := (I32.filter (M i)).filter (M k)
  have nd : s.Nodup := h.good.cols.sublist (List.filter_sublist.trans List.filter_sublist)
  have one : ∀ j ∈ s, ∀ l ∈ s, j = l := by
    intro j hj l hl
    obtain ⟨j',x⟩ := List.mem_filter.mp hj
    obtain ⟨l',y⟩ := List.mem_filter.mp hl
    obtain ⟨uj,z⟩ := List.mem_filter.mp j'
    obtain ⟨ul,w⟩ := List.mem_filter.mp l'
    exact h.good.red i hi k hk ne j uj l ul z w x y
  change s.length ≤ 1
  cases hs : s with
  | nil => simp
  | cons j l =>
    rw [hs] at one nd
    cases l with
    | nil => simp
    | cons k l =>
      have := one j (by simp) k (by simp)
      subst k
      simp at nd

theorem Regular.dotSum (h : Regular M) (hi : i ∈ I32) : tot I32 (dot M i) = 36 := by
  change E M I32 (I32.filter (M i)) = 36
  rw [← Etr]
  have col : ∀ j ∈ I32.filter (M i), deg (tr M) I32 j = 6 :=
    fun j hj => h.col j (List.mem_filter.mp hj).1
  unfold E
  rw [tot_congr (g:=fun _ => 6) col,tot_const]
  change deg M I32 i * 6 = 36
  rw [h.row i hi]

theorem Regular.miss (h : Regular M) (hi : i ∈ I32) :
    ∃ p ∈ I32, p ≠ i ∧ dot M i p = 0 ∧
      ∀ k ∈ I32, k ≠ i → k ≠ p → dot M i k = 1 := by
  let rest := I32.erase i
  have length : rest.length = 31 := List.length_erase_of_mem hi
  have sum : tot rest (dot M i) = 30 := by
    have a := h.dotSum hi
    rw [tot_erase hi,h.selfDot hi] at a
    exact Nat.add_left_cancel a
  have bound : ∀ k ∈ rest, dot M i k ≤ 1 :=
    fun k hk => h.capDot hi (List.erase_subset hk)
      (fun eq => h.good.rows.not_mem_erase (eq.symm ▸ hk))
  have ex : ∃ p ∈ rest, dot M i p = 0 := by
    apply Classical.byContradiction
    intro no
    have le := tot_le (s:=rest) (f:=fun _ => 1) (g:=dot M i)
      (fun k hk => Nat.pos_of_ne_zero (fun eq => no ⟨k,hk,eq⟩))
    rw [tot_const,length] at le
    omega
  obtain ⟨p,hp,z⟩ := ex
  refine ⟨p,List.erase_subset hp,fun eq => h.good.rows.not_mem_erase (eq ▸ hp),z,?_⟩
  intro k hk ki kp
  have inrest : k ∈ rest := (List.mem_erase_of_ne ki).mpr hk
  have inrest' : k ∈ rest.erase p := (List.mem_erase_of_ne kp).mpr inrest
  have le := tot_le (s:=(rest.erase p).erase k) (f:=dot M i) (g:=fun _ => 1)
    (fun l hl => bound l (List.erase_subset (List.erase_subset hl)))
  rw [tot_const,List.length_erase_of_mem inrest',List.length_erase_of_mem hp,length] at le
  rw [tot_erase hp,z,tot_erase inrest'] at sum
  have := bound k inrest
  omega

def Partners (M : Matrix) (P : Nat → Nat) :=
  ∀ i ∈ I32, P i ∈ I32 ∧ P i ≠ i ∧ dot M i (P i) = 0 ∧
    ∀ k ∈ I32, k ≠ i → k ≠ P i → dot M i k = 1

theorem Regular.matching (h : Regular M) : ∃ P, Partners M P := by
  classical
  let P := fun i => if hi : i ∈ I32 then Classical.choose (h.miss hi) else 0
  refine ⟨P,?_⟩
  intro i hi
  simpa only [P,dite_eq_left hi] using Classical.choose_spec (h.miss hi)

variable {P Q : Nat → Nat}
theorem Partners.invol (p : Partners M P) (hi : i ∈ I32) : P (P i) = i := by
  have u := p i hi
  have v := p (P i) u.1
  by_cases e : i = P (P i)
  · exact e.symm
  · have := v.2.2.2 i hi (Ne.symm u.2.1) e
    rw [dotSym,u.2.2.1] at this
    contradiction

def ind (x : Bool) : Nat := if x then 1 else 0

theorem gram (h : Regular M) (p : Partners M P) (hi : i ∈ I32) (hk : k ∈ I32) :
    dot M i k + ind (k == P i) = 1 + 5*ind (k == i) := by
  have u := p i hi
  by_cases e : k = i
  · subst k
    simp [ind,Ne.symm u.2.1,h.selfDot hi]
  by_cases f : k = P i
  · subst k
    simp [ind,u.2.1,u.2.2.1]
  simp [ind,e,f,u.2.2.2 k hk e f]

theorem deltaSum {s : L} (nd : s.Nodup) (hi : i ∈ s) (f : Nat → Nat) :
    tot s (fun k => ind (k == i) * f k) = f i := by
  rw [tot_erase hi]
  have zero : ∀ k ∈ s.erase i, ind (k == i) * f k = 0 := by
    intro k hk
    have ne : k ≠ i := fun eq => nd.not_mem_erase (eq ▸ hk)
    simp [ind,ne]
  rw [tot_congr (g:=fun _ => 0) zero,tot_const]
  simp [ind]

theorem triple (h : Regular M) (p : Partners M P) (hi : i ∈ I32) (hj : j ∈ I32) :
    E M (I32.filter (fun k => M k j)) (I32.filter (M i)) + ind (M (P i) j) =
      6 + 5*ind (M i j) := by
  let f := fun k => ind (M k j)
  have point : ∀ k ∈ I32, dot M i k * f k + ind (k == P i)*f k =
      f k + 5*(ind (k == i)*f k) := by
    intro k hk
    rw [← Nat.add_mul,gram h p hi hk,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have z := tot_congr (s:=I32)
    (f:=fun k => dot M i k * f k + ind (k == P i)*f k)
    (g:=fun k => f k + 5*(ind (k == i)*f k)) point
  rw [tot_add,tot_add,tot_mul,deltaSum h.good.rows (p i hi).1,
      deltaSum h.good.rows hi] at z
  have sum : tot I32 f = 6 := by
    unfold f ind
    rw [tot_ones]
    exact h.col j hj
  rw [sum] at z
  unfold E
  rw [tot_filter]
  have eq : ∀ k ∈ I32, (if M k j then deg M (I32.filter (M i)) k else 0) = dot M i k * f k := by
    intro k _
    cases x : M k j <;> simp [f,ind,x,dot]
  rw [tot_congr eq]
  exact z

theorem intertwine (h : Regular M) (p : Partners M P) (q : Partners (tr M) Q)
    (hi : i ∈ I32) (hj : j ∈ I32) : M (P i) j = M i (Q j) := by
  have x := triple h p hi hj
  have y := triple h.flip q hj hi
  rw [Etr] at y
  unfold tr at y
  have eq : ind (M (P i) j) = ind (M i (Q j)) := Nat.add_left_cancel (x.trans y.symm)
  cases a : M (P i) j <;> cases b : M i (Q j) <;> simp [ind,a,b] at eq ⊢

theorem blocks (h : Regular M) (p : Partners M P) (q : Partners (tr M) Q)
    (hi : i ∈ I32) (hj : j ∈ I32) :
    M (P i) (Q j) = M i j ∧ M (P i) j = M i (Q j) ∧
      ¬ (M i j = true ∧ M i (Q j) = true) := by
  have a := intertwine h p q hi (q j hj).1
  rw [q.invol hj] at a
  have b := intertwine h p q hi hj
  refine ⟨a,b,?_⟩
  rintro ⟨x,y⟩
  exact (q j hj).2.1 (h.good.red i hi (P i) (p i hi).1 (Ne.symm (p i hi).2.1)
    j hj (Q j) (q j hj).1 x y (b.trans y) (a.trans x)).symm

#print axioms blocks
