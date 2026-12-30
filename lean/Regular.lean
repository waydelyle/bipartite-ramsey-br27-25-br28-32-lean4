module

public import Core86

@[expose] public section

set_option maxHeartbeats 1000000
def Impossible (m n a b : Nat) :=
  ∀ (M : Matrix) (R C : L), R.length = m → C.length = n → Good M R C a b → False

theorem no27 : Impossible 27 15 4 8 := by
  intro M R C u v h
  have low := (@Bound.average 4 8 27 15 86 90 core86 (by decide) (by decide)) _ _ _ u v h
  have cap := h.pairCap 3
  rw [u,v] at cap
  omega

theorem no28 : Impossible 28 15 4 8 := by
  intro M R C u v h
  apply no27 _ (R.take 27) C _ v (h.restrict (List.take_sublist _ _) (List.Sublist.refl _))
  simp [u]

variable {m n a b d : Nat} {M : Matrix} {R C : L}
theorem minDegree (bad : Impossible (m-1) (n-d) (a-1) b) (ha : 0 < a)
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) :
    ∀ i ∈ R, d+1 ≤ deg M C i := by
  intro i hi
  have cnt := splitCols M C i
  by_cases low : deg M C i ≤ d
  · exact False.elim (bad _ _ ((blueCols M C i).take (n-d))
      (by rw [List.length_erase_of_mem hi,u]) (by rw [List.length_take,Nat.min_eq_left (by omega)])
      ((h.drop ha hi).restrict (List.Sublist.refl _) (List.take_sublist _ _)))
  · omega

theorem descent (bad : Impossible (m-1) (n-d) (a-1) b) (ha : 0 < a)
    (fail : m*(d*(d+1))+n*(n-1) < 2*d*(m*(d+1))) : Impossible m n a b := by
  intro M R C u v h
  have le := tot_le (f:=fun _ => d+1) (g:=deg M C) (minDegree bad ha u v h)
  rw [tot_const,u] at le
  have l := Nat.mul_le_mul_left (2*d) le
  have cap := h.pairCap d
  rw [u,v] at cap
  exact Nat.not_lt_of_ge (Nat.le_trans l cap) fail

theorem no29 : Impossible 29 18 5 8 := descent (d:=3) no28 (by decide) (by decide)
theorem no30 : Impossible 30 22 6 8 := descent (d:=4) no29 (by decide) (by decide)
theorem no31 : Impossible 31 27 7 8 := descent (d:=5) no30 (by decide) (by decide)

theorem degreeSix (u : R.length = 32) (v : C.length = 32) (h : Good M R C 8 8) :
    ∀ i ∈ R, deg M C i = 6 := by
  intro i hi
  have low := minDegree (d:=5) no31 (by decide) u v h i hi
  have top := h.lostCap hi
  have each : ∀ j ∈ C.filter (M i), 6 ≤ deg (tr M) R j :=
    fun j hj => minDegree (d:=5) no31 (by decide) v u h.flip j (List.mem_filter.mp hj).1
  have le := tot_le (f:=fun _ => 6) (g:=deg (tr M) R) each
  rw [tot_const] at le
  change deg M C i * 6 ≤ lost M R C i at le
  omega

def I32 := List.range 32
theorem asGood (h : IsValidMatrix 32 32 8 8 M) : Good M I32 I32 8 8 := by
  refine ⟨List.nodup_range,List.nodup_range,?_,?_⟩
  · intro i hi k hk ne j hj l hl x y z w
    by_cases eq : j = l
    · exact eq
    · apply False.elim
      apply h.1
      refine ⟨[i,k],[j,l],⟨by simp [ne],rfl,by simp [I32] at *; exact ⟨hi,hk⟩⟩,
        ⟨by simp [eq],rfl,by simp [I32] at *; exact ⟨hj,hl⟩⟩,?_⟩
      simp [x,y,z,w]
  · intro r c nr nc lr lc sr sc blue
    exact h.2 ⟨r,c,⟨nr,lr,sr⟩,⟨nc,lc,sc⟩,blue⟩

structure Regular (M : Matrix) : Prop where
  good : Good M I32 I32 8 8
  row : ∀ i ∈ I32, deg M I32 i = 6
  col : ∀ j ∈ I32, deg (tr M) I32 j = 6

theorem regular32 (h : IsValidMatrix 32 32 8 8 M) : Regular M :=
  ⟨asGood h,degreeSix rfl rfl (asGood h),degreeSix rfl rfl (asGood h).flip⟩

theorem Regular.flip (h : Regular M) : Regular (tr M) := ⟨h.good.flip,h.col,h.row⟩
theorem Regular.edges (h : Regular M) : E M I32 I32 = 192 := by
  unfold E
  rw [tot_congr (g:=fun _ => 6) h.row,tot_const]
  rfl
#print axioms regular32
