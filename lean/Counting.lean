module

public import Ramsey

@[expose] public section

set_option maxHeartbeats 800000
abbrev L := List Nat
def tot (s : L) (f : Nat → Nat) := (s.map f).sum
@[simp] theorem tot_nil (f) : tot [] f = 0 := rfl
@[simp] theorem tot_cons (a s f) : tot (a::s) f = f a + tot s f := by simp [tot]
theorem tot_add (s : L) (f g : Nat → Nat) :
    tot s (fun i => f i + g i) = tot s f + tot s g := by
  induction s <;> simp_all <;> omega
theorem tot_mul (s : L) (a : Nat) (f : Nat → Nat) :
    tot s (fun i => a * f i) = a * tot s f := by
  induction s <;> simp_all [Nat.mul_add]
theorem tot_const (s : L) (a : Nat) : tot s (fun _ => a) = s.length * a := by
  induction s <;> simp_all [Nat.succ_mul] <;> omega
theorem tot_le {s : L} {f g : Nat → Nat} (h : ∀ i ∈ s, f i ≤ g i) : tot s f ≤ tot s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [tot_cons,tot_cons]
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem tot_congr {s : L} {f g : Nat → Nat} (h : ∀ i ∈ s, f i = g i) : tot s f = tot s g :=
  Nat.le_antisymm (tot_le fun i hi => Nat.le_of_eq (h i hi)) (tot_le fun i hi => Nat.le_of_eq (h i hi).symm)
theorem tot_swap (s t : L) (f : Nat → Nat → Nat) :
    tot s (fun i => tot t (f i)) = tot t (fun j => tot s (fun i => f i j)) := by
  induction s with
  | nil => simp [tot_const]
  | cons i l ih => simp [tot_add,ih]
theorem tot_erase {s : L} {i} (hi : i ∈ s) (f) :
    tot s f = f i + tot (s.erase i) f := by
  rw [← tot_cons]
  exact ((List.perm_cons_erase hi).map f).sum_nat
theorem tot_filter (s : L) (p : Nat → Bool) (f) :
    tot (s.filter p) f = tot s (fun j => if p j then f j else 0) := by
  induction s with
  | nil => rfl
  | cons i l ih => cases hp : p i <;> simp [hp,ih]
theorem tot_ones (s : L) (p : Nat → Bool) :
    tot s (fun j => if p j then 1 else 0) = (s.filter p).length := by
  rw [← tot_filter s p (fun _ => 1),tot_const,Nat.mul_one]

def tr (M : Matrix) : Matrix := fun j i => M i j
def deg (M : Matrix) (C : L) (i : Nat) := (C.filter (M i)).length
def E (M : Matrix) (R C : L) := tot R (deg M C)
def blueCols (M : Matrix) (C : L) (i : Nat) := C.filter fun j => !M i j
def lost (M : Matrix) (R C : L) (i : Nat) := tot (C.filter (M i)) (deg (tr M) R)
theorem Etr (M R C) : E (tr M) C R = E M R C := by
  unfold E deg tr
  simp only [← tot_ones]
  exact tot_swap C R fun j i => if M i j then 1 else 0

theorem splitCols (M C i) : deg M C i + (blueCols M C i).length = C.length := by
  simpa [deg,blueCols] using (List.filter_append_perm (M i) C).length_eq
structure Good (M : Matrix) (R C : L) (a b : Nat) : Prop where
  rows : R.Nodup
  cols : C.Nodup
  red : ∀ i ∈ R, ∀ k ∈ R, i ≠ k → ∀ j ∈ C, ∀ l ∈ C,
    M i j = true → M i l = true → M k j = true → M k l = true → j = l
  blue : ∀ r c : L, r.Nodup → c.Nodup → r.length = a → c.length = b →
    r ⊆ R → c ⊆ C → (∀ i ∈ r, ∀ j ∈ c, M i j = false) → False

variable {M : Matrix} {R C : L} {a b i : Nat}
theorem Good.flip (h : Good M R C a b) : Good (tr M) C R b a := by
  refine ⟨h.cols,h.rows,?_,?_⟩
  · intro j hj l hl ne i hi k hk x y z w
    by_cases eq : i = k
    · exact eq
    · exact False.elim (ne (h.red i hi k hk eq j hj l hl x z y w))
  · exact fun c r u v l m s t w => h.blue r c v u m l t s (fun i hi j hj => w j hj i hi)
theorem Good.restrict (h : Good M R C a b) {r c : L} (u : r.Sublist R) (v : c.Sublist C) :
    Good M r c a b :=
  ⟨h.rows.sublist u,h.cols.sublist v,
   fun i x k y ne j z l t => h.red i (u.subset x) k (u.subset y) ne j (v.subset z) l (v.subset t),
   fun i j x y z t r' c' => h.blue i j x y z t (r'.trans u.subset) (c'.trans v.subset)⟩

theorem Good.drop (h : Good M R C a b) (ha : 0 < a) (hi : i ∈ R) :
    Good M (R.erase i) (blueCols M C i) (a-1) b := by
  have g := h.restrict (List.erase_sublist (a:=i)) (List.filter_sublist (p:=fun j => !M i j))
  refine ⟨g.rows,g.cols,g.red,?_⟩
  intro r c nr nc lr lc sr sc w
  apply h.blue (i::r) c (List.nodup_cons.mpr ⟨fun h' => h.rows.not_mem_erase (sr h'),nr⟩)
    nc (by simp; omega) lc _ (sc.trans List.filter_sublist.subset)
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · intro j hj
      simpa using (List.mem_filter.mp (sc hj)).2
    · exact w k hk
  · intro k hk
    exact (List.mem_cons.mp hk).elim (fun eq => eq ▸ hi) (fun x => List.erase_subset (sr x))

theorem edgeSplit (hi : i ∈ R) :
    E M R C = deg M C i + E M (R.erase i) C := tot_erase hi _
theorem residualSplit (hi : i ∈ R) :
    E M R C = lost M R C i + E M (R.erase i) (blueCols M C i) := by
  have zero : deg M (blueCols M C i) i = 0 := by
    simp [deg,blueCols,List.filter_filter]
  have e := edgeSplit (M:=M) (C:=blueCols M C i) hi
  rw [zero,Nat.zero_add] at e
  rw [← e,← Etr,← Etr M R (blueCols M C i)]
  have p := ((List.filter_append_perm (M i) C).map (deg (tr M) R)).sum_nat
  simpa [E,lost,tot,blueCols] using p.symm

theorem mass (M R C) :
    tot R (lost M R C) = tot C (fun j => deg (tr M) R j * deg (tr M) R j) := by
  unfold lost
  simp only [tot_filter]
  rw [tot_swap R C (fun i j => if M i j then deg (tr M) R j else 0)]
  apply tot_congr
  intro j _
  rw [← tot_filter R (fun i => M i j) (fun _ => deg (tr M) R j),tot_const]
  rfl

theorem sqTangent (d q : Nat) : (2*q+1)*d ≤ d*d+q*(q+1) := by
  by_cases h : d ≤ q
  · have h' : d + (q-d) = q := by omega
    generalize q-d = x at h'
    rw [← h']
    exact (by rw [Nat.two_mul]; simp [Nat.mul_add,Nat.mul_comm]; omega)
  · obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ d by omega)
    rw [e]
    rw [Nat.two_mul]; simp [Nat.mul_add,Nat.mul_comm]
    omega
theorem massLower (M R C q) :
    (2*q+1)*E M R C ≤ tot R (lost M R C) + C.length*(q*(q+1)) := by
  have le := tot_le (s:=C) (f:=fun j => (2*q+1)*deg (tr M) R j)
      (g:=fun j => deg (tr M) R j * deg (tr M) R j + q*(q+1))
      (fun j _ => sqTangent _ _)
  rw [tot_mul,tot_add,tot_const,← mass] at le
  rw [← Etr]
  exact le

theorem Good.lostCap (h : Good M R C a b) (hi : i ∈ R) :
    lost M R C i ≤ deg M C i + (R.length-1) := by
  let s := C.filter (M i)
  change E (tr M) s R ≤ _
  rw [Etr,edgeSplit hi]
  have self : deg M s i = deg M C i := by simp [deg,s,List.filter_filter]
  rw [self]
  apply Nat.add_le_add_left
  have hle : ∀ k ∈ R.erase i, deg M s k ≤ 1 := by
    intro k hk
    have ne : i ≠ k := by intro he; subst k; exact h.rows.not_mem_erase hk
    let t := s.filter (M k)
    have nd : t.Nodup := h.cols.sublist (List.filter_sublist.trans List.filter_sublist)
    have one : ∀ j ∈ t, ∀ l ∈ t, j = l := by
      intro j hj l hl
      obtain ⟨j',x⟩ := List.mem_filter.mp hj
      obtain ⟨l',y⟩ := List.mem_filter.mp hl
      obtain ⟨uj,z⟩ := List.mem_filter.mp j'
      obtain ⟨ul,w⟩ := List.mem_filter.mp l'
      exact h.red i hi k (List.erase_subset hk) ne j uj l ul z w x y
    change t.length ≤ 1
    cases ht : t with
    | nil => simp
    | cons j l =>
      rw [ht] at one nd
      cases l with
      | nil => simp
      | cons k l =>
        have := one j (by simp) k (by simp)
        subst k
        simp at nd
  have le := tot_le (f:=deg M s) (g:=fun _ => 1) hle
  rw [tot_const,List.length_erase_of_mem hi,Nat.mul_one] at le
  exact le

theorem Good.pairCap (h : Good M R C a b) (q : Nat) :
    2*q*E M R C ≤ R.length*(q*(q+1)) + C.length*(C.length-1) := by
  have low := massLower (tr M) C R q
  have top := tot_le (s:=C) (f:=lost (tr M) C R)
    (g:=fun j => deg (tr M) R j + (C.length-1)) (fun _ x => h.flip.lostCap x)
  rw [tot_add,tot_const] at top
  change _ ≤ E (tr M) C R + _ at top
  rw [Etr] at top
  rw [Etr,Nat.add_mul,Nat.one_mul] at low
  omega

def Bound (m n a b w : Nat) := ∀ (M : Matrix) (R C : L),
    R.length = m → C.length = n → Good M R C a b → w ≤ E M R C
variable {m n w : Nat}
theorem Bound.flip (p : Bound m n a b w) : Bound n m b a w := by
  intro M R C u v h
  rw [← Etr]
  exact p _ _ _ v u h.flip
theorem zeroBound : Bound m n a b 0 := fun _ _ _ _ _ _ => Nat.zero_le _
theorem baseBound : Bound m n 1 b (m*(n+1-b)) := by
  intro M R C u v h
  rw [← u,← tot_const]
  apply tot_le
  intro i hi
  let s := blueCols M C i
  have lt : s.length < b := by
    by_cases le : b ≤ s.length
    · exact False.elim (h.blue [i] (s.take b) (by simp)
        ((h.cols.sublist List.filter_sublist).sublist (List.take_sublist _ _))
        rfl (by rw [List.length_take,Nat.min_eq_left le])
        (by simpa) ((List.take_subset _ _).trans List.filter_sublist.subset)
        (by
          intro j hj k hk
          simp at hj
          subst j
          have hm : k ∈ s := List.take_subset b s hk
          simpa using (List.mem_filter.mp hm).2))
    · omega
  have := splitCols M C i
  change (blueCols M C i).length < b at lt
  omega

theorem Bound.average {w' : Nat} (p : Bound (m-1) n a b w)
    (_pos : 1 < m) (test : (m-1)*(w'-1) < m*w) : Bound m n a b w' := by
  intro M R C u v h
  have le : ∀ i ∈ R, w + deg M C i ≤ E M R C := by
    intro i hi
    have z := p M (R.erase i) C (by rw [List.length_erase_of_mem hi,u]) v
      (h.restrict List.erase_sublist (List.Sublist.refl _))
    have := edgeSplit (M:=M) (C:=C) hi
    omega
  have k := tot_le (f:=fun i => w + deg M C i) (g:=fun _ => E M R C) le
  rw [tot_add,tot_const,tot_const,u] at k
  change m*w + E M R C ≤ _ at k
  by_cases lt : E M R C < w'
  · have z := Nat.mul_le_mul_left (m-1) (show E M R C ≤ w'-1 by omega)
    rw [Nat.sub_mul,Nat.one_mul] at z
    omega
  · omega
