module

public import Pairing

@[expose] public section

set_option maxHeartbeats 1500000
variable {M : Matrix} {P Q : Nat → Nat} {i k j l : Nat}

def reps (P : Nat → Nat) := I32.filter (fun i => decide (i < P i))
theorem repsSub (P) : reps P ⊆ I32 := List.filter_sublist.subset
theorem repsNd (P) : (reps P).Nodup := List.nodup_range.sublist List.filter_sublist

theorem Partners.perm (p : Partners M P) : (I32.map P).Perm I32 := by
  have nd : ∀ s ⊆ I32, List.Nodup s → (s.map P).Nodup := by
    intro s
    induction s with
    | nil => simp
    | cons i l ih =>
      intro sub hn
      obtain ⟨ni,nl⟩ := List.nodup_cons.mp hn
      have hl : l ⊆ I32 := fun _ h => sub (List.mem_cons_of_mem _ h)
      refine List.nodup_cons.mpr ⟨?_,ih hl nl⟩
      intro x
      obtain ⟨k,hk,e⟩ := List.mem_map.mp x
      have eq := congrArg P e
      rw [p.invol (hl hk),p.invol (sub (by simp))] at eq
      exact ni (eq ▸ hk)
  apply (List.perm_ext_iff_of_nodup (nd _ (List.Subset.refl _) List.nodup_range) List.nodup_range).mpr
  intro i
  constructor
  · intro x
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp x
    exact (p k hk).1
  · intro hi
    exact List.mem_map.mpr ⟨P i,(p i hi).1,p.invol hi⟩

theorem Partners.sum (p : Partners M P) (f : Nat → Nat) :
    tot I32 f = tot (reps P) (fun i => f i + f (P i)) := by
  let a := fun i => if i < P i then f (P i) else 0
  have h : tot I32 a = tot I32 (fun i => a (P i)) := by
    simpa [tot,Function.comp_def] using (p.perm.map a).sum_nat.symm
  unfold reps
  rw [tot_add,tot_filter,tot_filter]
  simp only [decide_eq_true_eq]
  change _ = _ + tot I32 a
  rw [h,← tot_add]
  apply tot_congr
  intro i hi
  unfold a
  rw [p.invol hi]
  have := (p i hi).2.1
  by_cases lt : i < P i
  · simp [lt,Nat.not_lt.mpr (Nat.le_of_lt lt)]
  · simp [lt,show P i < i by omega]

theorem Partners.size (p : Partners M P) : (reps P).length = 16 := by
  have z := p.sum (fun _ => 1)
  rw [tot_const,tot_const] at z
  change 32 * 1 = _ at z
  omega

theorem Partners.other (p : Partners M P) (hi : i ∈ reps P) (hk : k ∈ reps P) :
    i ≠ P k := by
  intro e
  have lt := of_decide_eq_true (List.mem_filter.mp hi).2
  have lt' := of_decide_eq_true (List.mem_filter.mp hk).2
  rw [e,p.invol (repsSub _ hk)] at lt
  omega

attribute [local irreducible] I32

def collapse (M : Matrix) (Q : Nat → Nat) : Matrix := fun i j => M i j || M i (Q j)
def overlap (N : Matrix) (s : L) (i k : Nat) := deg N (s.filter (N i)) k
theorem overlapSum (N s i k) :
    overlap N s i k = tot s (fun j => ind (N i j) * ind (N k j)) := by
  unfold overlap deg
  rw [← tot_ones,tot_filter]
  apply tot_congr
  intro j _
  cases N i j <;> simp [ind]

theorem quotientDegree (h : Regular M) (p : Partners M P) (q : Partners (tr M) Q)
    (hi : i ∈ I32) : deg (collapse M Q) (reps Q) i = 6 := by
  have sum := q.sum (fun j => ind (M i j))
  have val : tot I32 (fun j => ind (M i j)) = 6 := by
    unfold ind
    rw [tot_ones]
    exact h.row _ hi
  rw [← val,sum]
  unfold deg
  rw [← tot_ones]
  apply tot_congr
  intro j hj
  have no := (blocks h p q hi (repsSub _ hj)).2.2
  cases a : M i j <;> cases b : M i (Q j) <;> simp [ind,collapse,a,b] at no ⊢

theorem product_split (a b c d : Bool) (x : ¬ (a = true ∧ b = true))
    (y : ¬ (c = true ∧ d = true)) :
    ind (a || b) * ind (c || d) =
      ind a * ind c + ind a * ind d + (ind b * ind d + ind b * ind c) := by
  revert x y; cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem quotientOverlap (h : Regular M) (p : Partners M P) (q : Partners (tr M) Q)
    (hi : i ∈ reps P) (hk : k ∈ reps P) (ne : i ≠ k) :
    overlap (collapse M Q) (reps Q) i k = 2 := by
  have u := repsSub _ hi
  have v := repsSub _ hk
  have w := p i u
  have d : dot M i k = 1 := w.2.2.2 k v ne.symm (p.other hk hi)
  have neq : P k ≠ P i := by
    intro e
    have g := congrArg P e
    rw [p.invol v,p.invol u] at g
    exact ne g.symm
  have e := w.2.2.2 (P k) (p k v).1 (p.other hi hk).symm neq
  change overlap M I32 i k = 1 at d
  change overlap M I32 i (P k) = 1 at e
  rw [overlapSum] at d e
  have zz := congr (congrArg (fun a b : Nat => a + b) d) e
  refine Eq.trans ?_ zz
  rw [overlapSum,← tot_add,q.sum]
  apply tot_congr
  intro j hj
  have z := repsSub _ hj
  have b := blocks h p q v z
  rw [b.1,b.2.1]
  have bi := (blocks h p q u z).2.2
  have bk := b.2.2
  exact product_split _ _ _ _ bi bk

def DesignSide (N : Matrix) (R C : L) :=
  (∀ i ∈ R, deg N C i = 6) ∧ (∀ i ∈ R, ∀ k ∈ R, i ≠ k → overlap N C i k = 2)
theorem designSide (h : Regular M) (p : Partners M P) (q : Partners (tr M) Q) :
    DesignSide (collapse M Q) (reps P) (reps Q) :=
  ⟨fun _ hi => quotientDegree h p q (repsSub _ hi),fun _ hi _ hk => quotientOverlap h p q hi hk⟩

theorem designFlip (h : Regular M) (p : Partners M P) (q : Partners (tr M) Q) :
    DesignSide (tr (collapse M Q)) (reps Q) (reps P) := by
  have eq : ∀ j ∈ reps Q, ∀ i ∈ reps P, tr (collapse M Q) j i = collapse (tr M) P j i := by
    intro j hj i hi
    simp [tr,collapse,intertwine h p q (repsSub _ hi) (repsSub _ hj)]
  constructor
  · intro j hj
    rw [← quotientDegree h.flip q p (repsSub _ hj)]
    unfold deg
    rw [← tot_ones,← tot_ones]
    exact tot_congr fun i hi => by rw [eq j hj i hi]
  · intro j hj l hl ne
    rw [← quotientOverlap h.flip q p hj hl ne,overlapSum,overlapSum]
    exact tot_congr fun i hi => by rw [eq j hj i hi,eq l hl i hi]

def pickCol (M : Matrix) (Q : Nat → Nat) (i j : Nat) := if M i j then j else Q j
def pickRow (M : Matrix) (P : Nat → Nat) (i k j : Nat) :=
  if M i j == M k j then k else P k

theorem pickIncident (h : Regular M) (p : Partners M P) (q : Partners (tr M) Q)
    (_hi : i ∈ I32) (hk : k ∈ I32) (hj : j ∈ I32)
    (x : collapse M Q i j = true) (y : collapse M Q k j = true) :
    M i (pickCol M Q i j) = true ∧ M (pickRow M P i k j) (pickCol M Q i j) = true := by
  have a := blocks h p q hk hj
  cases u : M i j <;> cases v : M k j <;>
    simp [pickCol,pickRow,collapse,u,v,a.1,a.2.1] at x y ⊢ <;> simp_all

def OddBlocks (N S : Matrix) (R C : L) :=
  ∀ i ∈ R, ∀ k ∈ R, i ≠ k → ∀ j ∈ C, ∀ l ∈ C, j ≠ l →
    N i j = true → N k j = true → N i l = true → N k l = true →
    (S i j == S k j) ≠ (S i l == S k l)

theorem oddBlocks (h : Regular M) (p : Partners M P) (q : Partners (tr M) Q) :
    OddBlocks (collapse M Q) M (reps P) (reps Q) := by
  intro i hi k hk ne j hj l hl diff x y z w eq
  have a := repsSub _ hi
  have b := repsSub _ hk
  have c := repsSub _ hj
  have d := repsSub _ hl
  have r := pickIncident h p q a b c x y
  have s := pickIncident h p q a b d z w
  have same : pickRow M P i k j = pickRow M P i k l := by unfold pickRow; rw [eq]
  rw [← same] at s
  have mem : pickRow M P i k j ∈ I32 := by
    unfold pickRow
    split
    · exact b
    · exact (p k b).1
  have neq : i ≠ pickRow M P i k j := by
    unfold pickRow
    split
    · exact ne
    · exact p.other hi hk
  have cj : pickCol M Q i j ∈ I32 := by
    unfold pickCol
    split
    · exact c
    · exact (q j c).1
  have cl : pickCol M Q i l ∈ I32 := by
    unfold pickCol
    split
    · exact d
    · exact (q l d).1
  have bad := h.good.red i a _ mem neq _ cj _ cl r.1 s.1 r.2 s.2
  unfold pickCol at bad
  split at bad <;> split at bad
  · exact diff bad
  · exact q.other hj hl bad
  · exact q.other hl hj bad.symm
  · have e := congrArg Q bad
    rw [q.invol c,q.invol d] at e
    exact diff e

def SignedDesign (N S : Matrix) (R C : L) :=
  R.Nodup ∧ C.Nodup ∧ R.length = 16 ∧ C.length = 16 ∧
    DesignSide N R C ∧ DesignSide (tr N) C R ∧ OddBlocks N S R C

theorem pairedQuotient (h : IsValidMatrix 32 32 8 8 M) :
    ∃ (N S : Matrix) (R C : L), SignedDesign N S R C := by
  have g := regular32 h
  obtain ⟨P,p⟩ := g.matching
  obtain ⟨Q,q⟩ := g.flip.matching
  exact ⟨_,_,_,_,repsNd P,repsNd Q,p.size,q.size,designSide g p q,designFlip g p q,oddBlocks g p q⟩
#print axioms pairedQuotient
