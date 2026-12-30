module

public import Ramsey
public import Counting

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace BR27

variable {M : Matrix} {R C T U : L} {i j a b n : Nat}

theorem sumMin {f : Nat → Nat} (h : ∀ i ∈ T, n ≤ f i) : T.length * n ≤ tot T f := by
  rw [← tot_const]; exact tot_le h

theorem sumMax {f : Nat → Nat} (h : ∀ i ∈ T, f i ≤ n) : tot T f ≤ T.length * n := by
  rw [← tot_const]; exact tot_le h

theorem one {T : L} (p : 1 ≤ T.length) : ∃ i, i ∈ T := by
  cases T with
  | nil => simp at p
  | cons i t => exact ⟨i,by simp⟩

theorem two (nd : T.Nodup) (p : 2 ≤ T.length) : ∃ i ∈ T, ∃ j ∈ T, i ≠ j := by
  match T with
  | i::j::_ => exact ⟨i,by simp,j,by simp,fun h => (List.nodup_cons.mp nd).1 (by simp [h])⟩
  | [] | [_] => simp at p

def diff (T U : L) := T.filter fun i => !(U.contains i)
@[simp] theorem memDiff : i ∈ diff T U ↔ i ∈ T ∧ i ∉ U := by simp [diff]
theorem diffNd (nd : T.Nodup) (U) : (diff T U).Nodup := nd.sublist List.filter_sublist
theorem diffSize (nd : T.Nodup) (U) : T.length ≤ (diff T U).length + U.length := by
  have e := (List.filter_append_perm U.contains T).length_eq
  rw [List.length_append] at e
  have le := (nd.sublist (List.filter_sublist (p:=U.contains))).length_le_of_subset
    (l₂:=U) (fun i hi => by simpa using (List.mem_filter.mp hi).2)
  unfold diff
  omega

theorem degMono (nd : T.Nodup) (sub : T ⊆ C) (M : Matrix) (i : Nat) :
    deg M T i ≤ deg M C i :=
  (nd.sublist List.filter_sublist).length_le_of_subset (fun _ h =>
    List.mem_filter.mpr ⟨sub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩)

theorem ovCap (g : Good M R C a b) (hi : i ∈ R) (hj : j ∈ R) (ne : i ≠ j) :
    deg M (C.filter (M i)) j ≤ 1 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,hu,v,hv,uv⟩ := two
    (g.cols.sublist (List.filter_sublist.trans List.filter_sublist))
    (show 2 ≤ (C.filter (M i) |>.filter (M j)).length from Nat.lt_of_not_ge h)
  simp only [List.mem_filter] at hu hv
  exact uv (g.red _ hi _ hj ne _ hu.1.1 _ hv.1.1 hu.1.2 hv.1.2 hu.2 hv.2)

theorem lossEq (hi : i ∈ R) :
    lost M R C i = deg M C i + tot (R.erase i) (deg M (C.filter (M i))) := by
  change E (tr M) (C.filter (M i)) R = _
  rw [Etr,edgeSplit hi]
  simp [deg,List.filter_filter,E]

theorem splitDeg (M C i j) :
    deg M (C.filter (M i)) j + deg M (blueCols M C i) j = deg M C j := by
  simpa [deg,blueCols] using ((List.filter_append_perm (M i) C).filter (M j)).length_eq

-- Deleting a list of rows and all their red neighbors.
theorem dropMany (g : Good M R C a b) (nd : T.Nodup) (sub : T ⊆ R) (le : T.length ≤ a) :
    ∃ X Y, Good M X Y (a-T.length) b ∧ X.length = R.length-T.length ∧
      X ⊆ R ∧ Y.Sublist C ∧ (∀ j ∈ C, j ∈ Y ↔ ∀ i ∈ T, M i j = false) ∧
      C.length ≤ Y.length + E M T C := by
  induction T generalizing R C a with
  | nil => exact ⟨R,C,g,rfl,List.Subset.refl _,List.Sublist.refl _,by simp_all,by simp [E]⟩
  | cons i T ih =>
    obtain ⟨ni,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨hi,st⟩ := List.cons_subset.mp sub
    rw [List.length_cons] at le
    have ss : T ⊆ R.erase i := fun j hj =>
      (List.mem_erase_of_ne (show j ≠ i from fun e => ni (e ▸ hj))).mpr (st hj)
    obtain ⟨X,Y,f,x,sx,y,m,s⟩ := ih (g.drop (by omega) hi) nt ss (by omega)
    rw [List.length_erase_of_mem hi] at x
    rw [List.length_cons]
    refine ⟨X,Y,by rwa [show a-(T.length+1) = a-1-T.length by omega],by omega,
      sx.trans List.erase_subset,y.trans List.filter_sublist,?_,?_⟩
    · intro j hj
      have e : j ∈ blueCols M C i ↔ M i j = false := by simp [blueCols,hj]
      simp only [List.forall_mem_cons]
      exact ⟨fun z => ⟨e.mp (y.subset z),(m _ (y.subset z)).mp z⟩,
        fun z => (m _ (e.mpr z.1)).mpr z.2⟩
    · have l : E M T (blueCols M C i) ≤ E M T C :=
        tot_le fun j _ => degMono (g.cols.sublist List.filter_sublist) List.filter_sublist.subset M j
      have := splitCols M C i
      change _ ≤ _ + tot (i::T) _
      rw [tot_cons]
      change _ ≤ _ + (_ + E M T C)
      omega

theorem blueLimit (g : Good M R C a b) (nd : T.Nodup) (sub : T ⊆ R)
    (len : T.length = a) : C.length < b + E M T C := by
  obtain ⟨X,Y,f,_,_,_,_,z⟩ := dropMany g nd sub (Nat.le_of_eq len)
  by_cases h : b ≤ Y.length
  · exact False.elim (f.blue [] (Y.take b) (by simp) (f.cols.sublist (List.take_sublist _ _))
      (by simp [len]) (by simp [Nat.min_eq_left h]) (List.nil_subset _) (List.take_subset _ _) (by simp))
  · omega

-- Rows of degree two can meet at most a-2 other such rows when
-- there are 8+a columns and blue a by 7 is forbidden (a = 2 or 3).
theorem twos (g : Good M R C a 7) (pa : 2 ≤ a) (lc : C.length = 8+a)
    (d : ∀ i ∈ R, deg M C i = 2) : 6*R.length ≤ R.length*a + 2*C.length := by
  have cap : ∀ i ∈ R, lost M R C i ≤ a := by
    intro i hi
    let B := blueCols M C i
    let X := (R.erase i).filter fun j => decide (deg M B j ≤ 1)
    have f := g.drop (by omega) hi
    have nx : X.Nodup := f.rows.sublist List.filter_sublist
    have size : X.length < a-1 := by
      by_cases h : a-1 ≤ X.length
      · let T := X.take (a-1)
        have st : T ⊆ X := List.take_subset _ _
        have lt : T.length = a-1 := by simp [T,Nat.min_eq_left h]
        have z := blueLimit f (nx.sublist (List.take_sublist _ _))
          (st.trans List.filter_sublist.subset) lt
        have le : E M T B ≤ T.length * 1 := sumMax fun _ h =>
          of_decide_eq_true (List.mem_filter.mp (st h)).2
        have := splitCols M C i
        have := d i hi
        unfold B T at le
        unfold T at lt
        omega
      · omega
    rw [lossEq hi,d i hi]
    have le := tot_le (s:=R.erase i) (f:=deg M (C.filter (M i)))
      (g:=fun j => if decide (deg M B j ≤ 1) then 1 else 0) (by
        intro j hj
        have ne : i ≠ j := by intro e; subst j; exact g.rows.not_mem_erase hj
        have := ovCap g hi (List.erase_subset hj) ne
        have := d j (List.erase_subset hj)
        have := splitDeg M C i j
        unfold B
        split <;> simp_all only [decide_eq_true_eq] <;> omega)
    rw [tot_ones] at le
    change _ ≤ X.length at le
    omega
  have low := massLower M R C 1
  have high := sumMax cap
  unfold E at low
  rw [tot_congr (g:=fun _ => 2) d,tot_const] at low
  omega

theorem smallCost (g : Good M R C a 7) (pa : 2 ≤ a) (lc : C.length = 8+a)
    (d : ∀ i ∈ R, 2 ≤ deg M C i) :
    ∃ m, 6*m ≤ m*a + 2*C.length ∧ 3*R.length ≤ E M R C + m := by
  let p := fun i => decide (deg M C i = 2)
  have f := g.restrict (List.filter_sublist (p:=p)) (List.Sublist.refl _)
  refine ⟨_,twos f pa lc (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2),?_⟩
  have z := sumMin (T:=R) (n:=3) (f:=fun i => deg M C i + if p i then 1 else 0) (by
    intro i hi; have hx := d i hi
    by_cases q : deg M C i = 2 <;> simp [p,q] <;> omega)
  rw [tot_add,tot_ones,Nat.mul_comm] at z
  exact z

theorem no2010 (g : Good M R C 2 7) (lr : R.length = 20) (lc : C.length = 10) : False := by
  have d : ∀ i ∈ R, 2 ≤ deg M C i := by
    intro i hi
    by_cases h : deg M C i ≤ 1
    · have t := splitCols M C i
      have f := (g.drop (by decide) hi).restrict (List.Sublist.refl _) (List.take_sublist 9 _)
      have x : (R.erase i).length = 19 := by rw [List.length_erase_of_mem hi,lr]
      have y : ((blueCols M C i).take 9).length = 9 := by rw [List.length_take]; omega
      have z := baseBound (b:=7) _ _ _ x y f
      have w := f.pairCap 2
      rw [x,y] at w
      omega
    · omega
  obtain ⟨m,x,y⟩ := smallCost g (by decide) lc d
  have z := g.pairCap 2
  rw [lr,lc] at z
  omega

theorem cost2111 : Bound 21 11 3 7 56 := by
  intro M R C lr lc g
  have d : ∀ i ∈ R, 2 ≤ deg M C i := by
    intro i hi
    have t := splitCols M C i
    by_cases h : deg M C i ≤ 1
    · exact False.elim (no2010 ((g.drop (by decide) hi).restrict (List.Sublist.refl _)
        (List.take_sublist 10 _)) (by rw [List.length_erase_of_mem hi,lr])
        (by rw [List.length_take]; omega))
    · omega
  obtain ⟨m,x,y⟩ := smallCost g (by decide) lc d
  omega

-- Reindex a rectangle on arbitrary distinct labels to apply the premise.
def idx (T : L) (i : Nat) := T[i]?.getD 0

theorem mapped {m k : Nat} (nd : T.Nodup) (len : T.length = m)
    (sel : Selection m k R) :
    (R.map (idx T)).Nodup ∧ (R.map (idx T)).length = k ∧ R.map (idx T) ⊆ T := by
  have lt : ∀ i ∈ R, i < T.length := fun _ h => len.symm ▸ List.mem_range.mp (sel.2.2 h)
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ sel.1), by simp [sel.2.1],?_⟩
  · intro i j hi hj ne e
    simp only [idx,List.getElem?_eq_getElem (lt i hi),List.getElem?_eq_getElem (lt j hj),
      Option.getD_some] at e
    exact ne (nd.getElem_inj.mp e)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    simp only [idx,List.getElem?_eq_getElem (lt j hj),Option.getD_some]
    exact List.getElem_mem _

def Premise := ∀ M, ¬ IsValidMatrix 24 21 6 7 M

theorem noRect (hyp : Premise) (g : Good M R C 6 7)
    (lr : R.length = 24) (lc : C.length = 21) : False := by
  apply hyp (fun i j => M (idx R i) (idx C j))
  constructor
  · rintro ⟨X,Y,hx,hy,z⟩
    obtain ⟨nx,lx,sx⟩ := mapped g.rows lr hx
    obtain ⟨ny,ly,sy⟩ := mapped g.cols lc hy
    obtain ⟨i,hi,k,hk,ne⟩ := two nx (by omega)
    obtain ⟨j,hj,l,hl,nj⟩ := two ny (by omega)
    have hit : ∀ i ∈ X.map (idx R), ∀ j ∈ Y.map (idx C), M i j = true := by
      intro r hr c hc
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
      exact z _ hp _ hq
    exact nj (g.red i (sx hi) k (sx hk) ne j (sy hj) l (sy hl)
      (hit _ hi _ hj) (hit _ hi _ hl) (hit _ hk _ hj) (hit _ hk _ hl))
  · rintro ⟨X,Y,hx,hy,z⟩
    obtain ⟨nx,lx,sx⟩ := mapped g.rows lr hx
    obtain ⟨ny,ly,sy⟩ := mapped g.cols lc hy
    apply g.blue _ _ nx ny lx ly sx sy
    intro i hi j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
    exact z _ hp _ hq

def S := List.range 25
theorem sizeS : S.length = 25 := List.length_range
theorem ndS : S.Nodup := List.nodup_range

theorem minFive (hyp : Premise) (g : Good M S S 7 7) (hi : i ∈ S) :
    5 ≤ deg M S i := by
  have e := splitCols M S i
  rw [sizeS] at e
  by_cases h : deg M S i ≤ 4
  · exact False.elim (noRect hyp ((g.drop (by decide) hi).restrict (List.Sublist.refl _)
      (List.take_sublist 21 _)) (by rw [List.length_erase_of_mem hi,sizeS])
      (by rw [List.length_take]; omega))
  · omega

structure Frame (M : Matrix) : Prop where
  good : Good M S S 7 7
  row : ∀ i ∈ S, 5 ≤ deg M S i
  col : ∀ i ∈ S, 5 ≤ deg (tr M) S i

theorem Frame.flip (h : Frame M) : Frame (tr M) := ⟨h.good.flip,h.col,h.row⟩

def high (M : Matrix) := S.filter fun i => decide (deg M S i = 6)
def low (M : Matrix) := S.filter fun i => !decide (deg M S i = 6)
abbrev H (M : Matrix) := high (tr M)
def line (M : Matrix) (u : Nat) := S.filter (tr M u)
def t (M : Matrix) := deg M (H M)
@[simp] theorem memHigh : i ∈ high M ↔ i ∈ S ∧ deg M S i = 6 := by simp [high]
@[simp] theorem memLow : i ∈ low M ↔ i ∈ S ∧ deg M S i ≠ 6 := by simp [low]
@[simp] theorem memLine : i ∈ line M j ↔ i ∈ S ∧ M i j = true := by simp [line,tr]
theorem ndLine (M j) : (line M j).Nodup := ndS.sublist List.filter_sublist
theorem ndH (M) : (H M).Nodup := ndS.sublist List.filter_sublist
theorem lineSix (hj : j ∈ H M) : (line M j).length = 6 := (memHigh.mp hj).2
theorem totalLH (M) : (low M).length + (high M).length = 25 := by
  have e := (List.filter_append_perm (fun i => decide (deg M S i = 6)) S).length_eq
  rw [List.length_append,sizeS,Nat.add_comm] at e
  exact e

variable {u v w x y c d : Nat}

theorem Frame.range (h : Frame M) (hi : i ∈ S) : deg M S i = 5 ∨ deg M S i = 6 := by
  have z := h.good.lostCap hi
  rw [sizeS] at z
  have f := sumMin (T:=S.filter (M i)) (f:=deg (tr M) S) (n:=5)
    (fun j hj => h.col j (List.mem_filter.mp hj).1)
  change deg M S i * 5 ≤ lost M S S i at f
  have := h.row i hi
  omega

theorem Frame.five (h : Frame M) (hi : i ∈ low M) : deg M S i = 5 :=
  (h.range (memLow.mp hi).1).resolve_right (memLow.mp hi).2

theorem Frame.count (h : Frame M) {T : L} (sub : T ⊆ S) :
    E M T S = T.length*5 + (T.filter fun i => decide (deg M S i = 6)).length := by
  unfold E
  rw [← tot_const,← tot_ones,← tot_add]
  apply tot_congr
  intro i hi
  rcases h.range (sub hi) with e|e <;> simp [e]

theorem Frame.balance (h : Frame M) : (high M).length = (H M).length := by
  have e := Etr M S S
  rw [h.count (List.Subset.refl _),h.flip.count (List.Subset.refl _)] at e
  exact (Nat.add_left_cancel e).symm

theorem Frame.lost (h : Frame M) (i) :
    _root_.lost M S S i = deg M S i * 5 + t M i := by
  have e := h.flip.count (T:=S.filter (M i)) List.filter_sublist.subset
  rw [show t M i = ((S.filter (M i)).filter fun j => decide (deg (tr M) S j = 6)).length by
    simp only [t,deg,H,high,List.filter_filter]
    apply congrArg List.length; apply List.filter_congr; intro j _; exact Bool.and_comm _ _]
  exact e

theorem Frame.noHH (h : Frame M) (hi : i ∈ high M) (hu : u ∈ H M) : M i u = false := by
  obtain ⟨si,di⟩ := memHigh.mp hi
  have z := h.good.lostCap si
  rw [sizeS,h.lost,di] at z
  have e : ((H M).filter (M i)).length = 0 := show t M i = 0 by omega
  cases m : M i u with
  | false => rfl
  | true =>
    have mem := List.mem_filter.mpr ⟨hu,m⟩
    rw [List.length_eq_zero_iff.mp e] at mem
    contradiction

theorem Frame.onLow (h : Frame M) (hu : u ∈ H M) (hi : i ∈ line M u) : i ∈ low M := by
  obtain ⟨si,hit⟩ := memLine.mp hi
  exact memLow.mpr ⟨si,fun e => by rw [h.noHH (memHigh.mpr ⟨si,e⟩) hu] at hit; contradiction⟩

theorem Frame.grid (h : Frame M) :
    Good M (low M) (H M) 7 7 ∧ E M (low M) (H M) = (H M).length * 6 := by
  refine ⟨h.good.restrict List.filter_sublist List.filter_sublist,?_⟩
  rw [← Etr]
  unfold E
  rw [← tot_const]
  apply tot_congr
  intro u hu
  apply Nat.le_antisymm
  · exact Nat.le_trans (degMono (ndS.sublist List.filter_sublist) List.filter_sublist.subset _ _)
      (Nat.le_of_eq (memHigh.mp hu).2)
  · rw [← lineSix hu]
    apply (ndLine M u).length_le_of_subset
    intro i hi
    exact List.mem_filter.mpr ⟨h.onLow hu hi,(memLine.mp hi).2⟩

theorem Frame.atMostFive (h : Frame M) : (H M).length ≤ 5 := by
  have k := h.balance
  have small : (H M).length ≤ 6 := by
    by_cases big : 7 ≤ (H M).length
    · exact False.elim (h.good.blue ((high M).take 7) ((H M).take 7)
        ((ndH (tr M)).sublist (List.take_sublist _ _)) ((ndH M).sublist (List.take_sublist _ _))
        (by simp [k,Nat.min_eq_left big]) (by simp [Nat.min_eq_left big])
        ((List.take_subset _ _).trans List.filter_sublist.subset)
        ((List.take_subset _ _).trans List.filter_sublist.subset)
        (fun _ hi _ hj => h.noHH (List.take_subset _ _ hi) (List.take_subset _ _ hj)))
    · omega
  have cap := h.grid.1.pairCap 1
  rw [h.grid.2] at cap
  have e := totalLH M
  by_cases eq : (H M).length = 6
  · rw [eq] at cap; omega
  · omega

theorem Frame.tight (h : Frame M) (k : (H M).length = 5) (hi : i ∈ low M) :
    t M i = 1 ∨ t M i = 2 := by
  have r := totalLH M
  rw [h.balance,k] at r
  have g := h.grid.1
  have e := h.grid.2
  rw [k] at e
  have z := tot_le (s:=H M) (f:=_root_.lost (tr M) (H M) (low M))
    (g:=fun j => deg (tr M) (low M) j + ((H M).length-1))
    (fun _ hj => g.flip.lostCap hj)
  rw [mass,tot_add,tot_const,k] at z
  change tot (low M) (fun j => t M j * t M j) ≤ E (tr M) (H M) (low M) + _ at z
  rw [Etr,e,tot_erase hi] at z
  change tot (low M) (t M) = _ at e
  rw [tot_erase hi] at e
  have l := tot_le (s:=(low M).erase i) (f:=fun j => 3*t M j)
    (g:=fun j => t M j*t M j+2) (fun j _ => sqTangent _ 1)
  rw [tot_mul,tot_add,tot_const,List.length_erase_of_mem hi] at l
  have small : t M i ≤ 5 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq k)
  have cases : t M i = 0 ∨ t M i = 1 ∨ t M i = 2 ∨ t M i = 3 ∨ t M i = 4 ∨ t M i = 5 := by omega
  rcases cases with q|q|q|q|q|q <;> rw [q] at z e ⊢ <;> omega

def ov (M : Matrix) (i : Nat) := deg M (S.filter (M i))
def misses (M : Matrix) (i : Nat) := S.filter fun j => decide (ov M i j = 0)
def Meet (M : Matrix) (i j : Nat) := ∃ u ∈ S, i ∈ line M u ∧ j ∈ line M u

theorem meetI (hu : u ∈ S) (hi : i ∈ line M u) (hj : j ∈ line M u) : Meet M i j :=
  ⟨u,hu,hi,hj⟩
theorem Meet.symm (m : Meet M i j) : Meet M j i := by
  obtain ⟨u,hu,hi,hj⟩ := m
  exact ⟨u,hu,hj,hi⟩
theorem meetPos (hi : i ∈ S) (hj : j ∈ S) : Meet M i j ↔ 0 < ov M i j := by
  constructor
  · rintro ⟨u,hu,iu,ju⟩
    have m : u ∈ (S.filter (M i)).filter (M j) := List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hu,(memLine.mp iu).2⟩,(memLine.mp ju).2⟩
    exact List.length_pos_of_mem m
  · intro p
    obtain ⟨u,hu⟩ := one (T:=(S.filter (M i)).filter (M j)) p
    simp only [List.mem_filter] at hu
    exact ⟨u,hu.1.1,memLine.mpr ⟨hi,hu.1.2⟩,memLine.mpr ⟨hj,hu.2⟩⟩

theorem missIff (hi : i ∈ S) : j ∈ misses M i ↔ j ∈ S ∧ ¬ Meet M i j := by
  simp only [misses,List.mem_filter,decide_eq_true_eq]
  exact and_congr_right fun hj => by rw [meetPos hi hj]; omega

theorem meets (hi : i ∈ S) (hj : j ∈ S) (nm : j ∉ misses M i) : Meet M i j :=
  Classical.byContradiction fun n => nm ((missIff hi).mpr ⟨hj,n⟩)

theorem Frame.missCount (h : Frame M) (hi : i ∈ S) :
    (misses M i).length + 4*deg M S i + t M i = 24 := by
  let p := fun j => decide (ov M i j = 0)
  have self : ov M i i = deg M S i := by simp [ov,deg,List.filter_filter]
  have m := h.row i hi
  have z := tot_congr (s:=S.erase i)
    (f:=fun j => ov M i j + if p j then 1 else 0) (g:=fun _ => 1) (by
      intro j hj
      have ne : i ≠ j := by intro e; subst j; exact ndS.not_mem_erase hj
      have le : ov M i j ≤ 1 := ovCap h.good hi (List.erase_subset hj) ne
      by_cases q : ov M i j = 0 <;> simp [p,q] <;> omega)
  rw [tot_add,tot_const,List.length_erase_of_mem hi,sizeS] at z
  have eq := tot_erase hi (fun j => if p j then 1 else 0)
  rw [tot_ones,ite_eq_right (by simp [p,self]; omega)] at eq
  change (misses M i).length = _ at eq
  have e := lossEq (M:=M) (C:=S) hi
  rw [h.lost] at e
  change _ = _ + tot _ (ov M i) at e
  omega

theorem Frame.lowMiss (h : Frame M) (hi : i ∈ low M) :
    (misses M i).length + t M i = 4 := by
  have z := h.missCount (memLow.mp hi).1
  rw [h.five hi] at z
  omega

theorem Frame.highMeet (h : Frame M) (hi : i ∈ high M) (hj : j ∈ S) : Meet M i j := by
  obtain ⟨si,di⟩ := memHigh.mp hi
  apply meets si hj
  have z := h.missCount si
  rw [di] at z
  rw [List.length_eq_zero_iff.mp (show (misses M i).length = 0 by omega)]
  simp

theorem Frame.cross (h : Frame M) (hu : u ∈ H M) (hv : v ∈ S) :
    ∃ i ∈ line M u, i ∈ line M v := by
  obtain ⟨i,si,iu,iv⟩ := h.flip.highMeet hu hv
  exact ⟨i,memLine.mpr ⟨si,(memLine.mp iu).2⟩,memLine.mpr ⟨si,(memLine.mp iv).2⟩⟩

theorem Frame.unique (h : Frame M) (hu : u ∈ S) (hv : v ∈ S)
    (au : a ∈ line M u) (bu : b ∈ line M u) (ab : a ≠ b)
    (av : a ∈ line M v) (bv : b ∈ line M v) : u = v :=
  h.good.red a (memLine.mp au).1 b (memLine.mp bu).1 ab u hu v hv
    (memLine.mp au).2 (memLine.mp av).2 (memLine.mp bu).2 (memLine.mp bv).2

theorem Frame.sole (h : Frame M) (hu : u ∈ S) (hv : v ∈ S) (uv : u ≠ v)
    (au : a ∈ line M u) (av : a ∈ line M v)
    (bu : b ∈ line M u) (bv : b ∈ line M v) : a = b :=
  Classical.byContradiction fun ab => uv (h.unique hu hv au bu ab av bv)

def missedOn (M : Matrix) (i u : Nat) := (line M u).filter fun j => decide (ov M i j = 0)
theorem onIff : j ∈ missedOn M i u ↔ j ∈ line M u ∧ j ∈ misses M i := by
  simp [missedOn,misses]
  grind

-- A low row outside a high column misses exactly one row on it.
theorem Frame.matching (h : Frame M) (hi : i ∈ low M) (hu : u ∈ H M)
    (out : i ∉ line M u) : (missedOn M i u).length = 1 := by
  have si := (memLow.mp hi).1
  have su := (memHigh.mp hu).1
  have z := tot_congr (s:=line M u)
    (f:=fun j => ov M i j + if decide (ov M i j = 0) then 1 else 0) (g:=fun _ => 1) (by
      intro j hj
      have ne : i ≠ j := fun e => out (e ▸ hj)
      have le : ov M i j ≤ 1 := ovCap h.good si (memLine.mp hj).1 ne
      by_cases q : ov M i j = 0 <;> simp [q] <;> omega)
  rw [tot_add,tot_const,lineSix hu,tot_ones] at z
  change E M (line M u) (S.filter (M i)) + (missedOn M i u).length = _ at z
  rw [← Etr] at z
  have e : E (tr M) (S.filter (M i)) (line M u) = 5 := by
    unfold E
    rw [tot_congr (g:=fun _ => 1) ?_,tot_const,Nat.mul_one]
    · exact h.five hi
    intro v hv
    obtain ⟨sv,iv⟩ := List.mem_filter.mp hv
    have uv : u ≠ v := by intro e; subst v; exact out (memLine.mpr ⟨si,iv⟩)
    exact Nat.le_antisymm (ovCap h.good.flip su sv uv)
      ((meetPos su sv).mp (h.flip.highMeet hu sv))
  omega

theorem memberOne (len : T.length = 1) (hi : i ∈ T) (hj : j ∈ T) : i = j := by
  match T with
  | [x] => simp at hi hj; exact hi.trans hj.symm
  | [] | _::_::_ => simp at len

-- A quadrangle consists of two pairs on disjoint sides U and V.
-- All four cross pairs must meet. The two sides prevent triple incidence.
structure Quad (M : Matrix) (a b c d u v : Nat) : Prop where
  su : u ∈ S
  sv : v ∈ S
  la : a ∈ low M
  lb : b ∈ low M
  lc : c ∈ low M
  ld : d ∈ low M
  au : a ∈ line M u
  bu : b ∈ line M u
  cv : c ∈ line M v
  dv : d ∈ line M v
  ab : a ≠ b
  cd : c ≠ d
  av : a ∉ line M v
  bv : b ∉ line M v
  cu : c ∉ line M u
  du : d ∉ line M u
  ac : Meet M a c
  ad : Meet M a d
  bc : Meet M b c
  bd : Meet M b d

theorem Quad.nd (q : Quad M a b c d u v) : [a,b,c,d].Nodup := by
  have ac : a ≠ c := fun e => q.cu (e ▸ q.au)
  have ad : a ≠ d := fun e => q.du (e ▸ q.au)
  have bc : b ≠ c := fun e => q.cu (e ▸ q.bu)
  have bd : b ≠ d := fun e => q.du (e ▸ q.bu)
  simp [q.ab,q.cd,ac,ad,bc,bd]

theorem Quad.pairs (q : Quad M a b c d u v) :
    ∀ i ∈ [a,b,c,d], ∀ j ∈ [a,b,c,d], i ≠ j → Meet M i j := by
  have p := meetI q.su q.au q.bu
  have s := meetI q.sv q.cv q.dv
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨⟨fun f => False.elim (f rfl),fun _ => p,fun _ => q.ac,fun _ => q.ad⟩,
    ⟨fun _ => p.symm,fun f => False.elim (f rfl),fun _ => q.bc,fun _ => q.bd⟩,
    ⟨fun _ => q.ac.symm,fun _ => q.bc.symm,fun f => False.elim (f rfl),fun _ => s⟩,
    ⟨fun _ => q.ad.symm,fun _ => q.bd.symm,fun _ => s.symm,fun f => False.elim (f rfl)⟩⟩

theorem Quad.cap (q : Quad M a b c d u v) (h : Frame M) (hj : j ∈ S) :
    deg (tr M) [a,b,c,d] j ≤ 2 := by
  have sa := (memLow.mp q.la).1
  have sb := (memLow.mp q.lb).1
  have sc := (memLow.mp q.lc).1
  have sd := (memLow.mp q.ld).1
  have left : M a j → M b j → M c j = false ∧ M d j = false := by
    intro x y
    have e := h.unique q.su hj q.au q.bu q.ab (memLine.mpr ⟨sa,x⟩) (memLine.mpr ⟨sb,y⟩)
    subst j
    simpa [sc,sd] using And.intro q.cu q.du
  have right : M c j → M d j → M a j = false ∧ M b j = false := by
    intro x y
    have e := h.unique q.sv hj q.cv q.dv q.cd (memLine.mpr ⟨sc,x⟩) (memLine.mpr ⟨sd,y⟩)
    subst j
    simpa [sa,sb] using And.intro q.av q.bv
  cases ha : M a j <;> cases hb : M b j <;> cases hc : M c j <;> cases hd : M d j <;>
    simp [deg,tr,ha,hb,hc,hd] at left right ⊢

-- The squared column degrees sum to at least 32, since each of
-- four rows contributes five incidences and three pair meetings.
theorem forbidden (h : Frame M) (q : Quad M a b c d u v)
    (cover : ∀ j ∈ H M, a ∈ line M j ∨ b ∈ line M j ∨ c ∈ line M j ∨ d ∈ line M j) :
    False := by
  let T : L := [a,b,c,d]
  have nt : T.Nodup := q.nd
  have lt : T.length = 4 := rfl
  have ls : T ⊆ low M := by simp only [T,List.cons_subset,q.la,q.lb,q.lc,q.ld,List.nil_subset,and_self]
  have sub : T ⊆ S := ls.trans List.filter_sublist.subset
  have z : E M T S = 20 := by
    unfold E
    rw [tot_congr (g:=fun _ => 5) (fun _ hi => h.five (ls hi)),tot_const,lt]
  have l : T.length*8 ≤ tot T (_root_.lost M T S) := by
    apply sumMin
    intro i hi
    rw [lossEq hi,h.five (ls hi)]
    have e := sumMin (T:=T.erase i) (n:=1) (f:=ov M i) (by
      intro j hj
      have jt := List.erase_subset hj
      have ne : i ≠ j := by intro e; subst j; exact nt.not_mem_erase hj
      exact (meetPos (sub hi) (sub jt)).mp (q.pairs i hi j jt ne))
    rw [List.length_erase_of_mem hi,lt] at e
    exact Nat.add_le_add_left e 5
  rw [lt,mass] at l
  obtain ⟨X,Y,g,lx,subX,sy,my,_⟩ := dropMany h.good nt sub (by omega)
  let f := deg (tr M) T
  have touch : ∀ j ∈ S, j ∈ Y ↔ f j = 0 := by
    intro j hj
    rw [my j hj]
    simp [f,deg,tr,List.filter_eq_nil_iff]
  have e := tot_congr (s:=S)
    (f:=fun j => f j*f j + 2) (g:=fun j => 3*f j + 2*(if decide (f j = 0) then 1 else 0)) (by
      intro j hj
      have le : f j ≤ 2 := q.cap h hj
      have cases : f j = 0 ∨ f j = 1 ∨ f j = 2 := by omega
      rcases cases with e|e|e <;> simp [e])
  rw [tot_add,tot_const,sizeS,tot_add,tot_mul,tot_mul,tot_ones] at e
  have ef : tot S f = 20 := (Etr M T S).trans z
  have le := (ndS.sublist (List.filter_sublist (p:=fun j => decide (f j = 0)))).length_le_of_subset
    (l₂:=Y) (fun j hj => (touch j (List.mem_filter.mp hj).1).mpr
      (of_decide_eq_true (List.mem_filter.mp hj).2))
  change 4*8 ≤ tot S (fun j => f j*f j) at l
  have ly : 11 ≤ Y.length := by omega
  rw [lt,sizeS] at lx
  rw [lt] at g
  have bot := cost2111 _ _ _ lx (show (Y.take 11).length = 11 by simp [Nat.min_eq_left ly])
    (g.restrict (List.Sublist.refl _) (List.take_sublist _ _))
  have top : E (tr M) (Y.take 11) X ≤ (Y.take 11).length*5 := by
    apply sumMax
    intro j hj
    have jy := List.take_subset 11 Y hj
    have js := sy.subset jy
    have nl : j ∉ H M := by
      intro hu
      have m := (my j js).mp jy
      have na : ∀ i ∈ T, i ∉ line M j := fun i hi hi' => by
        have := (memLine.mp hi').2
        exact Bool.false_ne_true ((m i hi).symm.trans this)
      rcases cover j hu with w|w|w|w <;> exact na _ (by simp [T]) w
    have dj := h.flip.five (i:=j) (memLow.mpr ⟨js,fun d => nl (memHigh.mpr ⟨js,d⟩)⟩)
    exact Nat.le_trans (degMono g.rows subX _ _) (Nat.le_of_eq dj)
  rw [Etr,List.length_take,Nat.min_eq_left ly] at top
  omega

theorem er {i j : Nat} (nd : T.Nodup) : j ∈ T.erase i ↔ j ∈ T ∧ j ≠ i :=
  ⟨fun h => ⟨List.erase_subset h,fun e => nd.not_mem_erase (e ▸ h)⟩,
    fun h => (List.mem_erase_of_ne h.2).mpr h.1⟩

theorem Frame.lineBound (h : Frame M) (lc : c ∈ low M) (su : u ∈ S) (sv : v ∈ S)
    (cu : c ∈ line M u) (cv : c ∈ line M v) (uv : u ≠ v) :
    (line M u).length + (line M v).length + (misses M c).length ≤ 14 := by
  let T := S.filter (M c)
  have nd : T.Nodup := ndS.sublist List.filter_sublist
  have tu : u ∈ T := List.mem_filter.mpr ⟨su,(memLine.mp cu).2⟩
  have tv : v ∈ T.erase u := (er nd).mpr ⟨List.mem_filter.mpr ⟨sv,(memLine.mp cv).2⟩,Ne.symm uv⟩
  have z := h.lost c
  rw [h.five lc] at z
  change tot T (deg (tr M) S) = _ at z
  rw [tot_erase tu,tot_erase tv] at z
  have l := sumMin (T:=(T.erase u).erase v) (n:=5) (f:=deg (tr M) S)
    (fun j hj => h.col _ (List.mem_filter.mp (List.erase_subset (List.erase_subset hj))).1)
  rw [List.length_erase_of_mem tv,List.length_erase_of_mem tu,show T.length = 5 from h.five lc] at l
  have := h.lowMiss lc
  change deg (tr M) S u + deg (tr M) S v + _ ≤ _
  omega

theorem Frame.coverCount (h : Frame M) (su : u ∈ S) (au : a ∈ line M u) (bu : b ∈ line M u)
    (cover : ∀ j ∈ H M, a ∈ line M j ∨ b ∈ line M j) :
    (H M).length + (line M u).length ≤ t M a + t M b + 5 := by
  let e := fun j => if j == u then 1 else 0
  have z := tot_le (s:=H M) (f:=fun j => 1 + e j)
    (g:=fun j => (if M a j then 1 else 0) + (if M b j then 1 else 0)) (by
      intro j hj
      by_cases eq : j = u
      · subst j; simp [e,(memLine.mp au).2,(memLine.mp bu).2]
      · rcases cover j hj with f|f <;> simp [e,eq,(memLine.mp f).2])
  rw [tot_add,tot_const,Nat.mul_one,tot_add,tot_ones _ (M a),tot_ones _ (M b)] at z
  change _ ≤ t M a + t M b at z
  by_cases hu : u ∈ H M
  · rw [tot_erase hu,show e u = 1 by simp [e]] at z
    rw [lineSix hu]; omega
  · have l : (line M u).length = 5 := h.flip.five (memLow.mpr
      ⟨su,fun d => hu (memHigh.mpr ⟨su,d⟩)⟩)
    rw [l]; omega

-- When the first pair already covers H, there are at least twelve
-- common low neighbors outside its line. For any one, at most eleven
-- candidates fail to meet it or lie on one of its two joining lines.
theorem pairCover (h : Frame M) (su : u ∈ S) (la : a ∈ low M) (lb : b ∈ low M)
    (au : a ∈ line M u) (bu : b ∈ line M u) (ab : a ≠ b)
    (cover : ∀ j ∈ H M, a ∈ line M j ∨ b ∈ line M j) : False := by
  let A := diff (low M) (line M u)
  let B := diff A (misses M a)
  let P := diff B (misses M b)
  have nl : (low M).Nodup := ndS.sublist List.filter_sublist
  have na : A.Nodup := diffNd nl _
  have nb : B.Nodup := diffNd na _
  have np : P.Nodup := diffNd nb _
  have size : 12 ≤ P.length := by
    have z := h.coverCount su au bu cover
    have l := totalLH M
    rw [h.balance] at l
    have := h.lowMiss la
    have := h.lowMiss lb
    have e1 : (low M).length ≤ A.length + (line M u).length := diffSize nl _
    have e2 : A.length ≤ B.length + (misses M a).length := diffSize na _
    have e3 : B.length ≤ P.length + (misses M b).length := diffSize nb _
    omega
  have good : ∀ i ∈ P, i ∈ low M ∧ i ∉ line M u ∧ Meet M a i ∧ Meet M b i := by
    intro i hi
    simp only [P,B,A,memDiff] at hi
    have si := (memLow.mp hi.1.1.1).1
    exact ⟨hi.1.1.1,hi.1.1.2,meets (memLow.mp la).1 si hi.1.2,meets (memLow.mp lb).1 si hi.2⟩
  obtain ⟨c,hc⟩ := one (T:=P) (by omega)
  obtain ⟨lc,cu,ac,bc⟩ := good c hc
  obtain ⟨p,sp,ap,cp⟩ := ac
  obtain ⟨r,sr,br,cr⟩ := bc
  have pr : p ≠ r := by
    intro e; subst r
    exact cu ((h.unique sp su ap br ab au bu) ▸ cp)
  have ca : c ≠ a := fun e => cu (e ▸ au)
  have cb : c ≠ b := fun e => cu (e ▸ bu)
  let X := (line M p).erase a
  let Y := ((line M r).erase b).erase c
  have crc := (er (ndLine M r)).mpr ⟨cr,cb⟩
  have lx : X.length = (line M p).length-1 := List.length_erase_of_mem ap
  have ly : Y.length = (line M r).length-1-1 := by
    unfold Y; rw [List.length_erase_of_mem crc,List.length_erase_of_mem br]
  have bound := h.lineBound lc sp sr cp cr pr
  have l1 : 5 ≤ (line M p).length := h.col p sp
  have l2 : 5 ≤ (line M r).length := h.col r sr
  have e1 := diffSize np X
  have e2 := diffSize (diffNd np X) Y
  have e3 := diffSize (diffNd (diffNd np X) Y) (misses M c)
  obtain ⟨d,hd⟩ := one (T:=diff (diff (diff P X) Y) (misses M c)) (by omega)
  simp only [memDiff] at hd
  obtain ⟨ld,du,ad,bd⟩ := good d hd.1.1.1
  have da : d ≠ a := fun e => du (e ▸ au)
  have db : d ≠ b := fun e => du (e ▸ bu)
  have dp : d ∉ line M p := fun f => hd.1.1.2 ((er (ndLine M p)).mpr ⟨f,da⟩)
  have cd : c ≠ d := fun e => dp (e ▸ cp)
  have dr : d ∉ line M r := fun f => hd.1.2 ((er ((ndLine M r).erase b)).mpr
    ⟨(er (ndLine M r)).mpr ⟨f,db⟩,Ne.symm cd⟩)
  obtain ⟨v,sv,cv,dv⟩ := meets (memLow.mp lc).1 (memLow.mp ld).1 hd.2
  have av : a ∉ line M v := fun f => dp ((h.unique sv sp cv f ca cp ap) ▸ dv)
  have bv : b ∉ line M v := fun f => dr ((h.unique sv sr cv f cb cr br) ▸ dv)
  exact forbidden h (a:=a) (b:=b) (c:=c) (d:=d) (u:=u) (v:=v)
    ⟨su,sv,la,lb,lc,ld,au,bu,cv,dv,ab,cd,av,bv,cu,du,meetI sp ap cp,ad,meetI sr br cr,bd⟩
    (fun j hj => (cover j hj).elim Or.inl (fun z => Or.inr (Or.inl z)))

-- Delete the unique intersection with U, the one miss of each
-- endpoint, and optionally a previously chosen row.
theorem otherOn (h : Frame M) (hu : u ∈ H M) (hv : v ∈ H M)
    (au : a ∈ line M u) (bu : b ∈ line M u) (av : a ∉ line M v) (bv : b ∉ line M v)
    (c : Nat) : ∃ d ∈ line M v, d ∉ line M u ∧ Meet M a d ∧ Meet M b d ∧ c ≠ d := by
  have su := (memHigh.mp hu).1
  have sv := (memHigh.mp hv).1
  have uv : u ≠ v := fun e => av (e ▸ au)
  obtain ⟨x,xu,xv⟩ := h.cross hu sv
  let P := (line M v).erase x
  let A := diff P (missedOn M a v)
  let B := diff A (missedOn M b v)
  have np : P.Nodup := (ndLine M v).erase _
  have na : A.Nodup := diffNd np _
  have nb : B.Nodup := diffNd na _
  have lp : P.length = 5 := by unfold P; rw [List.length_erase_of_mem xv,lineSix hv]
  have e1 : P.length ≤ A.length + (missedOn M a v).length := diffSize np _
  have e2 : A.length ≤ B.length + (missedOn M b v).length := diffSize na _
  have e3 := diffSize nb [c]
  rw [h.matching (h.onLow hu au) hv av] at e1
  rw [h.matching (h.onLow hu bu) hv bv] at e2
  obtain ⟨d,hd⟩ := one (T:=diff B [c]) (by simp only [List.length_cons,List.length_nil] at e3; omega)
  simp only [B,A,P,memDiff,er (ndLine M v),List.mem_singleton] at hd
  obtain ⟨⟨⟨⟨dv,dx⟩,da⟩,db⟩,dc⟩ := hd
  have sd := (memLine.mp dv).1
  exact ⟨d,dv,fun du => dx (h.sole su sv uv du dv xu xv),
    meets (memLine.mp au).1 sd (fun m => da (onIff.mpr ⟨dv,m⟩)),
    meets (memLine.mp bu).1 sd (fun m => db (onIff.mpr ⟨dv,m⟩)),Ne.symm dc⟩

theorem completeOn (h : Frame M) (hu : u ∈ H M) (hv : v ∈ H M)
    (au : a ∈ line M u) (bu : b ∈ line M u) (ab : a ≠ b)
    (av : a ∉ line M v) (bv : b ∉ line M v)
    (cv : c ∈ line M v) (cu : c ∉ line M u) (ac : Meet M a c) (bc : Meet M b c)
    (cover : ∀ j ∈ H M, a ∈ line M j ∨ b ∈ line M j ∨ c ∈ line M j) : False := by
  obtain ⟨d,dv,du,ad,bd,cd⟩ := otherOn h hu hv au bu av bv c
  apply forbidden h (a:=a) (b:=b) (c:=c) (d:=d) (u:=u) (v:=v)
    ⟨(memHigh.mp hu).1,(memHigh.mp hv).1,h.onLow hu au,h.onLow hu bu,h.onLow hv cv,
      h.onLow hv dv,au,bu,cv,dv,ab,cd,av,bv,cu,du,ac,ad,bc,bd⟩
  intro j hj
  rcases cover j hj with f|f|f
  · exact Or.inl f
  · exact Or.inr (Or.inl f)
  · exact Or.inr (Or.inr (Or.inl f))

theorem almostCover (h : Frame M) (hu : u ∈ H M) (hv : v ∈ H M)
    (au : a ∈ line M u) (bu : b ∈ line M u) (ab : a ≠ b)
    (cover : ∀ j ∈ H M, a ∈ line M j ∨ b ∈ line M j ∨ j = v) : False := by
  by_cases hit : a ∈ line M v ∨ b ∈ line M v
  · exact pairCover h (memHigh.mp hu).1 (h.onLow hu au) (h.onLow hu bu) au bu ab
      (fun j hj => by rcases cover j hj with f|f|rfl; exact Or.inl f; exact Or.inr f; exact hit)
  · have av : a ∉ line M v := fun f => hit (Or.inl f)
    have bv : b ∉ line M v := fun f => hit (Or.inr f)
    obtain ⟨c,cv,cu,ac,bc,_⟩ := otherOn h hu hv au bu av bv 0
    exact completeOn h hu hv au bu ab av bv cv cu ac bc
      (fun j hj => by rcases cover j hj with f|f|rfl
                      · exact Or.inl f
                      · exact Or.inr (Or.inl f)
                      · exact Or.inr (Or.inr cv))

theorem zeroCase (h : Frame M) (k : (H M).length = 0) : False := by
  have l := h.balance
  rw [k] at l
  have all : ∀ i ∈ S, i ∈ low M := by
    intro i hi
    apply memLow.mpr
    refine ⟨hi,fun d => ?_⟩
    have m : i ∈ high M := memHigh.mpr ⟨hi,d⟩
    rw [List.length_eq_zero_iff.mp l] at m
    exact List.not_mem_nil m
  obtain ⟨u,su⟩ := one (T:=S) (by rw [sizeS]; decide)
  have z : 5 ≤ (line M u).length := h.col u su
  obtain ⟨a,au,b,bu,ab⟩ := two (ndLine M u) (by omega)
  apply pairCover h su (all _ (memLine.mp au).1) (all _ (memLine.mp bu).1) au bu ab
  rw [List.length_eq_zero_iff.mp k]
  simp

theorem fourNames (p : 1 ≤ T.length) (l : T.length ≤ 4) :
    ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, ∃ x ∈ T, ∀ j ∈ T, j = u ∨ j = v ∨ j = w ∨ j = x := by
  match T with
  | [] => simp at p
  | [u] => exact ⟨u,by simp,u,by simp,u,by simp,u,by simp,by simp⟩
  | [u,v] => exact ⟨u,by simp,v,by simp,v,by simp,v,by simp,by simp⟩
  | [u,v,w] => exact ⟨u,by simp,v,by simp,w,by simp,w,by simp,by simp⟩
  | [u,v,w,x] => exact ⟨u,by simp,v,by simp,w,by simp,x,by simp,by simp⟩
  | _::_::_::_::_::_ => simp at l

-- This includes concurrent high columns. If the two intersections
-- coincide, the second endpoint can be any other row on the line.
theorem oneToFour (h : Frame M) (p : 1 ≤ (H M).length) (l : (H M).length ≤ 4) : False := by
  obtain ⟨u,hu,v,hv,w,hw,x,hx,all⟩ := fourNames p l
  obtain ⟨a,au,aw⟩ := h.cross hu (memHigh.mp hw).1
  obtain ⟨b,bu,bx⟩ := h.cross hu (memHigh.mp hx).1
  by_cases ab : a = b
  · subst b
    obtain ⟨d,hd⟩ := one (T:=(line M u).erase a)
      (by rw [List.length_erase_of_mem au,lineSix hu]; decide)
    obtain ⟨du,da⟩ := (er (ndLine M u)).mp hd
    apply almostCover h hu hv au du (Ne.symm da)
    intro j hj
    rcases all j hj with rfl|rfl|rfl|rfl
    · exact Or.inl au
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl aw
    · exact Or.inl bx
  · apply almostCover h hu hv au bu ab
    intro j hj
    rcases all j hj with rfl|rfl|rfl|rfl
    · exact Or.inl au
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl aw
    · exact Or.inr (Or.inl bx)

theorem Frame.double (h : Frame M) (k : (H M).length = 5)
    (hu : u ∈ H M) (hv : v ∈ H M) (uv : u ≠ v)
    (au : a ∈ line M u) (av : a ∈ line M v) :
    t M a = 2 ∧ ∀ j ∈ H M, j ≠ u → j ≠ v → a ∉ line M j := by
  have tu : u ∈ (H M).filter (M a) := List.mem_filter.mpr ⟨hu,(memLine.mp au).2⟩
  have tv : v ∈ (H M).filter (M a) := List.mem_filter.mpr ⟨hv,(memLine.mp av).2⟩
  have l : 2 ≤ t M a := by
    have nd : [u,v].Nodup := by simp [uv]
    exact nd.length_le_of_subset (by simp only [List.cons_subset,tu,tv,List.nil_subset,and_self])
  have e := h.tight k (h.onLow hu au)
  refine ⟨by omega,?_⟩
  intro j hj ju jv aj
  have tj : j ∈ (H M).filter (M a) := List.mem_filter.mpr ⟨hj,(memLine.mp aj).2⟩
  have nd : [j,u,v].Nodup := by simp [uv,ju,jv]
  have z : 3 ≤ t M a := nd.length_le_of_subset
    (by simp only [List.cons_subset,tj,tu,tv,List.nil_subset,and_self])
  omega

-- Count missed incidences by columns. Each column not through c
-- contributes one, and a column through c contributes zero.
theorem Frame.missedMass (h : Frame M) (lc : c ∈ low M) :
    E M (misses M c) (H M) + t M c = (H M).length := by
  rw [← Etr]
  have z := tot_congr (s:=H M)
    (f:=fun j => deg (tr M) (misses M c) j + if M c j then 1 else 0)
    (g:=fun _ => 1) (by
      intro j hj
      have e : deg (tr M) (misses M c) j = (missedOn M c j).length := by
        simp only [deg,misses,missedOn,line,List.filter_filter]
        apply congrArg List.length; apply List.filter_congr; intro i _; exact Bool.and_comm _ _
      rw [e]
      have sc := (memLow.mp lc).1
      by_cases cj : c ∈ line M j
      · have zero : (missedOn M c j).length = 0 := by
          by_cases p : 1 ≤ (missedOn M c j).length
          · obtain ⟨r,hr⟩ := one p
            obtain ⟨rj,m⟩ := onIff.mp hr
            exact False.elim (((missIff sc).mp m).2 (meetI (memHigh.mp hj).1 cj rj))
          · omega
        simp [zero,(memLine.mp cj).2]
      · have f : M c j ≠ true := fun eq => cj (memLine.mpr ⟨sc,eq⟩)
        simp [h.matching lc hj cj,f])
  rw [tot_add,tot_ones,tot_const,Nat.mul_one] at z
  exact z

theorem eitherMeets (h : Frame M) (k : (H M).length = 5) (lc : c ∈ low M) (tc : t M c = 2)
    (sa : a ∈ S) (sb : b ∈ S) (ta : t M a = 2) (tb : t M b = 2) (ab : a ≠ b) :
    Meet M a c ∨ Meet M b c := by
  by_cases ac : Meet M a c
  · exact Or.inl ac
  by_cases bc : Meet M b c
  · exact Or.inr bc
  have sc := (memLow.mp lc).1
  have ma := (missIff (M:=M) sc).mpr ⟨sa,fun m => ac m.symm⟩
  have mb := (missIff (M:=M) sc).mpr ⟨sb,fun m => bc m.symm⟩
  have mb' := (List.mem_erase_of_ne (Ne.symm ab)).mpr mb
  have z := h.missedMass lc
  rw [edgeSplit ma,edgeSplit mb'] at z
  change t M a + (t M b + _) + _ = _ at z
  omega

theorem fiveCase (h : Frame M) (k : (H M).length = 5) : False := by
  obtain ⟨u,v,w,x,y,names⟩ : ∃ u v w x y, H M = [u,v,w,x,y] := by
    match e : H M with
    | [u,v,w,x,y] => exact ⟨u,v,w,x,y,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ =>
      rw [e] at k; simp at k
  have nd := ndH M
  rw [names] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨uv,uw,ux,uy⟩,⟨vw,vx,vy⟩,⟨wx,wy⟩,xy⟩ := nd
  have hu : u ∈ H M := by simp [names]
  have hv : v ∈ H M := by simp [names]
  have hw : w ∈ H M := by simp [names]
  have hx : x ∈ H M := by simp [names]
  have hy : y ∈ H M := by simp [names]
  obtain ⟨c,cx,cy⟩ := h.cross hx (memHigh.mp hy).1
  obtain ⟨a,au,av⟩ := h.cross hu (memHigh.mp hv).1
  obtain ⟨b,bu,bw⟩ := h.cross hu (memHigh.mp hw).1
  obtain ⟨d,dv,dw⟩ := h.cross hv (memHigh.mp hw).1
  obtain ⟨tc,nc⟩ := h.double k hx hy xy cx cy
  obtain ⟨ta,na⟩ := h.double k hu hv uv au av
  obtain ⟨tb,nb⟩ := h.double k hu hw uw bu bw
  obtain ⟨td,nd⟩ := h.double k hv hw vw dv dw
  have ab : a ≠ b := fun e => na w hw (Ne.symm uw) (Ne.symm vw) (e ▸ bw)
  have ad : a ≠ d := fun e => na w hw (Ne.symm uw) (Ne.symm vw) (e ▸ dw)
  have bd : b ≠ d := fun e => nb v hv (Ne.symm uv) vw (e ▸ dv)
  have ax := na x hx (Ne.symm ux) (Ne.symm vx)
  have bx := nb x hx (Ne.symm ux) (Ne.symm wx)
  have dx := nd x hx (Ne.symm vx) (Ne.symm wx)
  have lc := h.onLow hx cx
  have sa := (memLine.mp au).1
  have sb := (memLine.mp bu).1
  have sd := (memLine.mp dv).1
  have p := eitherMeets h k lc tc sa sb ta tb ab
  have q := eitherMeets h k lc tc sa sd ta td ad
  have r := eitherMeets h k lc tc sb sd tb td bd
  by_cases ac : Meet M a c
  · by_cases bc : Meet M b c
    · apply completeOn h hu hx au bu ab ax bx cx (nc u hu ux uy) ac bc
      rw [names]
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨Or.inl au,Or.inl av,Or.inr (Or.inl bw),Or.inr (Or.inr cx),Or.inr (Or.inr cy)⟩
    · apply completeOn h hv hx av dv ad ax dx cx (nc v hv vx vy) ac (r.resolve_left bc)
      rw [names]
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨Or.inl au,Or.inl av,Or.inr (Or.inl dw),Or.inr (Or.inr cx),Or.inr (Or.inr cy)⟩
  · apply completeOn h hw hx bw dw bd bx dx cx (nc w hw wx wy) (p.resolve_left ac) (q.resolve_left ac)
    rw [names]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨Or.inl bu,Or.inr (Or.inl dv),Or.inl bw,Or.inr (Or.inr cx),Or.inr (Or.inr cy)⟩

theorem asGood (h : IsValidMatrix 25 25 7 7 M) : Good M S S 7 7 := by
  refine ⟨ndS,ndS,?_,?_⟩
  · intro i hi k hk ne j hj l hl x y z w
    apply Classical.byContradiction
    intro nj
    apply h.1
    refine ⟨[i,k],[j,l],⟨by simp [ne],rfl,?_⟩,⟨by simp [nj],rfl,?_⟩,?_⟩
    · exact List.cons_subset.mpr ⟨hi,List.cons_subset.mpr ⟨hk,List.nil_subset _⟩⟩
    · exact List.cons_subset.mpr ⟨hj,List.cons_subset.mpr ⟨hl,List.nil_subset _⟩⟩
    · simp [x,y,z,w]
  · exact fun r c nr nc lr lc sr sc blue => h.2 ⟨r,c,⟨nr,lr,sr⟩,⟨nc,lc,sc⟩,blue⟩

end BR27

theorem br_2_7_le_25_of_rect (h2421 : ∀ M, ¬ IsValidMatrix 24 21 6 7 M) :
    BipartiteRamseyLe 7 25 := by
  refine ⟨by decide,?_⟩
  intro M h
  have g := BR27.asGood h
  have f : BR27.Frame M := ⟨g,fun _ hi => BR27.minFive h2421 g hi,
    fun _ hi => BR27.minFive h2421 g.flip hi⟩
  have cap := f.atMostFive
  by_cases k : (BR27.H M).length = 5
  · exact BR27.fiveCase f k
  by_cases z : (BR27.H M).length = 0
  · exact BR27.zeroCase f z
  exact BR27.oneToFour f (by omega) (by omega)

#print axioms br_2_7_le_25_of_rect
