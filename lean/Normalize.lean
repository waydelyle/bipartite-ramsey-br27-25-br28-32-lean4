module

public import Biplane
public import Coverage

@[expose] public section

set_option maxHeartbeats 2000000

namespace Normalize

def pairs15 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),
   (1,2),(1,3),(1,4),(1,5),
   (2,3),(2,4),(2,5),
   (3,4),(3,5),
   (4,5)]

theorem roots16_len : roots16.length = 6 := by decide
theorem pairs15_len : pairs15.length = 15 := by decide

theorem pairs15_bounds :
    ∀ p ∈ pairs15, p.1 < p.2 ∧ p.2 < 6 := by decide

theorem pairs15_nodup : pairs15.Nodup := by decide

theorem roots16_spec :
    (List.range 6).all (fun a =>
      decide ((roots16[a]?.getD 0) < 2^16) &&
      (roots16[a]?.getD 0).testBit 15 &&
      (List.range 15).all (fun j =>
        let p := pairs15[j]?.getD (0,0)
        (roots16[a]?.getD 0).testBit j == (p.1 == a || p.2 == a))) = true := by
  decide +kernel

theorem two_pair_check :
    (List.range 16).all (fun a =>
      (List.range 16).all (fun b =>
        !decide (a < b) || Quot.two ((1 <<< a) ^^^ (1 <<< b)))) = true := by
  decide +kernel

theorem pool70_nodup : pool70.Nodup := by decide +kernel

theorem candidates_nodup : Quot.candidates.Nodup := by
  rw [Quot.checkPool]
  exact pool70_nodup

theorem two_xor_pow {a b : Nat} (ha : a < 16) (hb : b < 16) (hab : a < b) :
    Quot.two ((1 <<< a) ^^^ (1 <<< b)) = true := by
  have h1 := List.all_eq_true.mp two_pair_check a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  simpa [hab] using h2

-- General list helpers

theorem nodup_getElem_inj {α : Type} {l : List α} (nd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨nx, nd'⟩ := List.nodup_cons.mp nd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (nx (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (nx (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      | succ j =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih nd' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (nd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨na, nd'⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) nd'⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    have := hinj y (List.mem_cons_of_mem _ hy) a (by simp) heq
    exact na (this ▸ hy)

theorem perm_of_nodup_subset_len {α : Type} {l₁ l₂ : List α}
    (nd₁ : l₁.Nodup) (nd₂ : l₂.Nodup) (sub : l₁ ⊆ l₂) (len : l₁.length = l₂.length) :
    l₁.Perm l₂ := by
  apply (List.perm_ext_iff_of_nodup nd₁ nd₂).mpr
  intro x
  constructor
  · exact fun hx => sub hx
  · intro hx
    by_cases h : x ∈ l₁
    · exact h
    · have hnd : (x :: l₁).Nodup := List.nodup_cons.mpr ⟨h, nd₁⟩
      have hsub : (x :: l₁) ⊆ l₂ := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact sub hy
      have hle := hnd.length_le_of_subset hsub
      simp at hle
      omega

theorem filter_getElem_len (l : List Nat) (p : Nat → Bool) :
    ((List.range l.length).filter (fun j => p (l[j]?.getD 0))).length = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    have hmap : ((List.range xs.length).map Nat.succ).filter (fun j => p ((a :: xs)[j]?.getD 0)) =
        ((List.range xs.length).filter (fun j => p (xs[j]?.getD 0))).map Nat.succ := by
      rw [List.filter_map]
      simp [Function.comp_def]
    rw [hmap]
    by_cases hp : p a = true
    · simp [hp, ih]
    · simp [hp, ih]

theorem overlap_eq_filter_and (N : Matrix) (s : L) (i k : Nat) :
    overlap N s i k = (s.filter (fun j => N i j && N k j)).length := by
  unfold overlap deg
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j _
  exact Bool.and_comm _ _

theorem overlap_perm (N : Matrix) {s t : L} (hp : s.Perm t) (i k : Nat) :
    overlap N s i k = overlap N t i k := by
  rw [overlap_eq_filter_and, overlap_eq_filter_and]
  exact (hp.filter _).length_eq

theorem deg_perm (N : Matrix) {s t : L} (hp : s.Perm t) (i : Nat) :
    deg N s i = deg N t i :=
  (hp.filter _).length_eq

-- Bitmask construction and popcount

def rowMaskAux (N : Matrix) (cols : List Nat) (r : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rowMaskAux N cols r k ||| (if N r (cols[k]?.getD 0) then (1 <<< k) else 0)

theorem one_shiftLeft_eq_pow (k : Nat) : (1 <<< k) = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem testBit_one_shiftLeft (k j : Nat) :
    (1 <<< k).testBit j = decide (k = j) := by
  rw [one_shiftLeft_eq_pow, Nat.testBit_two_pow]

theorem rowMaskAux_testBit (N : Matrix) (cols : List Nat) (r k j : Nat) :
    (rowMaskAux N cols r k).testBit j = (decide (j < k) && N r (cols[j]?.getD 0)) := by
  induction k with
  | zero => simp [rowMaskAux]
  | succ k ih =>
    rw [rowMaskAux, Nat.testBit_or, ih]
    by_cases h : j = k
    · subst h
      cases hb : N r (cols[j]?.getD 0)
      · simp
      · simp
    · have h1 : (if N r (cols[k]?.getD 0) then (1 <<< k) else 0).testBit j = false := by
        split
        · rw [testBit_one_shiftLeft]; exact decide_eq_false (Ne.symm h)
        · exact Nat.zero_testBit j
      rw [h1, Bool.or_false]
      have hlt : decide (j < k) = decide (j < k + 1) := by
        by_cases hj : j < k
        · simp [hj, Nat.lt_succ_of_lt hj]
        · have : ¬ j < k + 1 := by omega
          simp [hj, this]
      rw [hlt]

theorem lt_two_pow_of_testBit {x n : Nat} (h : ∀ j, n ≤ j → x.testBit j = false) :
    x < 2 ^ n := by
  have h0 : x >>> n = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight, Nat.zero_testBit]
    exact h (n + j) (Nat.le_add_right n j)
  rw [Nat.shiftRight_eq_div_pow] at h0
  exact (Nat.div_eq_zero_iff.mp h0).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos n))

def popcount (x n : Nat) : Nat :=
  ((List.range n).filter (fun j => x.testBit j)).length

theorem popcount_succ (x n : Nat) :
    popcount x (n + 1) = popcount x n + (if x.testBit n then 1 else 0) := by
  unfold popcount
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : x.testBit n <;> simp [h]

theorem eq_zero_of_popcount_zero {x n : Nat} (hlt : x < 2 ^ n) (hp : popcount x n = 0) :
    x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < n
  · unfold popcount at hp
    have hnil : (List.range n).filter (fun i => x.testBit i) = [] :=
      List.eq_nil_of_length_eq_zero hp
    by_cases ht : x.testBit j = true
    · have hmem : j ∈ (List.range n).filter (fun i => x.testBit i) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hj, ht⟩
      rw [hnil] at hmem
      simp at hmem
    · cases hx : x.testBit j <;> simp_all
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))

theorem mem_subsets_of_popcount :
    ∀ n k x, x < 2 ^ n → popcount x n = k → x ∈ Quot.subsets n k
  | 0, 0, x, hlt, _ => by
    have : x = 0 := by simpa using hlt
    subst this
    simp [Quot.subsets]
  | 0, _ + 1, x, _, hp => by
    simp [popcount] at hp
  | n + 1, 0, x, hlt, hp => by
    have : x = 0 := eq_zero_of_popcount_zero hlt hp
    subst this
    simp [Quot.subsets]
  | n + 1, k + 1, x, hlt, hp => by
    rw [Quot.subsets]
    rw [popcount_succ] at hp
    cases hb : x.testBit n
    · rw [hb] at hp
      simp at hp
      have hlt' : x < 2 ^ n := by
        apply lt_two_pow_of_testBit
        intro j hj
        by_cases he : j = n
        · subst he; exact hb
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      exact List.mem_append_left _ (mem_subsets_of_popcount n (k + 1) x hlt' hp)
    · rw [hb] at hp
      simp at hp
      have hge : 2 ^ n ≤ x := by
        apply Nat.le_of_not_lt
        intro hlt'
        have := Nat.testBit_lt_two_pow hlt'
        rw [this] at hb
        simp at hb
      let y := x - 2 ^ n
      have hxy : y + 2 ^ n = x := Nat.sub_add_cancel hge
      have hylt : y < 2 ^ n := by
        have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
          rw [Nat.pow_succ, Nat.mul_two]
        omega
      have hybit : ∀ j < n, y.testBit j = x.testBit j := by
        intro j hj
        have hexp : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
        have hdiv : x / 2 ^ j = y / 2 ^ j + 2 ^ (n - j) := by
          rw [← hxy, hexp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
        have heven : 2 ^ (n - j) % 2 = 0 := by
          obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
          rw [hm, Nat.pow_succ]
          omega
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
        have hmod : (y / 2 ^ j + 2 ^ (n - j)) % 2 = (y / 2 ^ j) % 2 := by omega
        rw [hmod]
      have hypop : popcount y n = k := by
        unfold popcount at hp ⊢
        have hcongr : (List.range n).filter (fun j => y.testBit j) =
            (List.range n).filter (fun j => x.testBit j) :=
          List.filter_congr fun j hj => hybit j (List.mem_range.mp hj)
        rw [hcongr]
        exact hp
      exact List.mem_append_right _ (List.mem_map.mpr ⟨y, mem_subsets_of_popcount n k y hylt hypop, hxy⟩)

theorem two_bits_of_popcount_two {x n : Nat} (hlt : x < 2 ^ n) (hp : popcount x n = 2) :
    ∃ a b, a < b ∧ b < n ∧ x.testBit a = true ∧ x.testBit b = true ∧
      x = (1 <<< a) ^^^ (1 <<< b) := by
  let s := (List.range n).filter (fun j => x.testBit j)
  have hlen : s.length = 2 := hp
  have hpw : s.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  match hs : s with
  | [a, b] =>
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have ha_mem : a ∈ (List.range n).filter (fun j => x.testBit j) := by
      change a ∈ s; rw [hs]; simp
    have hb_mem : b ∈ (List.range n).filter (fun j => x.testBit j) := by
      change b ∈ s; rw [hs]; simp
    have ha := List.mem_filter.mp ha_mem
    have hb := List.mem_filter.mp hb_mem
    have hb_lt : b < n := List.mem_range.mp hb.1
    refine ⟨a, b, hab, hb_lt, ha.2, hb.2, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft]
    by_cases hja : a = j
    · subst hja
      have hne : b ≠ a := by omega
      simp [ha.2, hne]
    · by_cases hjb : b = j
      · subst hjb
        simp [hb.2, hja]
      · simp only [decide_eq_false hja, decide_eq_false hjb, Bool.xor_false]
        by_cases hj : j < n
        · cases ht : x.testBit j
          · rfl
          · have hmem : j ∈ s := List.mem_filter.mpr ⟨List.mem_range.mpr hj, ht⟩
            rw [hs] at hmem
            simp [Ne.symm hja, Ne.symm hjb] at hmem
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
  | [] | [_] | _ :: _ :: _ :: _ =>
    simp at hlen

-- Parity of a single bit in a Nodup list of flags

theorem parity_one_shiftLeft {s : List Nat} (nd : s.Nodup) (p : Nat) :
    Quot.parity s (1 <<< p) = decide (p ∈ s) := by
  induction s with
  | nil => simp [Quot.parity]
  | cons k ks ih =>
    obtain ⟨nk, nd'⟩ := List.nodup_cons.mp nd
    rw [Quot.parity, testBit_one_shiftLeft, ih nd']
    by_cases h : k = p
    · subst h
      simp [nk]
    · have : p ≠ k := Ne.symm h
      simp [this]

theorem shiftLeft_xor (a b k : Nat) : (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h : k ≤ j <;> simp [h]

theorem one_shiftLeft_shiftLeft (a k : Nat) : (1 <<< a) <<< k = 1 <<< (k + a) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftLeft, testBit_one_shiftLeft, testBit_one_shiftLeft]
  by_cases h : k ≤ j
  · simp only [decide_eq_true h, Bool.true_and]
    by_cases he : a = j - k
    · have hka : k + a = j := by omega
      rw [decide_eq_true he, decide_eq_true hka]
    · have hka : k + a ≠ j := by omega
      rw [decide_eq_false he, decide_eq_false hka]
  · have hka : k + a ≠ j := by omega
    rw [decide_eq_false h, Bool.false_and, decide_eq_false hka]

theorem odd_bool_xor {a b c d : Bool} (h : (a == c) ≠ (b == d)) :
    ((a ^^ b) ^^ (c ^^ d)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- Main normalization theorem

theorem normalizes :
    ∀ N S R C, SignedDesign N S R C →
      ∃ xs flags, xs.Sublist Quot.candidates ∧ xs.length = 10 ∧ xs.Pairwise Quot.Compatible ∧
        Quot.FlagEquations (roots16 ++ xs) flags := by
  intro N S R C ⟨hR, hC, hRlen, hClen, hRow, hCol, hOdd⟩
  cases hCeq : C with
  | nil => rw [hCeq] at hClen; simp at hClen
  | cons cStar otherC =>
    rw [hCeq] at hC hClen hRow hCol hOdd
    obtain ⟨hcStarNotIn, hOtherNd⟩ := List.nodup_cons.mp hC
    have hOtherLen : otherC.length = 15 := by simp at hClen; omega
    have hcStarMem : cStar ∈ cStar :: otherC := by simp
    let topR := R.filter (fun r => N r cStar)
    let botR := R.filter (fun r => !N r cStar)
    have hTopNd : topR.Nodup := hR.sublist List.filter_sublist
    have hBotNd : botR.Nodup := hR.sublist List.filter_sublist
    have hTopLen : topR.length = 6 := hCol.1 cStar hcStarMem
    have hBotLen : botR.length = 10 := by
      have hp := (List.filter_append_perm (fun r => N r cStar) R).length_eq
      rw [List.length_append] at hp
      change topR.length + botR.length = R.length at hp
      omega
    have hTopSub : topR ⊆ R := List.filter_sublist.subset
    have hBotSub : botR ⊆ R := List.filter_sublist.subset
    -- Step 2: construct the 15 columns corresponding to pairs15
    let colOfPair : Nat × Nat → Nat := fun p =>
      (otherC.filter (fun c => N (topR[p.1]?.getD 0) c && N (topR[p.2]?.getD 0) c)).headD 0
    have hColPairSpec : ∀ p ∈ pairs15,
        colOfPair p ∈ otherC ∧
        N (topR[p.1]?.getD 0) (colOfPair p) = true ∧
        N (topR[p.2]?.getD 0) (colOfPair p) = true := by
      intro p hp
      have hpb := pairs15_bounds p hp
      have ha_lt : p.1 < topR.length := by omega
      have hb_lt : p.2 < topR.length := by omega
      let ra := topR[p.1]?.getD 0
      let rb := topR[p.2]?.getD 0
      have hra_eq : ra = topR[p.1] := by simp [ra, List.getElem?_eq_getElem ha_lt]
      have hrb_eq : rb = topR[p.2] := by simp [rb, List.getElem?_eq_getElem hb_lt]
      have hra_top : ra ∈ topR := by rw [hra_eq]; exact List.getElem_mem ha_lt
      have hrb_top : rb ∈ topR := by rw [hrb_eq]; exact List.getElem_mem hb_lt
      have hne : ra ≠ rb := by
        rw [hra_eq, hrb_eq]
        intro heq
        have := nodup_getElem_inj hTopNd ha_lt hb_lt heq
        omega
      have hov : overlap N (cStar :: otherC) ra rb = 2 :=
        hRow.2 ra (hTopSub hra_top) rb (hTopSub hrb_top) hne
      rw [overlap_eq_filter_and, List.filter_cons] at hov
      have hra_c : N ra cStar = true := (List.mem_filter.mp hra_top).2
      have hrb_c : N rb cStar = true := (List.mem_filter.mp hrb_top).2
      simp only [hra_c, hrb_c, Bool.and_true, ite_true, List.length_cons] at hov
      have hsh_len : (otherC.filter (fun c => N ra c && N rb c)).length = 1 := by omega
      match hsh : otherC.filter (fun c => N ra c && N rb c) with
      | [c] =>
        have hcmem : c ∈ otherC.filter (fun c => N ra c && N rb c) := by rw [hsh]; simp
        obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hcmem
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc2
        have hcol_eq : colOfPair p = c := by
          dsimp only [colOfPair]
          change (otherC.filter (fun c => N ra c && N rb c)).headD 0 = c
          rw [hsh]
          rfl
        rw [hcol_eq]
        exact ⟨hc1, h1, h2⟩
      | [] | _ :: _ :: _ =>
        rw [hsh] at hsh_len
        simp at hsh_len
    -- Key biplane incidence uniqueness: any c ∈ otherC meets topR in exactly 2 rows
    have hTopOverlapTwo : ∀ c ∈ otherC,
        (topR.filter (fun r => N r c)).length = 2 := by
      intro c hc
      have hne : cStar ≠ c := fun h => hcStarNotIn (h ▸ hc)
      have hov := hCol.2 cStar hcStarMem c (List.mem_cons_of_mem _ hc) hne
      rw [overlap_eq_filter_and] at hov
      have hfilt : R.filter (fun r => tr N cStar r && tr N c r) = topR.filter (fun r => N r c) := by
        unfold topR tr
        rw [List.filter_filter]
        apply List.filter_congr
        intro r _
        exact Bool.and_comm _ _
      rw [← hfilt]
      exact hov
    have hOnlyTwoInTop : ∀ p ∈ pairs15, ∀ a < 6,
        N (topR[a]?.getD 0) (colOfPair p) = true ↔ (a = p.1 ∨ a = p.2) := by
      intro p hp a ha
      have hspec := hColPairSpec p hp
      have hpb := pairs15_bounds p hp
      constructor
      · intro hna
        apply Classical.byContradiction
        intro hnot
        have hne1 : a ≠ p.1 := fun h => hnot (Or.inl h)
        have hne2 : a ≠ p.2 := fun h => hnot (Or.inr h)
        let s := topR.filter (fun r => N r (colOfPair p))
        have hs_len : s.length = 2 := hTopOverlapTwo (colOfPair p) hspec.1
        have ha_lt : a < topR.length := by omega
        have hp1_lt : p.1 < topR.length := by omega
        have hp2_lt : p.2 < topR.length := by omega
        let ra := topR[a]
        let r1 := topR[p.1]
        let r2 := topR[p.2]
        have hra : ra ∈ s := List.mem_filter.mpr ⟨List.getElem_mem ha_lt, by
          simpa [ra, List.getElem?_eq_getElem ha_lt] using hna⟩
        have hr1 : r1 ∈ s := List.mem_filter.mpr ⟨List.getElem_mem hp1_lt, by
          simpa [r1, List.getElem?_eq_getElem hp1_lt] using hspec.2.1⟩
        have hr2 : r2 ∈ s := List.mem_filter.mpr ⟨List.getElem_mem hp2_lt, by
          simpa [r2, List.getElem?_eq_getElem hp2_lt] using hspec.2.2⟩
        have h3nd : [ra, r1, r2].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          refine ⟨⟨?_, ?_⟩, ?_, by simp⟩
          · intro h; exact hne1 (nodup_getElem_inj hTopNd ha_lt hp1_lt h)
          · intro h; exact hne2 (nodup_getElem_inj hTopNd ha_lt hp2_lt h)
          · intro h; exact (Nat.ne_of_lt hpb.1) (nodup_getElem_inj hTopNd hp1_lt hp2_lt h)
        have h3sub : [ra, r1, r2] ⊆ s := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hle := h3nd.length_le_of_subset h3sub
        simp [hs_len] at hle
      · intro hor
        rcases hor with rfl | rfl
        · exact hspec.2.1
        · exact hspec.2.2
    -- Prove colOfPair is injective on pairs15
    have hColPairInj : ∀ p₁ ∈ pairs15, ∀ p₂ ∈ pairs15, colOfPair p₁ = colOfPair p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hb₁ := pairs15_bounds p₁ hp₁
      have hb₂ := pairs15_bounds p₂ hp₂
      have hs₂ := hColPairSpec p₂ hp₂
      rw [← heq] at hs₂
      have h1 := (hOnlyTwoInTop p₁ hp₁ p₂.1 (by omega)).mp hs₂.2.1
      have h2 := (hOnlyTwoInTop p₁ hp₁ p₂.2 (by omega)).mp hs₂.2.2
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at hb₁ hb₂ h1 h2 ⊢
      omega
    let cols15 := pairs15.map colOfPair
    let cols16 := cols15 ++ [cStar]
    have hCols15Nd : cols15.Nodup := nodup_map_on hColPairInj pairs15_nodup
    have hCols15Sub : cols15 ⊆ otherC := by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact (hColPairSpec p hp).1
    have hCols15Len : cols15.length = otherC.length := by
      simp [cols15, pairs15_len, hOtherLen]
    have hCols15Perm : cols15.Perm otherC :=
      perm_of_nodup_subset_len hCols15Nd hOtherNd hCols15Sub hCols15Len
    have hCols16Perm : cols16.Perm (cStar :: otherC) := by
      have hp1 : (cols15 ++ [cStar]).Perm (cStar :: cols15) := List.perm_append_singleton cStar cols15
      exact hp1.trans (List.Perm.cons cStar hCols15Perm)
    have hCols16Len : cols16.length = 16 := by
      rw [hCols16Perm.length_eq, hClen]
    have hCols16Nd : cols16.Nodup := hCols16Perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hcStarNotIn, hOtherNd⟩)
    -- Step 3: rowMaskAux properties with cols16
    let mask : Nat → Nat := fun r => rowMaskAux N cols16 r 16
    have hMaskTop : ∀ a < 6, mask (topR[a]?.getD 0) = roots16[a]?.getD 0 := by
      intro a ha
      have hroot := List.all_eq_true.mp roots16_spec a (List.mem_range.mpr ha)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hroot
      obtain ⟨⟨hrootLt, hroot15⟩, hrootBits⟩ := hroot
      apply Nat.eq_of_testBit_eq
      intro j
      rw [rowMaskAux_testBit]
      by_cases hj15 : j < 15
      · have hj16 : j < 16 := by omega
        simp only [decide_eq_true hj16, Bool.true_and]
        have hp_lt : j < pairs15.length := by rw [pairs15_len]; exact hj15
        let p := pairs15[j]?.getD (0,0)
        have hp_eq : p = pairs15[j] := by simp [p, List.getElem?_eq_getElem hp_lt]
        have hp_mem : p ∈ pairs15 := by rw [hp_eq]; exact List.getElem_mem hp_lt
        have hcol_eq : cols16[j]?.getD 0 = colOfPair p := by
          have hjc : j < cols15.length := by simp [cols15, pairs15_len, hj15]
          rw [List.getElem?_append_left hjc]
          simp [cols15, List.getElem?_map, List.getElem?_eq_getElem hp_lt, p]
        rw [hcol_eq]
        have hb := List.all_eq_true.mp hrootBits j (List.mem_range.mpr hj15)
        have hb' : (roots16[a]?.getD 0).testBit j = (p.1 == a || p.2 == a) := beq_iff_eq.mp hb
        rw [hb']
        have hiff := hOnlyTwoInTop p hp_mem a ha
        cases hval : N (topR[a]?.getD 0) (colOfPair p)
        · symm
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          constructor <;> intro heq <;> (have := hiff.mpr (by omega); simp [hval] at this)
        · symm
          rcases hiff.mp hval with h1 | h2
          · simp [h1]
          · simp [h2]
      · by_cases hj16 : j = 15
        · subst hj16
          have hcol15 : cols16[15]?.getD 0 = cStar := by
            have hl : cols15.length = 15 := by simp [cols15, pairs15_len]
            simp [cols16, hl]
          have ha_lt : a < topR.length := by omega
          have htop_mem : topR[a]?.getD 0 ∈ topR := by
            simp [List.getElem?_eq_getElem ha_lt]
          have hnc : N (topR[a]?.getD 0) cStar = true := (List.mem_filter.mp htop_mem).2
          simp [hcol15, hnc, hroot15]
        · have hge16 : ¬ j < 16 := by omega
          simp only [decide_eq_false hge16, Bool.false_and]
          symm
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrootLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hPopMask : ∀ r, popcount (mask r) 16 = deg N (cStar :: otherC) r := by
      intro r
      rw [← deg_perm N hCols16Perm]
      unfold popcount deg
      have hcongr : (List.range 16).filter (fun j => (mask r).testBit j) =
          (List.range cols16.length).filter (fun j => N r (cols16[j]?.getD 0)) := by
        rw [hCols16Len]
        apply List.filter_congr
        intro j hj
        rw [rowMaskAux_testBit]
        simp [List.mem_range.mp hj]
      rw [hcongr]
      exact filter_getElem_len cols16 (N r)
    have hPopAnd : ∀ r₁ r₂, popcount (mask r₁ &&& mask r₂) 16 = overlap N (cStar :: otherC) r₁ r₂ := by
      intro r₁ r₂
      rw [← overlap_perm N hCols16Perm, overlap_eq_filter_and]
      unfold popcount
      have hcongr : (List.range 16).filter (fun j => (mask r₁ &&& mask r₂).testBit j) =
          (List.range cols16.length).filter (fun j => N r₁ (cols16[j]?.getD 0) && N r₂ (cols16[j]?.getD 0)) := by
        rw [hCols16Len]
        apply List.filter_congr
        intro j hj
        rw [Nat.testBit_and, rowMaskAux_testBit, rowMaskAux_testBit]
        simp [List.mem_range.mp hj]
      rw [hcongr]
      exact filter_getElem_len cols16 (fun c => N r₁ c && N r₂ c)
    have hAndLt : ∀ r₁ r₂, (mask r₁ &&& mask r₂) < 2 ^ 16 := by
      intro r₁ r₂
      apply lt_two_pow_of_testBit
      intro j hj
      rw [Nat.testBit_and, rowMaskAux_testBit]
      have : ¬ j < 16 := by omega
      simp [this]
    have hTwoOfDiff : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        Quot.two (mask r₁ &&& mask r₂) = true := by
      intro r₁ hr₁ r₂ hr₂ hne
      have hp : popcount (mask r₁ &&& mask r₂) 16 = 2 := by
        rw [hPopAnd]
        exact hRow.2 r₁ hr₁ r₂ hr₂ hne
      obtain ⟨a, b, hab, hb, _, _, heq⟩ := two_bits_of_popcount_two (hAndLt r₁ r₂) hp
      rw [heq]
      exact two_xor_pow (by omega) hb hab
    -- Step 4: every r ∈ botR has mask r ∈ Quot.candidates, and mask is injective on botR
    have hBotInCand : ∀ r ∈ botR, mask r ∈ Quot.candidates := by
      intro r hr
      have hrR : r ∈ R := hBotSub hr
      have hnc : N r cStar = false := by
        have := (List.mem_filter.mp hr).2
        simpa using this
      have hbit15 : (mask r).testBit 15 = false := by
        rw [rowMaskAux_testBit]
        have hcol15 : cols16[15]?.getD 0 = cStar := by
          have hl : cols15.length = 15 := by simp [cols15, pairs15_len]
          simp [cols16, hl]
        simp [hcol15, hnc]
      have hlt15 : mask r < 2 ^ 15 := by
        apply lt_two_pow_of_testBit
        intro j hj
        by_cases he : j = 15
        · subst he; exact hbit15
        · rw [rowMaskAux_testBit]
          have : ¬ j < 16 := by omega
          simp [this]
      have hpop15 : popcount (mask r) 15 = 6 := by
        have h16 := hPopMask r
        rw [hRow.1 r hrR, popcount_succ, hbit15] at h16
        simpa using h16
      have hsub15 : mask r ∈ Quot.subsets 15 6 :=
        mem_subsets_of_popcount 15 6 (mask r) hlt15 hpop15
      apply List.mem_filter.mpr
      refine ⟨hsub15, List.all_eq_true.mpr ?_⟩
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hx
      have ha6 : a < 6 := by rw [roots16_len] at ha; exact ha
      have ha_top : a < topR.length := by omega
      have hmt := hMaskTop a ha6
      rw [List.getElem?_eq_getElem ha, Option.getD_some] at hmt
      rw [← hmt]
      have hra_top : topR[a]?.getD 0 ∈ topR := by simp [List.getElem?_eq_getElem ha_top]
      have hne : topR[a]?.getD 0 ≠ r := by
        intro heq
        have h1 : N r cStar = true := heq ▸ (List.mem_filter.mp hra_top).2
        simp [hnc] at h1
      exact hTwoOfDiff _ (hTopSub hra_top) r hrR hne
    have hMaskInjBot : ∀ r₁ ∈ botR, ∀ r₂ ∈ botR, mask r₁ = mask r₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      apply Classical.byContradiction
      intro hne
      have hp2 : popcount (mask r₁ &&& mask r₂) 16 = 2 := by
        rw [hPopAnd]
        exact hRow.2 r₁ (hBotSub hr₁) r₂ (hBotSub hr₂) hne
      have hp6 : popcount (mask r₁ &&& mask r₂) 16 = 6 := by
        rw [heq, Nat.and_self, hPopMask]
        exact hRow.1 r₂ (hBotSub hr₂)
      omega
    -- Construct xs as a sublist of Quot.candidates, then abstract xs so Lean never unfolds candidates
    let rowOfMask : Nat → Nat := fun m => (botR.filter (fun r => mask r == m)).headD 0
    have hXsExist : ∃ xs : List Nat,
        xs.Sublist Quot.candidates ∧ xs.Nodup ∧ xs.length = 10 ∧
        xs.Pairwise Quot.Compatible ∧
        (∀ m ∈ xs, rowOfMask m ∈ botR ∧ mask (rowOfMask m) = m) := by
      let xs0 := pool70.filter (fun m => botR.any (fun r => mask r == m))
      have hXs0SubP : xs0.Sublist pool70 := List.filter_sublist
      have hXs0Sub : xs0.Sublist Quot.candidates := by rw [Quot.checkPool]; exact hXs0SubP
      have hXs0Nd : xs0.Nodup := pool70_nodup.sublist hXs0SubP
      have hMapNd : (botR.map mask).Nodup := nodup_map_on hMaskInjBot hBotNd
      have hXs0Perm : xs0.Perm (botR.map mask) := by
        apply (List.perm_ext_iff_of_nodup hXs0Nd hMapNd).mpr
        intro m
        constructor
        · intro hm
          obtain ⟨_, hany⟩ := List.mem_filter.mp hm
          obtain ⟨r, hr, heq⟩ := List.any_eq_true.mp hany
          exact List.mem_map.mpr ⟨r, hr, beq_iff_eq.mp heq⟩
        · intro hm
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
          have hcand : mask r ∈ pool70 := by rw [← Quot.checkPool]; exact hBotInCand r hr
          refine List.mem_filter.mpr ⟨hcand, List.any_eq_true.mpr ⟨r, hr, by simp⟩⟩
      have hXs0Len : xs0.length = 10 := by
        rw [hXs0Perm.length_eq, List.length_map, hBotLen]
      have hRowSpec : ∀ m ∈ xs0, rowOfMask m ∈ botR ∧ mask (rowOfMask m) = m := by
        intro m hm
        have hm' : m ∈ botR.map mask := hXs0Perm.subset hm
        obtain ⟨r, hr, hrm⟩ := List.mem_map.mp hm'
        have hmem : r ∈ botR.filter (fun r' => mask r' == m) :=
          List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr hrm⟩
        match hf : botR.filter (fun r' => mask r' == m) with
        | [] => rw [hf] at hmem; simp at hmem
        | r0 :: _ =>
          have hr0_mem : r0 ∈ botR.filter (fun r' => mask r' == m) := by rw [hf]; simp
          obtain ⟨hr0_bot, hr0_eq⟩ := List.mem_filter.mp hr0_mem
          have : rowOfMask m = r0 := by
            dsimp only [rowOfMask]
            rw [hf]
            rfl
          rw [this]
          exact ⟨hr0_bot, beq_iff_eq.mp hr0_eq⟩
      have hXs0Compat : xs0.Pairwise Quot.Compatible := by
        have hgen : ∀ l : List Nat, l.Nodup →
            (∀ m ∈ l, rowOfMask m ∈ botR ∧ mask (rowOfMask m) = m) →
            l.Pairwise Quot.Compatible := by
          intro l lnd lspec
          induction l with
          | nil => simp
          | cons m ms ih =>
            obtain ⟨nm, lnd'⟩ := List.nodup_cons.mp lnd
            refine List.pairwise_cons.mpr ⟨?_, ih lnd' (fun x hx => lspec x (List.mem_cons_of_mem _ hx))⟩
            intro m' hm'
            have hne_m : m ≠ m' := fun h => nm (h ▸ hm')
            have hsi := lspec m (by simp)
            have hsj := lspec m' (List.mem_cons_of_mem _ hm')
            have hne_r : rowOfMask m ≠ rowOfMask m' := by
              intro heq
              apply hne_m
              rw [← hsi.2, ← hsj.2, heq]
            unfold Quot.Compatible
            rw [← hsi.2, ← hsj.2]
            exact hTwoOfDiff _ (hBotSub hsi.1) _ (hBotSub hsj.1) hne_r
        exact hgen xs0 hXs0Nd hRowSpec
      exact ⟨xs0, hXs0Sub, hXs0Nd, hXs0Len, hXs0Compat, hRowSpec⟩
    obtain ⟨xs, hXsSub, hXsNd, hXsLen, hXsCompat, hRowOfMaskSpec⟩ := hXsExist
    -- Step 5: Assemble rows16 and flags, and prove Quot.FlagEquations (roots16 ++ xs) flags
    let rows16 := topR ++ xs.map rowOfMask
    have hRows16Mem : ∀ i < 16, rows16[i]?.getD 0 ∈ R := by
      intro i hi
      by_cases h6 : i < 6
      · have hlt : i < topR.length := by omega
        have heq : rows16[i]?.getD 0 = topR[i] := by
          simp [rows16, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        rw [heq]
        exact hTopSub (List.getElem_mem hlt)
      · have hge : topR.length ≤ i := by omega
        have hk : i - 6 < xs.length := by omega
        have heq : rows16[i]?.getD 0 = rowOfMask xs[i - 6] := by
          simp [rows16, List.getElem?_append_right hge, hTopLen, List.getElem?_map,
            List.getElem?_eq_getElem hk]
        rw [heq]
        exact hBotSub (hRowOfMaskSpec xs[i - 6] (List.getElem_mem hk)).1
    have hRows16Mask : ∀ i < 16, mask (rows16[i]?.getD 0) = (roots16 ++ xs)[i]?.getD 0 := by
      intro i hi
      by_cases h6 : i < 6
      · have hlt : i < topR.length := by omega
        have hlt' : i < roots16.length := by rw [roots16_len]; exact h6
        have heq1 : rows16[i]?.getD 0 = topR[i]?.getD 0 := by
          simp [rows16, List.getElem?_append_left hlt]
        have heq2 : (roots16 ++ xs)[i]?.getD 0 = roots16[i]?.getD 0 := by
          simp [List.getElem?_append_left hlt']
        rw [heq1, heq2]
        exact hMaskTop i h6
      · have hge1 : topR.length ≤ i := by omega
        have hge2 : roots16.length ≤ i := by rw [roots16_len]; omega
        have hk : i - 6 < xs.length := by omega
        have heq1 : rows16[i]?.getD 0 = rowOfMask xs[i - 6] := by
          simp [rows16, List.getElem?_append_right hge1, hTopLen, List.getElem?_map,
            List.getElem?_eq_getElem hk]
        have heq2 : (roots16 ++ xs)[i]?.getD 0 = xs[i - 6] := by
          simp [List.getElem?_append_right hge2, roots16_len, List.getElem?_eq_getElem hk]
        rw [heq1, heq2]
        exact (hRowOfMaskSpec xs[i - 6] (List.getElem_mem hk)).2
    have hRows16Inj : ∀ i < 16, ∀ j < 16, i < j → rows16[i]?.getD 0 ≠ rows16[j]?.getD 0 := by
      intro i hi j hj hij heq
      by_cases hi6 : i < 6
      · by_cases hj6 : j < 6
        · have hi_lt : i < topR.length := by omega
          have hj_lt : j < topR.length := by omega
          simp [rows16, List.getElem?_append_left hi_lt, List.getElem?_append_left hj_lt,
            List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hj_lt] at heq
          have := nodup_getElem_inj hTopNd hi_lt hj_lt heq
          omega
        · have hi_lt : i < topR.length := by omega
          have hj_ge : topR.length ≤ j := by omega
          have hk : j - 6 < xs.length := by omega
          have hri : rows16[i]?.getD 0 ∈ topR := by
            simp [rows16, List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt]
          have hrj : rows16[j]?.getD 0 ∈ botR := by
            have : rows16[j]?.getD 0 = rowOfMask xs[j - 6] := by
              simp [rows16, List.getElem?_append_right hj_ge, hTopLen, List.getElem?_map,
                List.getElem?_eq_getElem hk]
            rw [this]
            exact (hRowOfMaskSpec xs[j - 6] (List.getElem_mem hk)).1
          rw [heq] at hri
          have h1 := (List.mem_filter.mp hri).2
          have h2 := (List.mem_filter.mp hrj).2
          simp [h1] at h2
      · have hki : i - 6 < xs.length := by omega
        have hkj : j - 6 < xs.length := by omega
        have hm := congrArg mask heq
        rw [hRows16Mask i hi, hRows16Mask j hj] at hm
        have hge_r1 : roots16.length ≤ i := by rw [roots16_len]; omega
        have hge_r2 : roots16.length ≤ j := by rw [roots16_len]; omega
        simp [List.getElem?_append_right hge_r1, List.getElem?_append_right hge_r2,
          roots16_len, List.getElem?_eq_getElem hki, List.getElem?_eq_getElem hkj] at hm
        have := nodup_getElem_inj hXsNd hki hkj hm
        omega
    let flags := (List.range 256).filter
      (fun idx => S (rows16[idx / 16]?.getD 0) (cols16[idx % 16]?.getD 0))
    have hFlagsNd : flags.Nodup := List.nodup_range.sublist List.filter_sublist
    have hFlagMem : ∀ r < 16, ∀ c < 16,
        decide (16 * r + c ∈ flags) = S (rows16[r]?.getD 0) (cols16[c]?.getD 0) := by
      intro r hr c hc
      have hlt : 16 * r + c < 256 := by omega
      have hdiv : (16 * r + c) / 16 = r := by omega
      have hmod : (16 * r + c) % 16 = c := by omega
      cases hs : S (rows16[r]?.getD 0) (cols16[c]?.getD 0)
      · simp only [decide_eq_false_iff_not]
        intro hmem
        have := (List.mem_filter.mp hmem).2
        simp [hdiv, hmod, hs] at this
      · simp only [decide_eq_true_eq]
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hdiv, hmod, hs]⟩
    refine ⟨xs, flags, hXsSub, hXsLen, hXsCompat, ?_⟩
    intro i j hij hj16
    have hi16 : i < 16 := by omega
    let ri := rows16[i]?.getD 0
    let rj := rows16[j]?.getD 0
    have hri_mem : ri ∈ R := hRows16Mem i hi16
    have hrj_mem : rj ∈ R := hRows16Mem j hj16
    have hne_r : ri ≠ rj := hRows16Inj i hi16 j hj16 hij
    have hp : popcount (mask ri &&& mask rj) 16 = 2 := by
      rw [hPopAnd]
      exact hRow.2 ri hri_mem rj hrj_mem hne_r
    obtain ⟨a, b, hab, hb16, hta, htb, heq_c⟩ := two_bits_of_popcount_two (hAndLt ri rj) hp
    have ha16 : a < 16 := by omega
    have hca_lt : a < cols16.length := by omega
    have hcb_lt : b < cols16.length := by omega
    let ca := cols16[a]?.getD 0
    let cb := cols16[b]?.getD 0
    have hca_mem : ca ∈ cStar :: otherC :=
      hCols16Perm.subset (by simp [ca, List.getElem?_eq_getElem hca_lt])
    have hcb_mem : cb ∈ cStar :: otherC :=
      hCols16Perm.subset (by simp [cb, List.getElem?_eq_getElem hcb_lt])
    have hne_c : ca ≠ cb := by
      simp only [ca, cb, List.getElem?_eq_getElem hca_lt, List.getElem?_eq_getElem hcb_lt,
        Option.getD_some]
      intro heq
      have := nodup_getElem_inj hCols16Nd hca_lt hcb_lt heq
      omega
    have hna : N ri ca = true ∧ N rj ca = true := by
      rw [Nat.testBit_and, rowMaskAux_testBit, rowMaskAux_testBit] at hta
      simpa [ha16, ca] using hta
    have hnb : N ri cb = true ∧ N rj cb = true := by
      rw [Nat.testBit_and, rowMaskAux_testBit, rowMaskAux_testBit] at htb
      simpa [hb16, cb] using htb
    have hodd := hOdd ri hri_mem rj hrj_mem hne_r ca hca_mem cb hcb_mem hne_c
      hna.1 hna.2 hnb.1 hnb.2
    -- Rewrite eqMask using heq_c and evaluate parity linearly
    unfold Quot.eqMask
    rw [← hRows16Mask i hi16, ← hRows16Mask j hj16]
    change Quot.parity flags (((mask ri &&& mask rj) <<< (16 * i)) ^^^ ((mask ri &&& mask rj) <<< (16 * j))) = true
    rw [heq_c, shiftLeft_xor, shiftLeft_xor,
      one_shiftLeft_shiftLeft, one_shiftLeft_shiftLeft,
      one_shiftLeft_shiftLeft, one_shiftLeft_shiftLeft,
      Quot.linear, Quot.linear, Quot.linear,
      parity_one_shiftLeft hFlagsNd, parity_one_shiftLeft hFlagsNd,
      parity_one_shiftLeft hFlagsNd, parity_one_shiftLeft hFlagsNd,
      hFlagMem i hi16 a ha16, hFlagMem i hi16 b hb16,
      hFlagMem j hj16 a ha16, hFlagMem j hj16 b hb16]
    exact odd_bool_xor hodd

end Normalize

#print axioms Normalize.normalizes
