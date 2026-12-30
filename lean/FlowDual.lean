module

public import Ramsey
public import Counting
public import Dual

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace FlowDual

/-! ## Section 1: Integer sums over lists -/

def itot : L → (Nat → Int) → Int
  | [], _ => 0
  | a :: s, f => f a + itot s f

@[simp] theorem itot_nil (f) : itot [] f = 0 := rfl
@[simp] theorem itot_cons (a s f) : itot (a :: s) f = f a + itot s f := rfl

theorem itot_add (s : L) (f g : Nat → Int) :
    itot s (fun i => f i + g i) = itot s f + itot s g := by
  induction s with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem itot_mul_left (s : L) (a : Int) (f : Nat → Int) :
    itot s (fun i => a * f i) = a * itot s f := by
  induction s with
  | nil => simp
  | cons x l ih => simp [ih, Int.mul_add]

theorem itot_mul_right (s : L) (a : Int) (f : Nat → Int) :
    itot s (fun i => f i * a) = itot s f * a := by
  induction s with
  | nil => simp
  | cons x l ih => simp [ih, Int.add_mul]

theorem itot_const (s : L) (a : Int) :
    itot s (fun _ => a) = (s.length : Int) * a := by
  induction s with
  | nil => simp
  | cons x l ih =>
    simp only [itot_cons, ih, List.length_cons]
    have h : ((l.length + 1 : Nat) : Int) = (l.length : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]
    omega

theorem itot_le {s : L} {f g : Nat → Int} (h : ∀ i ∈ s, f i ≤ g i) :
    itot s f ≤ itot s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    simp only [itot_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    omega

theorem itot_congr {s : L} {f g : Nat → Int} (h : ∀ i ∈ s, f i = g i) :
    itot s f = itot s g :=
  Int.le_antisymm (itot_le fun i hi => Int.le_of_eq (h i hi))
    (itot_le fun i hi => Int.le_of_eq (h i hi).symm)

theorem itot_nonneg {s : L} {f : Nat → Int} (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ itot s f := by
  have z := itot_le (s := s) (f := fun _ => (0 : Int)) (g := f) h
  rw [itot_const, Int.mul_zero] at z
  exact z

theorem itot_nonpos {s : L} {f : Nat → Int} (h : ∀ i ∈ s, f i ≤ 0) :
    itot s f ≤ 0 := by
  have z := itot_le (s := s) (f := f) (g := fun _ => (0 : Int)) h
  rw [itot_const, Int.mul_zero] at z
  exact z

theorem itot_swap (s t : L) (f : Nat → Nat → Int) :
    itot s (fun i => itot t (f i)) = itot t (fun j => itot s (fun i => f i j)) := by
  induction s with
  | nil => simp [itot_const]
  | cons a l ih => simp [itot_add, ih]

theorem itot_filter (s : L) (p : Nat → Bool) (f : Nat → Int) :
    itot (s.filter p) f = itot s (fun j => if p j then f j else 0) := by
  induction s with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp, ih]

theorem itot_ofNat (s : L) (f : Nat → Nat) :
    itot s (fun i => (f i : Int)) = (tot s f : Int) := by
  induction s with
  | nil => rfl
  | cons a l ih => simp [ih]

/-! ## Section 2: Pair counts and upper bounds (Cap) -/

def choose2 (d : Nat) : Nat := d * (d - 1) / 2

theorem two_mul_choose2 (d : Nat) : 2 * choose2 d = d * (d - 1) := by
  unfold choose2
  induction d with
  | zero => decide
  | succ k ih =>
    have h : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => decide
      | succ m =>
        simp [Nat.add_mul, Nat.mul_add]
        omega
    simp only [Nat.add_sub_cancel]
    rw [h]
    omega

theorem rowPairsCap {M : Matrix} {R C : L} {a b : Nat} (h : Good M R C a b) :
    tot R (fun x => choose2 (deg M C x)) ≤ choose2 C.length := by
  have hm := mass (tr M) C R
  have htop := tot_le (s := C) (f := lost (tr M) C R)
    (g := fun j => deg (tr M) R j + (C.length - 1))
    (fun j hj => h.flip.lostCap hj)
  rw [tot_add, tot_const] at htop
  change tot C (lost (tr M) C R) ≤ E (tr M) C R + C.length * (C.length - 1) at htop
  rw [Etr, hm] at htop
  change tot R (fun x => deg M C x * deg M C x) ≤ E M R C + C.length * (C.length - 1) at htop
  have hsq : ∀ x ∈ R, 2 * choose2 (deg M C x) + deg M C x = deg M C x * deg M C x := by
    intro x _
    have h2 := two_mul_choose2 (deg M C x)
    cases hd : deg M C x with
    | zero => simp [choose2]
    | succ k =>
      rw [hd] at h2
      simp only [Nat.add_sub_cancel] at h2
      rw [h2, Nat.mul_add, Nat.mul_one]
  have hsum := tot_congr hsq
  rw [tot_add, tot_mul] at hsum
  change 2 * tot R (fun x => choose2 (deg M C x)) + E M R C = _ at hsum
  have hC := two_mul_choose2 C.length
  omega

theorem deg_le_len (M : Matrix) (C : L) (i : Nat) : deg M C i ≤ C.length := by
  have := splitCols M C i
  omega

theorem E_le_mul (M : Matrix) (R C : L) : E M R C ≤ R.length * C.length := by
  have h := tot_le (s := R) (f := deg M C) (g := fun _ => C.length) (fun i _ => deg_le_len M C i)
  rw [tot_const] at h
  exact h

def Cap (m n k : Nat) : Prop :=
  ∀ (a b : Nat) (M : Matrix) (R C : L),
    R.length = m → C.length = n → Good M R C a b → E M R C ≤ k

theorem Cap.trivial (m n : Nat) : Cap m n (m * n) := by
  intro _ _ M R C u v _
  rw [← u, ← v]
  exact E_le_mul M R C

theorem Cap.mono {m n k k' : Nat} (h : Cap m n k) (hle : k ≤ k') : Cap m n k' :=
  fun a b M R C u v g => Nat.le_trans (h a b M R C u v g) hle

theorem Cap.min {m n k1 k2 : Nat} (h1 : Cap m n k1) (h2 : Cap m n k2) : Cap m n (min k1 k2) :=
  fun a b M R C u v g => Nat.le_min.mpr ⟨h1 a b M R C u v g, h2 a b M R C u v g⟩

theorem Cap.flip {m n k : Nat} (h : Cap m n k) : Cap n m k := by
  intro a b M R C u v g
  rw [← Etr]
  exact h b a (tr M) C R v u g.flip

theorem Cap.reimanRow {m n k : Nat} (_hpos : 0 < m)
    (htest : let e := k + 1; let q := e / m; m * (q * (q + 1)) + n * (n - 1) < 2 * q * e) :
    Cap m n k := by
  intro a b M R C u v g
  by_cases hle : E M R C ≤ k
  · exact hle
  · exfalso
    dsimp only at htest
    have hpc := g.pairCap ((k + 1) / m)
    rw [u, v] at hpc
    have hmul : 2 * ((k + 1) / m) * (k + 1) ≤ 2 * ((k + 1) / m) * E M R C :=
      Nat.mul_le_mul_left (2 * ((k + 1) / m)) (by omega)
    omega

theorem Cap.reimanCol {m n k : Nat} (hpos : 0 < n)
    (htest : let e := k + 1; let q := e / n; n * (q * (q + 1)) + m * (m - 1) < 2 * q * e) :
    Cap m n k :=
  (Cap.reimanRow hpos htest).flip

theorem Cap.avgRow {m n c k : Nat} (hm : 1 < m) (prev : Cap (m - 1) n c)
    (htest : m * c < (m - 1) * (k + 1)) : Cap m n k := by
  intro a b M R C u v g
  have each : ∀ i ∈ R, E M R C ≤ deg M C i + c := by
    intro i hi
    have es := edgeSplit (M := M) (C := C) hi
    have hsub := prev a b M (R.erase i) C (by rw [List.length_erase_of_mem hi, u]) v
      (g.restrict List.erase_sublist (List.Sublist.refl _))
    omega
  have agg := tot_le (s := R) (f := fun _ => E M R C) (g := fun i => deg M C i + c) each
  rw [tot_const, tot_add, tot_const, u] at agg
  change m * E M R C ≤ E M R C + m * c at agg
  by_cases hle : E M R C ≤ k
  · exact hle
  · have hge : k + 1 ≤ E M R C := by omega
    have hmul := Nat.mul_le_mul_left (m - 1) hge
    have hsub : (m - 1) * E M R C + E M R C = m * E M R C := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : E M R C ≤ m * E M R C := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega

theorem Cap.avgCol {m n c k : Nat} (hn : 1 < n) (prev : Cap m (n - 1) c)
    (htest : n * c < (n - 1) * (k + 1)) : Cap m n k :=
  (Cap.avgRow hn prev.flip htest).flip

/-! ## Section 3: Core elimination theorems (Hull and Coupled Flow Farkas) -/

theorem hull_row_contradiction {M : Matrix} {R C : L} {m n a b e : Nat}
    (u : R.length = m) (v : C.length = n) (_h : Good M R C a b) (he : E M R C = e)
    {A s c : Int} (hA : 0 ≤ A)
    (hpt : ∀ x ∈ R, s * (deg M C x : Int) + c ≤ A * (E M (R.erase x) (blueCols M C x) : Int))
    (hbud : let q := e / n;
      A * ((m : Int) * (e : Int) + (n : Int) * ((q * (q + 1) : Nat) : Int) -
        ((2 * q + 1 : Nat) : Int) * (e : Int)) < s * (e : Int) + (m : Int) * c) :
    False := by
  have hagg := itot_le hpt
  rw [itot_add, itot_mul_left, itot_ofNat, itot_const, itot_mul_left, itot_ofNat, u] at hagg
  change s * (E M R C : Int) + (m : Int) * c ≤
    A * (tot R (fun x => E M (R.erase x) (blueCols M C x)) : Int) at hagg
  rw [he] at hagg
  have hsplit : ∀ x ∈ R, lost M R C x + E M (R.erase x) (blueCols M C x) = e := by
    intro x hx
    rw [← residualSplit hx, he]
  have hsum := tot_congr hsplit
  rw [tot_add, tot_const, u] at hsum
  let q := e / n
  have hmass := massLower M R C q
  rw [he, v] at hmass
  have hres_le : (tot R (fun x => E M (R.erase x) (blueCols M C x)) : Int) ≤
      (m : Int) * (e : Int) + (n : Int) * ((q * (q + 1) : Nat) : Int) -
        ((2 * q + 1 : Nat) : Int) * (e : Int) := by
    omega
  have hmul := Int.mul_le_mul_of_nonneg_left hres_le hA
  exact Int.not_lt.mpr (Int.le_trans hagg hmul) hbud

theorem farkas_core {M : Matrix} {R C : L} {m n a b e : Nat}
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) (he : E M R C = e)
    (yR0 yR1 yC0 yC1 uRP uCP : Int) (huRP : 0 ≤ uRP) (huCP : 0 ≤ uCP)
    (yfR uRmax uRmin : Nat → Int) (huRmax : ∀ d, 0 ≤ uRmax d) (huRmin : ∀ d, 0 ≤ uRmin d)
    (yfC uCmax uCmin : Nat → Int) (huCmax : ∀ d, 0 ≤ uCmax d) (huCmin : ∀ d, 0 ≤ uCmin d)
    (minXR maxXR minXC maxXC : Nat → Nat)
    (hlostR : ∀ x ∈ R, minXR (deg M C x) ≤ lost M R C x ∧ lost M R C x ≤ maxXR (deg M C x))
    (hlostC : ∀ y ∈ C, minXC (deg (tr M) R y) ≤ lost (tr M) C R y ∧ lost (tr M) C R y ≤ maxXC (deg (tr M) R y))
    (hcolR : ∀ x ∈ R,
      0 ≤ yR0 + (deg M C x : Int) * yR1 + (choose2 (deg M C x) : Int) * uRP
          - (deg M C x : Int) * yfR (deg M C x)
          - (maxXR (deg M C x) : Int) * uRmax (deg M C x)
          + (minXR (deg M C x) : Int) * uRmin (deg M C x))
    (hcolC : ∀ y ∈ C,
      0 ≤ yC0 + (deg (tr M) R y : Int) * yC1 + (choose2 (deg (tr M) R y) : Int) * uCP
          - (deg (tr M) R y : Int) * yfC (deg (tr M) R y)
          - (maxXC (deg (tr M) R y) : Int) * uCmax (deg (tr M) R y)
          + (minXC (deg (tr M) R y) : Int) * uCmin (deg (tr M) R y))
    (hcolE : ∀ x ∈ R, ∀ y ∈ C, M x y = true →
      0 ≤ yfR (deg M C x) + yfC (deg (tr M) R y)
          + (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x))
          + (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)))
    (hrhs : (m : Int) * yR0 + (e : Int) * yR1 + (n : Int) * yC0 + (e : Int) * yC1
          + (choose2 n : Int) * uRP + (choose2 m : Int) * uCP < 0) :
    False := by
  let SR := itot R fun x =>
    yR0 + (deg M C x : Int) * yR1 + (choose2 (deg M C x) : Int) * uRP
    - (deg M C x : Int) * yfR (deg M C x)
    - (maxXR (deg M C x) : Int) * uRmax (deg M C x)
    + (minXR (deg M C x) : Int) * uRmin (deg M C x)
  let SC := itot C fun y =>
    yC0 + (deg (tr M) R y : Int) * yC1 + (choose2 (deg (tr M) R y) : Int) * uCP
    - (deg (tr M) R y : Int) * yfC (deg (tr M) R y)
    - (maxXC (deg (tr M) R y) : Int) * uCmax (deg (tr M) R y)
    + (minXC (deg (tr M) R y) : Int) * uCmin (deg (tr M) R y)
  let SE := itot R fun x => itot C fun y =>
    if M x y then
      yfR (deg M C x) + yfC (deg (tr M) R y)
      + (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x))
      + (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y))
    else 0
  have hSR : 0 ≤ SR := itot_nonneg hcolR
  have hSC : 0 ≤ SC := itot_nonneg hcolC
  have hSE : 0 ≤ SE := itot_nonneg fun x hx => itot_nonneg fun y hy => by
    cases hxy : M x y
    · simp
    · simpa [hxy] using hcolE x hx y hy hxy
  have hSE_eq : SE =
      itot R (fun x => (deg M C x : Int) * yfR (deg M C x))
      + itot C (fun y => (deg (tr M) R y : Int) * yfC (deg (tr M) R y))
      + itot R (fun x => (lost M R C x : Int) * (uRmax (deg M C x) - uRmin (deg M C x)))
      + itot C (fun y => (lost (tr M) C R y : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y))) := by
    have hsplit_inner : ∀ x,
        itot C (fun y => if M x y then
          yfR (deg M C x) + yfC (deg (tr M) R y)
          + (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x))
          + (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y))
        else 0) =
        itot C (fun y => if M x y then yfR (deg M C x) else 0)
        + itot C (fun y => if M x y then yfC (deg (tr M) R y) else 0)
        + itot C (fun y => if M x y then (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x)) else 0)
        + itot C (fun y => if M x y then (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)) else 0) := by
      intro x
      rw [← itot_add, ← itot_add, ← itot_add]
      apply itot_congr; intro y _; cases M x y <;> simp
    have hSE0 : SE =
        itot R (fun x => itot C (fun y => if M x y then yfR (deg M C x) else 0))
        + itot R (fun x => itot C (fun y => if M x y then yfC (deg (tr M) R y) else 0))
        + itot R (fun x => itot C (fun y => if M x y then (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x)) else 0))
        + itot R (fun x => itot C (fun y => if M x y then (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)) else 0)) := by
      dsimp only [SE]
      rw [← itot_add, ← itot_add, ← itot_add]
      exact itot_congr fun x _ => hsplit_inner x
    rw [hSE0]
    have h1 : itot R (fun x => itot C (fun y => if M x y then yfR (deg M C x) else 0)) =
        itot R (fun x => (deg M C x : Int) * yfR (deg M C x)) := by
      apply itot_congr; intro x _
      rw [← itot_filter, itot_const]; rfl
    have h2 : itot R (fun x => itot C (fun y => if M x y then yfC (deg (tr M) R y) else 0)) =
        itot C (fun y => (deg (tr M) R y : Int) * yfC (deg (tr M) R y)) := by
      rw [itot_swap]
      apply itot_congr; intro y _
      change itot R (fun i => if tr M y i then yfC (deg (tr M) R y) else 0) = _
      rw [← itot_filter R (tr M y) (fun _ => yfC (deg (tr M) R y)), itot_const]; rfl
    have h3 : itot R (fun x => itot C (fun y => if M x y then (deg (tr M) R y : Int) * (uRmax (deg M C x) - uRmin (deg M C x)) else 0)) =
        itot R (fun x => (lost M R C x : Int) * (uRmax (deg M C x) - uRmin (deg M C x))) := by
      apply itot_congr; intro x _
      rw [← itot_filter C (M x), itot_mul_right, itot_ofNat]; rfl
    have h4 : itot R (fun x => itot C (fun y => if M x y then (deg M C x : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)) else 0)) =
        itot C (fun y => (lost (tr M) C R y : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y))) := by
      rw [itot_swap]
      apply itot_congr; intro y _
      change itot R (fun i => if tr M y i then (deg (tr (tr M)) C i : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)) else 0) = _
      rw [← itot_filter R (tr M y), itot_mul_right, itot_ofNat]; rfl
    rw [h1, h2, h3, h4]
  have hR_bound :
      SR + itot R (fun x => (deg M C x : Int) * yfR (deg M C x))
         + itot R (fun x => (lost M R C x : Int) * (uRmax (deg M C x) - uRmin (deg M C x)))
      ≤ (m : Int) * yR0 + (e : Int) * yR1 + (choose2 n : Int) * uRP := by
    have hcomb :
        SR + itot R (fun x => (deg M C x : Int) * yfR (deg M C x))
           + itot R (fun x => (lost M R C x : Int) * (uRmax (deg M C x) - uRmin (deg M C x)))
        = itot R (fun x =>
            (yR0 + (deg M C x : Int) * yR1 + (choose2 (deg M C x) : Int) * uRP)
            + (((lost M R C x : Int) - (maxXR (deg M C x) : Int)) * uRmax (deg M C x)
               + ((minXR (deg M C x) : Int) - (lost M R C x : Int)) * uRmin (deg M C x))) := by
      dsimp only [SR]
      rw [← itot_add, ← itot_add]
      apply itot_congr; intro x _
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
      omega
    rw [hcomb, itot_add]
    have hneg : itot R (fun x =>
        ((lost M R C x : Int) - (maxXR (deg M C x) : Int)) * uRmax (deg M C x)
        + ((minXR (deg M C x) : Int) - (lost M R C x : Int)) * uRmin (deg M C x)) ≤ 0 := by
      apply itot_nonpos; intro x hx
      obtain ⟨hlo, hhi⟩ := hlostR x hx
      have h1 : ((lost M R C x : Int) - (maxXR (deg M C x) : Int)) * uRmax (deg M C x) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (huRmax _)
      have h2 : ((minXR (deg M C x) : Int) - (lost M R C x : Int)) * uRmin (deg M C x) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (huRmin _)
      omega
    have hmain : itot R (fun x => yR0 + (deg M C x : Int) * yR1 + (choose2 (deg M C x) : Int) * uRP)
        ≤ (m : Int) * yR0 + (e : Int) * yR1 + (choose2 n : Int) * uRP := by
      rw [itot_add, itot_add, itot_const, itot_mul_right, itot_ofNat, itot_mul_right, itot_ofNat, u]
      change (m : Int) * yR0 + (E M R C : Int) * yR1 +
        (tot R (fun x => choose2 (deg M C x)) : Int) * uRP ≤ _
      rw [he]
      have hpc : (tot R (fun x => choose2 (deg M C x)) : Int) ≤ (choose2 n : Int) := by
        have := rowPairsCap h; rw [v] at this; exact Int.ofNat_le.mpr this
      have hmul := Int.mul_le_mul_of_nonneg_right hpc huRP
      omega
    omega
  have hC_bound :
      SC + itot C (fun y => (deg (tr M) R y : Int) * yfC (deg (tr M) R y))
         + itot C (fun y => (lost (tr M) C R y : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)))
      ≤ (n : Int) * yC0 + (e : Int) * yC1 + (choose2 m : Int) * uCP := by
    have hcomb :
        SC + itot C (fun y => (deg (tr M) R y : Int) * yfC (deg (tr M) R y))
           + itot C (fun y => (lost (tr M) C R y : Int) * (uCmax (deg (tr M) R y) - uCmin (deg (tr M) R y)))
        = itot C (fun y =>
            (yC0 + (deg (tr M) R y : Int) * yC1 + (choose2 (deg (tr M) R y) : Int) * uCP)
            + (((lost (tr M) C R y : Int) - (maxXC (deg (tr M) R y) : Int)) * uCmax (deg (tr M) R y)
               + ((minXC (deg (tr M) R y) : Int) - (lost (tr M) C R y : Int)) * uCmin (deg (tr M) R y))) := by
      dsimp only [SC]
      rw [← itot_add, ← itot_add]
      apply itot_congr; intro y _
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
      omega
    rw [hcomb, itot_add]
    have hneg : itot C (fun y =>
        ((lost (tr M) C R y : Int) - (maxXC (deg (tr M) R y) : Int)) * uCmax (deg (tr M) R y)
        + ((minXC (deg (tr M) R y) : Int) - (lost (tr M) C R y : Int)) * uCmin (deg (tr M) R y)) ≤ 0 := by
      apply itot_nonpos; intro y hy
      obtain ⟨hlo, hhi⟩ := hlostC y hy
      have h1 : ((lost (tr M) C R y : Int) - (maxXC (deg (tr M) R y) : Int)) * uCmax (deg (tr M) R y) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (huCmax _)
      have h2 : ((minXC (deg (tr M) R y) : Int) - (lost (tr M) C R y : Int)) * uCmin (deg (tr M) R y) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (huCmin _)
      omega
    have hmain : itot C (fun y => yC0 + (deg (tr M) R y : Int) * yC1 + (choose2 (deg (tr M) R y) : Int) * uCP)
        ≤ (n : Int) * yC0 + (e : Int) * yC1 + (choose2 m : Int) * uCP := by
      rw [itot_add, itot_add, itot_const, itot_mul_right, itot_ofNat, itot_mul_right, itot_ofNat, v]
      change (n : Int) * yC0 + (E (tr M) C R : Int) * yC1 +
        (tot C (fun y => choose2 (deg (tr M) R y)) : Int) * uCP ≤ _
      rw [Etr, he]
      have hpc : (tot C (fun y => choose2 (deg (tr M) R y)) : Int) ≤ (choose2 m : Int) := by
        have := rowPairsCap h.flip; rw [u] at this; exact Int.ofNat_le.mpr this
      have hmul := Int.mul_le_mul_of_nonneg_right hpc huCP
      omega
    omega
  omega

/-! ## Section 4: Fast Kernel Radix-4 Trie (QTree) -/

inductive QTree where
  | leaf (v : Nat)
  | node (c0 c1 c2 c3 : QTree)

def QTree.get : Nat → QTree → Nat → Nat
  | _, .leaf v, _ => v
  | 0, .node _ _ _ _, _ => 0
  | d + 1, .node c0 c1 c2 c3, k =>
    match k % 4 with
    | 0 => QTree.get d c0 (k / 4)
    | 1 => QTree.get d c1 (k / 4)
    | 2 => QTree.get d c2 (k / 4)
    | _ => QTree.get d c3 (k / 4)

def QTree.set : Nat → QTree → Nat → Nat → QTree
  | 0, _, _, v => .leaf v
  | d + 1, .leaf v0, k, v =>
    let lf := QTree.leaf v0
    match k % 4 with
    | 0 => .node (QTree.set d lf (k / 4) v) lf lf lf
    | 1 => .node lf (QTree.set d lf (k / 4) v) lf lf
    | 2 => .node lf lf (QTree.set d lf (k / 4) v) lf
    | _ => .node lf lf lf (QTree.set d lf (k / 4) v)
  | d + 1, .node c0 c1 c2 c3, k, v =>
    match k % 4 with
    | 0 => .node (QTree.set d c0 (k / 4) v) c1 c2 c3
    | 1 => .node c0 (QTree.set d c1 (k / 4) v) c2 c3
    | 2 => .node c0 c1 (QTree.set d c2 (k / 4) v) c3
    | _ => .node c0 c1 c2 (QTree.set d c3 (k / 4) v)

theorem QTree.get_leaf (d v k : Nat) : QTree.get d (.leaf v) k = v := by
  cases d <;> rfl

theorem QTree.get_set_eq (d : Nat) (t : QTree) (k v : Nat) :
    QTree.get d (QTree.set d t k v) k = v := by
  induction d generalizing t k with
  | zero => rfl
  | succ d ih =>
    have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
    cases t with
    | leaf v0 =>
      simp only [QTree.set]
      match hm : k % 4 with
      | 0 => simp [QTree.get, hm, ih]
      | 1 => simp [QTree.get, hm, ih]
      | 2 => simp [QTree.get, hm, ih]
      | 3 => simp [QTree.get, hm, ih]
      | _ + 4 => omega
    | node c0 c1 c2 c3 =>
      simp only [QTree.set]
      match hm : k % 4 with
      | 0 => simp [QTree.get, hm, ih]
      | 1 => simp [QTree.get, hm, ih]
      | 2 => simp [QTree.get, hm, ih]
      | 3 => simp [QTree.get, hm, ih]
      | _ + 4 => omega

theorem mod_four_mul (k m : Nat) : k % (4 * m) = k % 4 + 4 * ((k / 4) % m) := by
  have h1 : k = 4 * (k / 4) + k % 4 := by omega
  have h2 : k / 4 = m * ((k / 4) / m) + (k / 4) % m := by
    have := Nat.div_add_mod (k / 4) m; omega
  by_cases hm : m = 0
  · subst hm; simp; omega
  · have hlt : k % 4 + 4 * ((k / 4) % m) < 4 * m := by
      have : (k / 4) % m < m := Nat.mod_lt _ (by omega)
      omega
    have heq : k = (4 * m) * ((k / 4) / m) + (k % 4 + 4 * ((k / 4) % m)) := by
      have h3 : 4 * (k / 4) = 4 * (m * ((k / 4) / m)) + 4 * ((k / 4) % m) := by
        rw [← Nat.mul_add, ← h2]
      rw [Nat.mul_assoc]
      omega
    have hstep : k % (4 * m) = ((4 * m) * ((k / 4) / m) + (k % 4 + 4 * ((k / 4) % m))) % (4 * m) :=
      congrArg (· % (4 * m)) heq
    rw [hstep, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem QTree.get_set_ne (d : Nat) (t : QTree) (k k' v : Nat)
    (hmod : k % 4^d ≠ k' % 4^d) :
    QTree.get d (QTree.set d t k v) k' = QTree.get d t k' := by
  induction d generalizing t k k' with
  | zero =>
    simp at hmod; omega
  | succ d ih =>
    have hlt1 : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hlt2 : k' % 4 < 4 := Nat.mod_lt k' (by decide)
    have hdiv : k % 4 = k' % 4 → (k / 4) % 4^d ≠ (k' / 4) % 4^d := by
      intro h0 heq
      apply hmod
      have hk : k % 4^(d + 1) = k % 4 + 4 * ((k / 4) % 4^d) := by
        rw [Nat.pow_succ', mod_four_mul]
      have hk' : k' % 4^(d + 1) = k' % 4 + 4 * ((k' / 4) % 4^d) := by
        rw [Nat.pow_succ', mod_four_mul]
      rw [hk, hk', h0, heq]
    cases t with
    | leaf v0 =>
      simp only [QTree.set]
      match hm1 : k % 4, hm2 : k' % 4 with
      | 0, 0 => simp [QTree.get, hm2, ih _ _ _ (hdiv (by omega)), QTree.get_leaf]
      | 1, 1 => simp [QTree.get, hm2, ih _ _ _ (hdiv (by omega)), QTree.get_leaf]
      | 2, 2 => simp [QTree.get, hm2, ih _ _ _ (hdiv (by omega)), QTree.get_leaf]
      | 3, 3 => simp [QTree.get, hm2, ih _ _ _ (hdiv (by omega)), QTree.get_leaf]
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
        simp [QTree.get, hm2, QTree.get_leaf]
      | _ + 4, _ => omega
      | _, _ + 4 => omega
    | node c0 c1 c2 c3 =>
      simp only [QTree.set]
      match hm1 : k % 4, hm2 : k' % 4 with
      | 0, 0 => simp [QTree.get, hm2, ih _ _ _ (hdiv (by omega))]
      | 1, 1 => simp [QTree.get, hm2, ih _ _ _ (hdiv (by omega))]
      | 2, 2 => simp [QTree.get, hm2, ih _ _ _ (hdiv (by omega))]
      | 3, 3 => simp [QTree.get, hm2, ih _ _ _ (hdiv (by omega))]
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
        simp [QTree.get, hm2]
      | _ + 4, _ => omega
      | _, _ + 4 => omega

/-! ## Section 5: Reflected Cap Table -/

def capKey (m n : Nat) : Nat := m * 40 + n

def getCap (caps : QTree) (m n : Nat) : Nat :=
  if Nat.blt m 40 && Nat.blt n 40 then min (m * n) (QTree.get 6 caps (capKey m n)) else m * n

def CapsValid (caps : QTree) : Prop :=
  ∀ m n, Cap m n (getCap caps m n)

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases heq : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true heq) h

theorem capsValid_init : CapsValid (.leaf 1000000) := by
  intro m n
  unfold getCap
  split
  · rename_i hlt
    simp only [Bool.and_eq_true, Nat.blt_eq] at hlt
    rw [QTree.get_leaf]
    have h1 : m * n ≤ 40 * 40 := Nat.mul_le_mul (by omega) (by omega)
    exact (Cap.trivial m n).mono (by omega)
  · exact Cap.trivial m n

def checkCapEntry (caps : QTree) (m n k : Nat) : Bool :=
  Nat.blt m 40 && Nat.blt n 40 &&
  (Nat.ble (m * n) k ||
   (Nat.blt 0 m &&
     let e := k + 1
     let q := e / m
     Nat.blt (m * (q * (q + 1)) + n * (n - 1)) (2 * q * e)) ||
   (Nat.blt 0 n &&
     let e := k + 1
     let q := e / n
     Nat.blt (n * (q * (q + 1)) + m * (m - 1)) (2 * q * e)) ||
   (Nat.blt 1 m && Nat.blt (m * getCap caps (m - 1) n) ((m - 1) * (k + 1))) ||
   (Nat.blt 1 n && Nat.blt (n * getCap caps m (n - 1)) ((n - 1) * (k + 1))))

theorem checkCapEntry_sound {caps : QTree} (hcap : CapsValid caps) {m n k : Nat}
    (hok : checkCapEntry caps m n k = true) :
    m < 40 ∧ n < 40 ∧ Cap m n k := by
  unfold checkCapEntry at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, and_assoc] at hok
  obtain ⟨hm, hn, hdisj⟩ := hok
  refine ⟨hm, hn, ?_⟩
  rcases hdisj with (((h1 | ⟨hm0, h2⟩) | ⟨hn0, h3⟩) | ⟨hm1, h4⟩) | ⟨hn1, h5⟩
  · exact (Cap.trivial m n).mono h1
  · exact Cap.reimanRow hm0 h2
  · exact Cap.reimanCol hn0 h3
  · exact Cap.avgRow hm1 (hcap (m - 1) n) h4
  · exact Cap.avgCol hn1 (hcap m (n - 1)) h5

def runCaps (caps : QTree) : List (Nat × Nat × Nat) → Option QTree
  | [] => some caps
  | (m, n, k) :: rest =>
    if checkCapEntry caps m n k then
      runCaps (QTree.set 6 caps (capKey m n) k) rest
    else none

theorem capKey_lt {m n : Nat} (hm : m < 40) (hn : n < 40) : capKey m n < 4^6 := by
  unfold capKey; omega

theorem capKey_inj {m n m' n' : Nat} (_hm : m < 40) (hn : n < 40) (_hm' : m' < 40) (hn' : n' < 40)
    (heq : capKey m n = capKey m' n') : m = m' ∧ n = n' := by
  unfold capKey at heq; omega

theorem runCaps_sound {caps caps' : QTree} {entries : List (Nat × Nat × Nat)}
    (hcap : CapsValid caps) (hrun : runCaps caps entries = some caps') :
    CapsValid caps' := by
  induction entries generalizing caps with
  | nil =>
    simp [runCaps] at hrun
    exact hrun ▸ hcap
  | cons entry rest ih =>
    rcases entry with ⟨m, n, k⟩
    simp only [runCaps] at hrun
    split at hrun
    · rename_i hok
      obtain ⟨hm, hn, hC⟩ := checkCapEntry_sound hcap hok
      apply ih _ hrun
      intro m' n'
      unfold getCap
      by_cases hlt : (Nat.blt m' 40 && Nat.blt n' 40) = true
      · simp only [hlt, ↓reduceIte]
        simp only [Bool.and_eq_true, Nat.blt_eq] at hlt
        obtain ⟨hm', hn'⟩ := hlt
        by_cases heq : capKey m n = capKey m' n'
        · obtain ⟨rfl, rfl⟩ := capKey_inj hm hn hm' hn' heq
          rw [QTree.get_set_eq]
          exact Cap.min (Cap.trivial m n) hC
        · have hmod : capKey m n % 4^6 ≠ capKey m' n' % 4^6 := by
            rw [Nat.mod_eq_of_lt (capKey_lt hm hn), Nat.mod_eq_of_lt (capKey_lt hm' hn')]
            exact heq
          rw [QTree.get_set_ne 6 _ _ _ _ hmod]
          have := hcap m' n'
          unfold getCap at this
          have hlt' : (Nat.blt m' 40 && Nat.blt n' 40) = true := by
            simp [Nat.blt_eq, hm', hn']
          simpa [hlt'] using this
      · simp only [hlt]
        exact Cap.trivial m' n'
    · cases hrun

/-! ## Section 6: Reflected Lower Bound Table (Lbs) -/

def lbKey (m n a b : Nat) : Nat := ((m * 40 + n) * 10 + a) * 10 + b

def isCanon (m n a b : Nat) : Bool :=
  Nat.blt m n || (Nat.beq m n && Nat.ble a b)

def getLb (lbs : QTree) (m n a b : Nat) : Nat :=
  if Nat.blt m a || Nat.blt n b then 0
  else if Nat.beq a 1 then m * (n + 1 - b)
  else if Nat.beq b 1 then n * (m + 1 - a)
  else if Nat.blt m 40 && Nat.blt n 40 && Nat.blt a 10 && Nat.blt b 10 then
    if isCanon m n a b then QTree.get 9 lbs (lbKey m n a b)
    else QTree.get 9 lbs (lbKey n m b a)
  else 0

def LbsValid (lbs : QTree) : Prop :=
  ∀ m n a b, m < 40 → n < 40 → a < 10 → b < 10 →
    Bound m n a b (QTree.get 9 lbs (lbKey m n a b))

theorem lbsValid_init : LbsValid (.leaf 0) := by
  intro m n a b _ _ _ _
  rw [QTree.get_leaf]
  exact zeroBound

theorem getLb_sound {lbs : QTree} (hlb : LbsValid lbs) (m n a b : Nat) :
    Bound m n a b (getLb lbs m n a b) := by
  unfold getLb
  split
  · exact zeroBound
  · split
    · rename_i ha
      have ha1 : a = 1 := Nat.eq_of_beq_eq_true ha
      subst ha1
      exact baseBound
    · split
      · rename_i hb
        have hb1 : b = 1 := Nat.eq_of_beq_eq_true hb
        subst hb1
        exact baseBound.flip
      · split
        · rename_i hlt
          simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hlt
          obtain ⟨hm, hn, ha, hb⟩ := hlt
          split
          · exact hlb m n a b hm hn ha hb
          · exact (hlb n m b a hn hm hb ha).flip
        · exact zeroBound

theorem lbKey_lt {m n a b : Nat} (hm : m < 40) (hn : n < 40) (ha : a < 10) (hb : b < 10) :
    lbKey m n a b < 4^9 := by
  unfold lbKey; omega

theorem lbKey_inj {m n a b m' n' a' b' : Nat}
    (_hm : m < 40) (hn : n < 40) (ha : a < 10) (hb : b < 10)
    (_hm' : m' < 40) (hn' : n' < 40) (ha' : a' < 10) (hb' : b' < 10)
    (heq : lbKey m n a b = lbKey m' n' a' b') :
    m = m' ∧ n = n' ∧ a = a' ∧ b = b' := by
  unfold lbKey at heq; omega

theorem lbsValid_set {lbs : QTree} (hlb : LbsValid lbs)
    {m n a b w : Nat} (hm : m < 40) (hn : n < 40) (ha : a < 10) (hb : b < 10)
    (hB : Bound m n a b w) :
    LbsValid (QTree.set 9 lbs (lbKey m n a b) w) := by
  intro m' n' a' b' hm' hn' ha' hb'
  by_cases heq : lbKey m n a b = lbKey m' n' a' b'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := lbKey_inj hm hn ha hb hm' hn' ha' hb' heq
    rw [QTree.get_set_eq]
    exact hB
  · have hmod : lbKey m n a b % 4^9 ≠ lbKey m' n' a' b' % 4^9 := by
      rw [Nat.mod_eq_of_lt (lbKey_lt hm hn ha hb), Nat.mod_eq_of_lt (lbKey_lt hm' hn' ha' hb')]
      exact heq
    rw [QTree.get_set_ne 9 _ _ _ _ hmod]
    exact hlb m' n' a' b' hm' hn' ha' hb'

/-! ## Section 7: Degree Feasibility, Stabilization, and Per-e Refutation -/

def degFeasibleFast (caps lbs : QTree) (m n a b e oppMin lbRem capRem d : Nat) : Bool :=
  if Nat.ble d n && Nat.ble d e then
    let rem := e - d
    if Nat.ble lbRem rem && Nat.ble rem capRem then
      let xLo := max d (d * oppMin)
      let xHi := if Nat.beq d 0 then 0 else min e (d + m - 1)
      if Nat.ble xLo xHi && Nat.ble xLo e then
        let lbRes := getLb lbs (m - 1) (n - d) (a - 1) b
        let capRes := getCap caps (m - 1) (n - d)
        Nat.ble (max lbRes (e - xHi)) (min capRes (e - xLo))
      else false
    else false
  else false

def degFeasible (caps lbs : QTree) (m n a b e oppMin d : Nat) : Bool :=
  degFeasibleFast caps lbs m n a b e oppMin (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n) d

def degLoRes (lbs : QTree) (m n a b e d : Nat) : Nat :=
  let xHi := if Nat.beq d 0 then 0 else min e (d + m - 1)
  max (getLb lbs (m - 1) (n - d) (a - 1) b) (e - xHi)

def degHiRes (caps : QTree) (m n e oppMin d : Nat) : Nat :=
  let xLo := max d (d * oppMin)
  min (getCap caps (m - 1) (n - d)) (e - xLo)

def degMinX (caps : QTree) (m n e oppMin d : Nat) : Nat :=
  max d (e - degHiRes caps m n e oppMin d)

def degMaxX (lbs : QTree) (m n a b e d : Nat) : Nat :=
  min (if Nat.beq d 0 then 0 else d + m - 1) (e - degLoRes lbs m n a b e d)

theorem lost_zero_of_deg_zero {M : Matrix} {R C : L} {x : Nat} (hd : deg M C x = 0) :
    lost M R C x = 0 := by
  unfold deg at hd
  have hnil : C.filter (M x) = [] := List.eq_nil_of_length_eq_zero hd
  unfold lost
  rw [hnil]
  rfl

theorem lost_ge_mul_opp {M : Matrix} {R C : L} {x oppMin : Nat} (hx : x ∈ R)
    (hopp : ∀ y ∈ C, oppMin ≤ deg (tr M) R y) :
    max (deg M C x) (deg M C x * oppMin) ≤ lost M R C x := by
  have h1 : ∀ y ∈ C.filter (M x), 1 ≤ deg (tr M) R y := by
    intro y hy
    obtain ⟨_, hxy⟩ := List.mem_filter.mp hy
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hxy⟩ : x ∈ R.filter ((tr M) y))
  have h2 : ∀ y ∈ C.filter (M x), oppMin ≤ deg (tr M) R y := by
    intro y hy
    exact hopp y (List.mem_filter.mp hy).1
  have t1 := tot_le (s := C.filter (M x)) (f := fun _ => 1) (g := deg (tr M) R) h1
  rw [tot_const, Nat.mul_one] at t1
  have t2 := tot_le (s := C.filter (M x)) (f := fun _ => oppMin) (g := deg (tr M) R) h2
  rw [tot_const] at t2
  exact Nat.max_le.mpr ⟨t1, t2⟩

theorem row_deg_facts {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {M : Matrix} {R C : L} {m n a b e oppMin : Nat}
    (ha : 0 < a) (u : R.length = m) (v : C.length = n)
    (h : Good M R C a b) (he : E M R C = e)
    (hopp : ∀ y ∈ C, oppMin ≤ deg (tr M) R y) :
    ∀ x ∈ R,
      e - getCap caps (m - 1) n ≤ deg M C x ∧
      deg M C x ≤ min n (e - getLb lbs (m - 1) n a b) ∧
      degFeasible caps lbs m n a b e oppMin (deg M C x) = true ∧
      degLoRes lbs m n a b e (deg M C x) ≤ E M (R.erase x) (blueCols M C x) ∧
      degMinX caps m n e oppMin (deg M C x) ≤ lost M R C x ∧
      lost M R C x ≤ degMaxX lbs m n a b e (deg M C x) := by
  intro x hx
  let d := deg M C x
  change e - getCap caps (m - 1) n ≤ d ∧
    d ≤ min n (e - getLb lbs (m - 1) n a b) ∧
    degFeasible caps lbs m n a b e oppMin d = true ∧
    degLoRes lbs m n a b e d ≤ E M (R.erase x) (blueCols M C x) ∧
    degMinX caps m n e oppMin d ≤ lost M R C x ∧
    lost M R C x ≤ degMaxX lbs m n a b e d
  have hd_n : d ≤ n := by rw [← v]; exact deg_le_len M C x
  have hes := edgeSplit (M := M) (C := C) hx
  rw [he] at hes
  have hd_e : d ≤ e := by omega
  have hrem_eq : E M (R.erase x) C = e - d := by omega
  have hlenR : (R.erase x).length = m - 1 := by rw [List.length_erase_of_mem hx, u]
  have hrem_lo : getLb lbs (m - 1) n a b ≤ e - d := by
    rw [← hrem_eq]
    exact getLb_sound hlb (m - 1) n a b M (R.erase x) C hlenR v
      (h.restrict List.erase_sublist (List.Sublist.refl _))
  have hrem_hi : e - d ≤ getCap caps (m - 1) n := by
    rw [← hrem_eq]
    exact hcap (m - 1) n a b M (R.erase x) C hlenR v
      (h.restrict List.erase_sublist (List.Sublist.refl _))
  have hres_split := residualSplit (M := M) (C := C) hx
  rw [he] at hres_split
  have hlost_lo : max d (d * oppMin) ≤ lost M R C x := lost_ge_mul_opp hx hopp
  have hlost_e : lost M R C x ≤ e := by omega
  have hlost_hi_raw : lost M R C x ≤ (if Nat.beq d 0 then 0 else d + m - 1) := by
    by_cases hdz : d = 0
    · simp only [hdz, Nat.beq_refl, ↓reduceIte]
      exact Nat.le_of_eq (lost_zero_of_deg_zero hdz)
    · have hb : Nat.beq d 0 = false := nat_beq_false hdz
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hlc := h.lostCap hx
      rw [u] at hlc
      change lost M R C x ≤ d + (m - 1) at hlc
      have hm1 : 1 ≤ m := by rw [← u]; exact List.length_pos_of_mem hx
      omega
  have hlost_hi : lost M R C x ≤ (if Nat.beq d 0 then 0 else min e (d + m - 1)) := by
    by_cases hdz : d = 0
    · simp only [hdz, Nat.beq_refl, ↓reduceIte]
      exact Nat.le_of_eq (lost_zero_of_deg_zero hdz)
    · have hb : Nat.beq d 0 = false := nat_beq_false hdz
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlost_hi_raw ⊢
      exact Nat.le_min.mpr ⟨hlost_e, hlost_hi_raw⟩
  have hblue_len : (blueCols M C x).length = n - d := by
    have := splitCols M C x; rw [v] at this; omega
  have hdrop := h.drop ha hx
  have hres_lb : getLb lbs (m - 1) (n - d) (a - 1) b ≤ E M (R.erase x) (blueCols M C x) :=
    getLb_sound hlb (m - 1) (n - d) (a - 1) b M (R.erase x) (blueCols M C x) hlenR hblue_len hdrop
  have hres_cap : E M (R.erase x) (blueCols M C x) ≤ getCap caps (m - 1) (n - d) :=
    hcap (m - 1) (n - d) (a - 1) b M (R.erase x) (blueCols M C x) hlenR hblue_len hdrop
  have hloRes : degLoRes lbs m n a b e d ≤ E M (R.erase x) (blueCols M C x) := by
    unfold degLoRes; exact Nat.max_le.mpr ⟨hres_lb, by omega⟩
  have hhiRes : E M (R.erase x) (blueCols M C x) ≤ degHiRes caps m n e oppMin d := by
    unfold degHiRes; exact Nat.le_min.mpr ⟨hres_cap, by omega⟩
  refine ⟨by omega, Nat.le_min.mpr ⟨hd_n, by omega⟩, ?_, hloRes, ?_, ?_⟩
  · unfold degFeasible degFeasibleFast
    have h1 : (Nat.ble d n && Nat.ble d e) = true := by
      simp [Nat.ble_eq, hd_n, hd_e]
    have h2 : (Nat.ble (getLb lbs (m - 1) n a b) (e - d) && Nat.ble (e - d) (getCap caps (m - 1) n)) = true := by
      simp [Nat.ble_eq, hrem_lo, hrem_hi]
    have h3 : (Nat.ble (max d (d * oppMin)) (if Nat.beq d 0 then 0 else min e (d + m - 1)) &&
               Nat.ble (max d (d * oppMin)) e) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    dsimp only
    simp only [h1, h2, h3, ↓reduceIte]
    exact Nat.ble_eq.mpr (Nat.le_trans hloRes hhiRes)
  · unfold degMinX
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) hlost_lo, by omega⟩
  · unfold degMaxX
    exact Nat.le_min.mpr ⟨hlost_hi_raw, by omega⟩

def findMinDegAux (f : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, d => if f d then some d else findMinDegAux f rem (d + 1)

def findMinDeg (f : Nat → Bool) (hi d : Nat) : Option Nat :=
  findMinDegAux f (hi + 1 - d) d

theorem findMinDegAux_none {f : Nat → Bool} {rem d k : Nat}
    (hnone : findMinDegAux f rem d = none) (hdk : d ≤ k) (hk : k < d + rem) :
    f k = false := by
  induction rem generalizing d with
  | zero => omega
  | succ rem ih =>
    simp only [findMinDegAux] at hnone
    split at hnone
    · cases hnone
    · rename_i hfd
      by_cases heq : d = k
      · subst heq; exact Bool.eq_false_iff.mpr (by simpa using hfd)
      · exact ih hnone (by omega) (by omega)

theorem findMinDegAux_some {f : Nat → Bool} {rem d r k : Nat}
    (hsome : findMinDegAux f rem d = some r) (hdk : d ≤ k) (hkr : k < r) :
    f k = false := by
  induction rem generalizing d with
  | zero => cases hsome
  | succ rem ih =>
    simp only [findMinDegAux] at hsome
    split at hsome
    · injection hsome with hr; omega
    · rename_i hfd
      by_cases heq : d = k
      · subst heq; exact Bool.eq_false_iff.mpr (by simpa using hfd)
      · exact ih hsome (by omega)

theorem findMinDeg_none {f : Nat → Bool} {hi d k : Nat}
    (hnone : findMinDeg f hi d = none) (hdk : d ≤ k) (hkh : k ≤ hi) :
    f k = false :=
  findMinDegAux_none hnone hdk (by omega)

theorem findMinDeg_some {f : Nat → Bool} {hi d r k : Nat}
    (hsome : findMinDeg f hi d = some r) (hdk : d ≤ k) (hkr : k < r) :
    f k = false :=
  findMinDegAux_some hsome hdk hkr

def stabilizeLoop (caps lbs : QTree) (m n a b e lbRemR capRemR lbRemC capRemC : Nat) :
    Nat → Nat → Nat → Option (Nat × Nat)
  | 0, rMin, cMin =>
    if Nat.blt e (rMin * m) || Nat.blt e (cMin * n) then none else some (rMin, cMin)
  | fuel + 1, rMin, cMin =>
    if Nat.blt e (rMin * m) || Nat.blt e (cMin * n) then none
    else
      let rHi := min n (e - lbRemR)
      let cHi := min m (e - lbRemC)
      match findMinDeg (degFeasibleFast caps lbs m n a b e cMin lbRemR capRemR) rHi rMin,
            findMinDeg (degFeasibleFast caps lbs n m b a e rMin lbRemC capRemC) cHi cMin with
      | some nr, some nc =>
        if Nat.ble nr rMin && Nat.ble nc cMin then some (rMin, cMin)
        else stabilizeLoop caps lbs m n a b e lbRemR capRemR lbRemC capRemC fuel (max rMin nr) (max cMin nc)
      | _, _ => none

theorem min_deg_sum_le {M : Matrix} {R C : L} {m e rMin : Nat}
    (u : R.length = m) (he : E M R C = e) (hr : ∀ x ∈ R, rMin ≤ deg M C x) :
    rMin * m ≤ e := by
  have h := tot_le (s := R) (f := fun _ => rMin) (g := deg M C) hr
  rw [tot_const, u] at h
  change m * rMin ≤ E M R C at h
  rw [he, Nat.mul_comm] at h
  exact h

theorem stabilizeLoop_sound {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {M : Matrix} {R C : L} {m n a b e fuel rMin cMin : Nat}
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) (he : E M R C = e)
    (hr : ∀ x ∈ R, rMin ≤ deg M C x) (hc : ∀ y ∈ C, cMin ≤ deg (tr M) R y) :
    match stabilizeLoop caps lbs m n a b e
      (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
      (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) fuel rMin cMin with
    | none => False
    | some (r', c') =>
      (∀ x ∈ R, r' ≤ deg M C x) ∧ (∀ y ∈ C, c' ≤ deg (tr M) R y) := by
  induction fuel generalizing rMin cMin with
  | zero =>
    dsimp only [stabilizeLoop]
    by_cases hbad : (Nat.blt e (rMin * m) || Nat.blt e (cMin * n)) = true
    · simp only [hbad, ↓reduceIte]
      simp only [Bool.or_eq_true, Nat.blt_eq] at hbad
      rcases hbad with h1 | h2
      · have := min_deg_sum_le u he hr; omega
      · have := min_deg_sum_le v (by rw [Etr, he]) hc; omega
    · simp only [hbad]
      exact ⟨hr, hc⟩
  | succ fuel ih =>
    dsimp only [stabilizeLoop]
    by_cases hbad : (Nat.blt e (rMin * m) || Nat.blt e (cMin * n)) = true
    · simp only [hbad, ↓reduceIte]
      simp only [Bool.or_eq_true, Nat.blt_eq] at hbad
      rcases hbad with h1 | h2
      · have := min_deg_sum_le u he hr; omega
      · have := min_deg_sum_le v (by rw [Etr, he]) hc; omega
    · simp only [hbad]
      have hRall := row_deg_facts hcap hlb ha u v h he hc
      have hCall := row_deg_facts hcap hlb hb v u h.flip (by rw [Etr, he]) hr
      cases hfr : findMinDeg
          (degFeasibleFast caps lbs m n a b e cMin (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n))
          (min n (e - getLb lbs (m - 1) n a b)) rMin with
      | none =>
        have hne : R ≠ [] := by intro h0; rw [h0] at u; simp at u; omega
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        have hxm : x ∈ R := by simp [hx]
        have hf := findMinDeg_none hfr (hr x hxm) (hRall x hxm).2.1
        have htr : degFeasibleFast caps lbs m n a b e cMin (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n) (deg M C x) = true :=
          (hRall x hxm).2.2.1
        rw [htr] at hf
        cases hf
      | some nr =>
        cases hfc : findMinDeg
            (degFeasibleFast caps lbs n m b a e rMin (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m))
            (min m (e - getLb lbs (n - 1) m b a)) cMin with
        | none =>
          have hne : C ≠ [] := by intro h0; rw [h0] at v; simp at v; omega
          obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
          have hym : y ∈ C := by simp [hy]
          have hf := findMinDeg_none hfc (hc y hym) (hCall y hym).2.1
          have htr : degFeasibleFast caps lbs n m b a e rMin (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) (deg (tr M) R y) = true :=
            (hCall y hym).2.2.1
          rw [htr] at hf
          cases hf
        | some nc =>
          by_cases hstop : (Nat.ble nr rMin && Nat.ble nc cMin) = true
          · simp only [hstop, ↓reduceIte]
            exact ⟨hr, hc⟩
          · simp only [hstop]
            have hr' : ∀ x ∈ R, max rMin nr ≤ deg M C x := by
              intro x hx
              refine Nat.max_le.mpr ⟨hr x hx, ?_⟩
              by_cases hlt : deg M C x < nr
              · have hf := findMinDeg_some hfr (hr x hx) hlt
                have htr : degFeasibleFast caps lbs m n a b e cMin (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n) (deg M C x) = true :=
                  (hRall x hx).2.2.1
                rw [htr] at hf
                cases hf
              · omega
            have hc' : ∀ y ∈ C, max cMin nc ≤ deg (tr M) R y := by
              intro y hy
              refine Nat.max_le.mpr ⟨hc y hy, ?_⟩
              by_cases hlt : deg (tr M) R y < nc
              · have hf := findMinDeg_some hfc (hc y hy) hlt
                have htr : degFeasibleFast caps lbs n m b a e rMin (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) (deg (tr M) R y) = true :=
                  (hCall y hy).2.2.1
                rw [htr] at hf
                cases hf
              · omega
            exact ih hr' hc'

/-! ## Section 8: Checkers for Hull and Farkas EProofs -/

inductive EProof where
  | rangeEmpty
  | hullRow (stab : Bool) (A s c : Int)
  | hullCol (stab : Bool) (A s c : Int)
  | farkas (yEq yUb : List Int)

def allIntervalAux (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, d => p d && allIntervalAux p rem (d + 1)

def allInterval (lo hi : Nat) (p : Nat → Bool) : Bool :=
  allIntervalAux p (hi + 1 - lo) lo

theorem allIntervalAux_true {p : Nat → Bool} {rem lo d : Nat}
    (h : allIntervalAux p rem lo = true) (h1 : lo ≤ d) (h2 : d < lo + rem) :
    p d = true := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    simp only [allIntervalAux, Bool.and_eq_true] at h
    by_cases heq : lo = d
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem allInterval_true {lo hi d : Nat} {p : Nat → Bool}
    (h : allInterval lo hi p = true) (h1 : lo ≤ d) (h2 : d ≤ hi) :
    p d = true :=
  allIntervalAux_true h h1 (by omega)

def checkHullDeg (caps lbs : QTree) (m n a b e oppMin lbRem capRem : Nat) (A s c : Int) (d : Nat) : Bool :=
  if Nat.ble d n && Nat.ble d e then
    let rem := e - d
    if Nat.ble lbRem rem && Nat.ble rem capRem then
      let xLo := max d (d * oppMin)
      let xHi := if Nat.beq d 0 then 0 else min e (d + m - 1)
      if Nat.ble xLo xHi && Nat.ble xLo e then
        let lbRes := getLb lbs (m - 1) (n - d) (a - 1) b
        let capRes := getCap caps (m - 1) (n - d)
        let loRes := max lbRes (e - xHi)
        let hiRes := min capRes (e - xLo)
        if Nat.ble loRes hiRes then
          decide (s * (d : Int) + c ≤ A * (loRes : Int))
        else true
      else true
    else true
  else true

def checkHullSide (caps lbs : QTree) (m n a b e oppMin lbRem capRem : Nat) (A s c : Int) : Bool :=
  decide (0 ≤ A) &&
  let q := e / n
  decide (A * ((m : Int) * (e : Int) + (n : Int) * ((q * (q + 1) : Nat) : Int) -
    ((2 * q + 1 : Nat) : Int) * (e : Int)) < s * (e : Int) + (m : Int) * c) &&
  let dLo := e - capRem
  let dHi := min n (e - lbRem)
  allInterval dLo dHi (checkHullDeg caps lbs m n a b e oppMin lbRem capRem A s c)

theorem checkHullSide_sound {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {M : Matrix} {R C : L} {m n a b e oppMin : Nat} {A s c : Int}
    (ha : 0 < a) (u : R.length = m) (v : C.length = n)
    (h : Good M R C a b) (he : E M R C = e)
    (hopp : ∀ y ∈ C, oppMin ≤ deg (tr M) R y)
    (hok : checkHullSide caps lbs m n a b e oppMin (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n) A s c = true) :
    False := by
  unfold checkHullSide at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hA, hbud, hall⟩ := hok
  apply hull_row_contradiction u v h he hA _ hbud
  intro x hx
  have hfacts := row_deg_facts hcap hlb ha u v h he hopp x hx
  have hpt := allInterval_true hall hfacts.1 hfacts.2.1
  have hfeas := hfacts.2.2.1
  unfold checkHullDeg at hpt
  unfold degFeasible degFeasibleFast at hfeas
  dsimp only at hpt hfeas
  by_cases h1 : (Nat.ble (deg M C x) n && Nat.ble (deg M C x) e) = true
  · simp only [h1, ↓reduceIte] at hpt hfeas
    by_cases h2 : (Nat.ble (getLb lbs (m - 1) n a b) (e - deg M C x) && Nat.ble (e - deg M C x) (getCap caps (m - 1) n)) = true
    · simp only [h2, ↓reduceIte] at hpt hfeas
      by_cases h3 : (Nat.ble (max (deg M C x) (deg M C x * oppMin)) (if Nat.beq (deg M C x) 0 then 0 else min e (deg M C x + m - 1)) &&
                     Nat.ble (max (deg M C x) (deg M C x * oppMin)) e) = true
      · simp only [h3, ↓reduceIte] at hpt hfeas
        simp only [hfeas, ↓reduceIte, decide_eq_true_eq] at hpt
        have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hfacts.2.2.2.1) hA
        exact Int.le_trans hpt hmul
      · simp only [h3] at hfeas; cases hfeas
    · simp only [h2] at hfeas; cases hfeas
  · simp only [h1] at hfeas; cases hfeas

def optForDeg (caps lbs : QTree) (m n a b e oppMin lbRem capRem d : Nat) : Option (Nat × Nat × Nat) :=
  if Nat.ble d n && Nat.ble d e then
    let r := e - d
    if Nat.ble lbRem r && Nat.ble r capRem then
      let xLo := max d (d * oppMin)
      let xHi := if Nat.beq d 0 then 0 else min e (d + m - 1)
      if Nat.ble xLo xHi && Nat.ble xLo e then
        let lbRes := getLb lbs (m - 1) (n - d) (a - 1) b
        let capRes := getCap caps (m - 1) (n - d)
        let loRes := max lbRes (e - xHi)
        let hiRes := min capRes (e - xLo)
        if Nat.ble loRes hiRes then
          let minX := max d (e - hiRes)
          let maxX := min (if Nat.beq d 0 then 0 else d + m - 1) (e - loRes)
          some (d, minX, maxX)
        else none
      else none
    else none
  else none

theorem optForDeg_some {caps lbs : QTree} {m n a b e oppMin lbRem capRem d : Nat}
    (hf : degFeasibleFast caps lbs m n a b e oppMin lbRem capRem d = true) :
    optForDeg caps lbs m n a b e oppMin lbRem capRem d =
      some (d, degMinX caps m n e oppMin d, degMaxX lbs m n a b e d) := by
  unfold optForDeg
  unfold degFeasibleFast at hf
  dsimp only at hf ⊢
  by_cases h1 : (Nat.ble d n && Nat.ble d e) = true
  · simp only [h1, ↓reduceIte] at hf ⊢
    by_cases h2 : (Nat.ble lbRem (e - d) && Nat.ble (e - d) capRem) = true
    · simp only [h2, ↓reduceIte] at hf ⊢
      by_cases h3 : (Nat.ble (max d (d * oppMin)) (if Nat.beq d 0 then 0 else min e (d + m - 1)) &&
                     Nat.ble (max d (d * oppMin)) e) = true
      · simp only [h3, ↓reduceIte] at hf ⊢
        simp only [hf, ↓reduceIte]
        rfl
      · simp only [h3] at hf; cases hf
    · simp only [h2] at hf; cases hf
  · simp only [h1] at hf; cases hf

theorem optForDeg_fst {caps lbs : QTree} {m n a b e oppMin lbRem capRem d : Nat}
    {p : Nat × Nat × Nat} (h : optForDeg caps lbs m n a b e oppMin lbRem capRem d = some p) :
    p.1 = d := by
  unfold optForDeg at h
  dsimp only at h
  by_cases h1 : (Nat.ble d n && Nat.ble d e) = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : (Nat.ble lbRem (e - d) && Nat.ble (e - d) capRem) = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (Nat.ble (max d (d * oppMin)) (if Nat.beq d 0 then 0 else min e (d + m - 1)) &&
                     Nat.ble (max d (d * oppMin)) e) = true
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : Nat.ble (max (getLb lbs (m - 1) (n - d) (a - 1) b) (e - if Nat.beq d 0 then 0 else min e (d + m - 1)))
                              (min (getCap caps (m - 1) (n - d)) (e - max d (d * oppMin))) = true
        · simp only [h4, ↓reduceIte] at h
          injection h with hp; subst hp; rfl
        · simp only [h4] at h; cases h
      · simp only [h3] at h; cases h
    · simp only [h2] at h; cases h
  · simp only [h1] at h; cases h

def collectOptsAux (caps lbs : QTree) (m n a b e oppMin lbRem capRem : Nat) :
    Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | rem + 1, d =>
    let rest := collectOptsAux caps lbs m n a b e oppMin lbRem capRem rem (d + 1)
    match optForDeg caps lbs m n a b e oppMin lbRem capRem d with
    | some p => p :: rest
    | none => rest

def collectOpts (caps lbs : QTree) (m n a b e oppMin lbRem capRem : Nat) :
    List (Nat × Nat × Nat) :=
  let dLo := e - capRem
  let dHi := min n (e - lbRem)
  collectOptsAux caps lbs m n a b e oppMin lbRem capRem (dHi + 1 - dLo) dLo

theorem collectOptsAux_mem {caps lbs : QTree} {m n a b e oppMin lbRem capRem rem lo d : Nat}
    (h1 : lo ≤ d) (h2 : d < lo + rem)
    (hf : degFeasibleFast caps lbs m n a b e oppMin lbRem capRem d = true) :
    (d, degMinX caps m n e oppMin d, degMaxX lbs m n a b e d) ∈
      collectOptsAux caps lbs m n a b e oppMin lbRem capRem rem lo := by
  induction rem generalizing lo with
  | zero => omega
  | succ rem ih =>
    unfold collectOptsAux
    by_cases heq : lo = d
    · subst heq
      rw [optForDeg_some hf]
      exact List.mem_cons_self
    · have hrec := ih (lo := lo + 1) (by omega) (by omega)
      cases optForDeg caps lbs m n a b e oppMin lbRem capRem lo
      · exact hrec
      · exact List.mem_cons_of_mem _ hrec

def findOptIdxGo (x : Nat) : List (Nat × Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (d, _, _) :: ys, i => if Nat.beq d x then some i else findOptIdxGo x ys (i + 1)

def findOptIdx (l : List (Nat × Nat × Nat)) (x : Nat) : Option Nat :=
  findOptIdxGo x l 0

theorem findOptIdxGo_mem {l : List (Nat × Nat × Nat)} {d minX maxX idx : Nat}
    (huniq : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q)
    (hmem : (d, minX, maxX) ∈ l) :
    ∃ i, i < l.length ∧ l[i]? = some (d, minX, maxX) ∧ findOptIdxGo d l idx = some (idx + i) := by
  induction l generalizing idx with
  | nil => cases hmem
  | cons y ys ih =>
    rcases y with ⟨yd, ymin, ymax⟩
    simp only [findOptIdxGo]
    by_cases hxy : yd = d
    · subst hxy
      have heq : (yd, ymin, ymax) = (yd, minX, maxX) :=
        huniq _ List.mem_cons_self _ hmem rfl
      injection heq with _ hrest
      injection hrest with hmin hmax
      subst hmin; subst hmax
      refine ⟨0, by simp, by simp, by simp [Nat.beq_refl]⟩
    · have hbf : Nat.beq yd d = false := nat_beq_false hxy
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hmem' : (d, minX, maxX) ∈ ys := by
        rcases List.mem_cons.mp hmem with h0 | htail
        · injection h0 with hd; exact absurd hd.symm hxy
        · exact htail
      have huniq' : ∀ p ∈ ys, ∀ q ∈ ys, p.1 = q.1 → p = q :=
        fun p hp q hq => huniq p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
      obtain ⟨i, hi, hget, hgo⟩ := ih (idx := idx + 1) huniq' hmem'
      refine ⟨i + 1, by simp; omega, by simpa using hget, ?_⟩
      rw [hgo]; congr 1; omega

theorem collectOptsAux_gt {caps lbs : QTree} {m n a b e oppMin lbRem capRem rem lo : Nat}
    {p : Nat × Nat × Nat} (hp : p ∈ collectOptsAux caps lbs m n a b e oppMin lbRem capRem rem lo) :
    lo ≤ p.1 := by
  induction rem generalizing lo with
  | zero => cases hp
  | succ rem ih =>
    unfold collectOptsAux at hp
    cases hopt : optForDeg caps lbs m n a b e oppMin lbRem capRem lo with
    | none =>
      rw [hopt] at hp; have := ih hp; omega
    | some p0 =>
      rw [hopt] at hp
      rcases List.mem_cons.mp hp with rfl | htail
      · rw [optForDeg_fst hopt]; exact Nat.le_refl _
      · have := ih htail; omega

theorem collectOptsAux_uniq {caps lbs : QTree} {m n a b e oppMin lbRem capRem rem lo : Nat} :
    ∀ p ∈ collectOptsAux caps lbs m n a b e oppMin lbRem capRem rem lo,
    ∀ q ∈ collectOptsAux caps lbs m n a b e oppMin lbRem capRem rem lo,
    p.1 = q.1 → p = q := by
  induction rem generalizing lo with
  | zero => intro p hp; cases hp
  | succ rem ih =>
    unfold collectOptsAux
    cases hopt : optForDeg caps lbs m n a b e oppMin lbRem capRem lo with
    | none => exact ih
    | some p0 =>
      intro p hp q hq heq
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · have h1 := optForDeg_fst hopt; have h2 := collectOptsAux_gt hq'; omega
      · have h1 := optForDeg_fst hopt; have h2 := collectOptsAux_gt hp'; omega
      · exact ih p hp' q hq' heq

def iGet (l : List Int) (i : Nat) : Int := l[i]?.getD 0

def checkFarkasR (yR0 yR1 uRP : Int) (yEq yUb : List Int) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | i, (r, minX, maxX) :: rest =>
    let yf := iGet yEq (4 + i)
    let uMax := iGet yUb (2 + 2 * i)
    let uMin := iGet yUb (2 + 2 * i + 1)
    decide (0 ≤ yR0 + (r : Int) * yR1 + (choose2 r : Int) * uRP
      - (r : Int) * yf - (maxX : Int) * uMax + (minX : Int) * uMin) &&
    checkFarkasR yR0 yR1 uRP yEq yUb (i + 1) rest

def checkFarkasC (nR : Nat) (yC0 yC1 uCP : Int) (yEq yUb : List Int) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | j, (c, minX, maxX) :: rest =>
    let yf := iGet yEq (4 + nR + j)
    let uMax := iGet yUb (2 + 2 * nR + 2 * j)
    let uMin := iGet yUb (2 + 2 * nR + 2 * j + 1)
    decide (0 ≤ yC0 + (c : Int) * yC1 + (choose2 c : Int) * uCP
      - (c : Int) * yf - (maxX : Int) * uMax + (minX : Int) * uMin) &&
    checkFarkasC nR yC0 yC1 uCP yEq yUb (j + 1) rest

def checkFarkasERow (nR r : Nat) (yfR uRdiff : Int) (yEq yUb : List Int) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | j, (c, _, _) :: rest =>
    let yfC := iGet yEq (4 + nR + j)
    let uCdiff := iGet yUb (2 + 2 * nR + 2 * j) - iGet yUb (2 + 2 * nR + 2 * j + 1)
    decide (0 ≤ yfR + yfC + (c : Int) * uRdiff + (r : Int) * uCdiff) &&
    checkFarkasERow nR r yfR uRdiff yEq yUb (j + 1) rest

def checkFarkasE (nR : Nat) (cOpts : List (Nat × Nat × Nat)) (yEq yUb : List Int) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | i, (r, _, _) :: rest =>
    let yfR := iGet yEq (4 + i)
    let uRdiff := iGet yUb (2 + 2 * i) - iGet yUb (2 + 2 * i + 1)
    checkFarkasERow nR r yfR uRdiff yEq yUb 0 cOpts &&
    checkFarkasE nR cOpts yEq yUb (i + 1) rest

theorem checkFarkasR_get {yR0 yR1 uRP : Int} {yEq yUb : List Int} {opts : List (Nat × Nat × Nat)}
    {base i r minX maxX : Nat}
    (hok : checkFarkasR yR0 yR1 uRP yEq yUb base opts = true)
    (hget : opts[i]? = some (r, minX, maxX)) :
    0 ≤ yR0 + (r : Int) * yR1 + (choose2 r : Int) * uRP
      - (r : Int) * iGet yEq (4 + (base + i))
      - (maxX : Int) * iGet yUb (2 + 2 * (base + i))
      + (minX : Int) * iGet yUb (2 + 2 * (base + i) + 1) := by
  induction opts generalizing base i with
  | nil => simp at hget
  | cons p ps ih =>
    rcases p with ⟨pr, pmin, pmax⟩
    simp only [checkFarkasR, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases i with
    | zero =>
      simp at hget
      obtain ⟨rfl, rfl, rfl⟩ := hget
      simpa using hok.1
    | succ i =>
      have hrec := ih (base := base + 1) (i := i) hok.2 (by simpa using hget)
      have heq : base + 1 + i = base + (i + 1) := by omega
      rw [heq] at hrec
      exact hrec

theorem checkFarkasC_get {nR : Nat} {yC0 yC1 uCP : Int} {yEq yUb : List Int} {opts : List (Nat × Nat × Nat)}
    {base j c minX maxX : Nat}
    (hok : checkFarkasC nR yC0 yC1 uCP yEq yUb base opts = true)
    (hget : opts[j]? = some (c, minX, maxX)) :
    0 ≤ yC0 + (c : Int) * yC1 + (choose2 c : Int) * uCP
      - (c : Int) * iGet yEq (4 + nR + (base + j))
      - (maxX : Int) * iGet yUb (2 + 2 * nR + 2 * (base + j))
      + (minX : Int) * iGet yUb (2 + 2 * nR + 2 * (base + j) + 1) := by
  induction opts generalizing base j with
  | nil => simp at hget
  | cons p ps ih =>
    rcases p with ⟨pc, pmin, pmax⟩
    simp only [checkFarkasC, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases j with
    | zero =>
      simp at hget
      obtain ⟨rfl, rfl, rfl⟩ := hget
      simpa using hok.1
    | succ j =>
      have hrec := ih (base := base + 1) (j := j) hok.2 (by simpa using hget)
      have heq : base + 1 + j = base + (j + 1) := by omega
      rw [heq] at hrec
      exact hrec

theorem checkFarkasERow_get {nR r : Nat} {yfR uRdiff : Int} {yEq yUb : List Int}
    {opts : List (Nat × Nat × Nat)} {base j c minX maxX : Nat}
    (hok : checkFarkasERow nR r yfR uRdiff yEq yUb base opts = true)
    (hget : opts[j]? = some (c, minX, maxX)) :
    0 ≤ yfR + iGet yEq (4 + nR + (base + j))
      + (c : Int) * uRdiff
      + (r : Int) * (iGet yUb (2 + 2 * nR + 2 * (base + j)) - iGet yUb (2 + 2 * nR + 2 * (base + j) + 1)) := by
  induction opts generalizing base j with
  | nil => simp at hget
  | cons p ps ih =>
    rcases p with ⟨pc, pmin, pmax⟩
    simp only [checkFarkasERow, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases j with
    | zero =>
      simp at hget
      obtain ⟨rfl, rfl, rfl⟩ := hget
      simpa using hok.1
    | succ j =>
      have hrec := ih (base := base + 1) (j := j) hok.2 (by simpa using hget)
      have heq : base + 1 + j = base + (j + 1) := by omega
      rw [heq] at hrec
      exact hrec

theorem checkFarkasE_get {nR : Nat} {cOpts rOpts : List (Nat × Nat × Nat)}
    {yEq yUb : List Int} {base i j r rmin rmax c cmin cmax : Nat}
    (hok : checkFarkasE nR cOpts yEq yUb base rOpts = true)
    (hgetR : rOpts[i]? = some (r, rmin, rmax))
    (hgetC : cOpts[j]? = some (c, cmin, cmax)) :
    0 ≤ iGet yEq (4 + (base + i)) + iGet yEq (4 + nR + j)
      + (c : Int) * (iGet yUb (2 + 2 * (base + i)) - iGet yUb (2 + 2 * (base + i) + 1))
      + (r : Int) * (iGet yUb (2 + 2 * nR + 2 * j) - iGet yUb (2 + 2 * nR + 2 * j + 1)) := by
  induction rOpts generalizing base i with
  | nil => simp at hgetR
  | cons p ps ih =>
    rcases p with ⟨pr, pmin, pmax⟩
    simp only [checkFarkasE, Bool.and_eq_true] at hok
    cases i with
    | zero =>
      simp at hgetR
      obtain ⟨rfl, rfl, rfl⟩ := hgetR
      have := checkFarkasERow_get hok.1 hgetC
      simpa using this
    | succ i =>
      have hrec := ih (base := base + 1) (i := i) hok.2 (by simpa using hgetR)
      have heq : base + 1 + i = base + (i + 1) := by omega
      rw [heq] at hrec
      exact hrec

def checkFarkas (caps lbs : QTree) (m n a b e rMin cMin lbRemR capRemR lbRemC capRemC : Nat)
    (yEq yUb : List Int) : Bool :=
  let rOpts := collectOpts caps lbs m n a b e cMin lbRemR capRemR
  let cOpts := collectOpts caps lbs n m b a e rMin lbRemC capRemC
  let nR := rOpts.length
  let nC := cOpts.length
  Nat.beq yEq.length (4 + nR + nC) &&
  Nat.beq yUb.length (2 + 2 * nR + 2 * nC) &&
  yUb.all (fun v => decide (0 ≤ v)) &&
  let yR0 := iGet yEq 0
  let yR1 := iGet yEq 1
  let yC0 := iGet yEq 2
  let yC1 := iGet yEq 3
  let uRP := iGet yUb 0
  let uCP := iGet yUb 1
  decide ((m : Int) * yR0 + (e : Int) * yR1 + (n : Int) * yC0 + (e : Int) * yC1
    + (choose2 n : Int) * uRP + (choose2 m : Int) * uCP < 0) &&
  checkFarkasR yR0 yR1 uRP yEq yUb 0 rOpts &&
  checkFarkasC nR yC0 yC1 uCP yEq yUb 0 cOpts &&
  checkFarkasE nR cOpts yEq yUb 0 rOpts

theorem iGet_nonneg {l : List Int} (hall : l.all (fun v => decide (0 ≤ v)) = true) (i : Nat) :
    0 ≤ iGet l i := by
  unfold iGet
  cases h : l[i]? with
  | none => exact Int.le_refl 0
  | some v =>
    have hmem : v ∈ l := by
      have hlt : i < l.length := by
        by_cases hc : i < l.length
        · exact hc
        · rw [List.getElem?_eq_none (by omega)] at h; cases h
      rw [List.getElem?_eq_getElem hlt] at h
      injection h with hv
      subst hv
      exact List.getElem_mem hlt
    exact of_decide_eq_true (List.all_eq_true.mp hall v hmem)

theorem checkFarkas_sound {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {M : Matrix} {R C : L} {m n a b e rMin cMin : Nat} {yEq yUb : List Int}
    (ha : 0 < a) (hb : 0 < b) (u : R.length = m) (v : C.length = n)
    (h : Good M R C a b) (he : E M R C = e)
    (hr : ∀ x ∈ R, rMin ≤ deg M C x) (hc : ∀ y ∈ C, cMin ≤ deg (tr M) R y)
    (hok : checkFarkas caps lbs m n a b e rMin cMin
      (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
      (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) yEq yUb = true) :
    False := by
  unfold checkFarkas at hok
  dsimp only at hok
  let rOpts := collectOpts caps lbs m n a b e cMin (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
  let cOpts := collectOpts caps lbs n m b a e rMin (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m)
  let nR := rOpts.length
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨_, _, hyUbPos, hrhs, hRchk, hCchk, hEchk⟩ := hok
  let yfR : Nat → Int := fun d => match findOptIdx rOpts d with | some i => iGet yEq (4 + i) | none => 0
  let uRmax : Nat → Int := fun d => match findOptIdx rOpts d with | some i => iGet yUb (2 + 2 * i) | none => 0
  let uRmin : Nat → Int := fun d => match findOptIdx rOpts d with | some i => iGet yUb (2 + 2 * i + 1) | none => 0
  let yfC : Nat → Int := fun d => match findOptIdx cOpts d with | some j => iGet yEq (4 + nR + j) | none => 0
  let uCmax : Nat → Int := fun d => match findOptIdx cOpts d with | some j => iGet yUb (2 + 2 * nR + 2 * j) | none => 0
  let uCmin : Nat → Int := fun d => match findOptIdx cOpts d with | some j => iGet yUb (2 + 2 * nR + 2 * j + 1) | none => 0
  have hmemR : ∀ x ∈ R, (deg M C x, degMinX caps m n e cMin (deg M C x), degMaxX lbs m n a b e (deg M C x)) ∈ rOpts := by
    intro x hx
    have hf := row_deg_facts hcap hlb ha u v h he hc x hx
    exact collectOptsAux_mem hf.1 (by omega) hf.2.2.1
  have hmemC : ∀ y ∈ C, (deg (tr M) R y, degMinX caps n m e rMin (deg (tr M) R y), degMaxX lbs n m b a e (deg (tr M) R y)) ∈ cOpts := by
    intro y hy
    have hf := row_deg_facts hcap hlb hb v u h.flip (by rw [Etr, he]) hr y hy
    exact collectOptsAux_mem hf.1 (by omega) hf.2.2.1
  apply farkas_core u v h he
    (iGet yEq 0) (iGet yEq 1) (iGet yEq 2) (iGet yEq 3) (iGet yUb 0) (iGet yUb 1)
    (iGet_nonneg hyUbPos 0) (iGet_nonneg hyUbPos 1)
    yfR uRmax uRmin
    (fun d => by dsimp only [uRmax]; cases findOptIdx rOpts d <;> simp [iGet_nonneg hyUbPos])
    (fun d => by dsimp only [uRmin]; cases findOptIdx rOpts d <;> simp [iGet_nonneg hyUbPos])
    yfC uCmax uCmin
    (fun d => by dsimp only [uCmax]; cases findOptIdx cOpts d <;> simp [iGet_nonneg hyUbPos])
    (fun d => by dsimp only [uCmin]; cases findOptIdx cOpts d <;> simp [iGet_nonneg hyUbPos])
    (degMinX caps m n e cMin) (degMaxX lbs m n a b e)
    (degMinX caps n m e rMin) (degMaxX lbs n m b a e)
    (fun x hx => (row_deg_facts hcap hlb ha u v h he hc x hx).2.2.2.2)
    (fun y hy => (row_deg_facts hcap hlb hb v u h.flip (by rw [Etr, he]) hr y hy).2.2.2.2)
    ?_ ?_ ?_ hrhs
  · intro x hx
    obtain ⟨i, _, hget, hidx⟩ := findOptIdxGo_mem (idx := 0) collectOptsAux_uniq (hmemR x hx)
    have hidx' : findOptIdx rOpts (deg M C x) = some i := by
      change findOptIdxGo (deg M C x) (collectOptsAux _ _ _ _ _ _ _ _ _ _ _ _) 0 = some i
      simpa using hidx
    have hchk := checkFarkasR_get hRchk hget
    dsimp only [yfR, uRmax, uRmin]
    rw [hidx']
    simpa using hchk
  · intro y hy
    obtain ⟨j, _, hget, hidx⟩ := findOptIdxGo_mem (idx := 0) collectOptsAux_uniq (hmemC y hy)
    have hidx' : findOptIdx cOpts (deg (tr M) R y) = some j := by
      change findOptIdxGo (deg (tr M) R y) (collectOptsAux _ _ _ _ _ _ _ _ _ _ _ _) 0 = some j
      simpa using hidx
    have hchk := checkFarkasC_get hCchk hget
    dsimp only [yfC, uCmax, uCmin]
    rw [hidx']
    simpa using hchk
  · intro x hx y hy _
    obtain ⟨i, _, hgetR, hidxR⟩ := findOptIdxGo_mem (idx := 0) collectOptsAux_uniq (hmemR x hx)
    obtain ⟨j, _, hgetC, hidxC⟩ := findOptIdxGo_mem (idx := 0) collectOptsAux_uniq (hmemC y hy)
    have hidxR' : findOptIdx rOpts (deg M C x) = some i := by
      change findOptIdxGo (deg M C x) (collectOptsAux _ _ _ _ _ _ _ _ _ _ _ _) 0 = some i
      simpa using hidxR
    have hidxC' : findOptIdx cOpts (deg (tr M) R y) = some j := by
      change findOptIdxGo (deg (tr M) R y) (collectOptsAux _ _ _ _ _ _ _ _ _ _ _ _) 0 = some j
      simpa using hidxC
    have hchk := checkFarkasE_get hEchk hgetR hgetC
    dsimp only [yfR, uRmax, uRmin, yfC, uCmax, uCmin]
    rw [hidxR', hidxC']
    simpa using hchk

def checkEProof (caps lbs : QTree) (m n a b e lbRemR capRemR lbRemC capRemC : Nat) (ep : EProof) : Bool :=
  let rMin0 := e - capRemR
  let cMin0 := e - capRemC
  match ep with
  | .hullRow false A s c => checkHullSide caps lbs m n a b e cMin0 lbRemR capRemR A s c
  | .hullCol false A s c => checkHullSide caps lbs n m b a e rMin0 lbRemC capRemC A s c
  | _ =>
    match stabilizeLoop caps lbs m n a b e lbRemR capRemR lbRemC capRemC (m + n) rMin0 cMin0 with
    | none => true
    | some (rMin, cMin) =>
      match ep with
      | .rangeEmpty => false
      | .hullRow _ A s c => checkHullSide caps lbs m n a b e cMin lbRemR capRemR A s c
      | .hullCol _ A s c => checkHullSide caps lbs n m b a e rMin lbRemC capRemC A s c
      | .farkas yEq yUb => checkFarkas caps lbs m n a b e rMin cMin lbRemR capRemR lbRemC capRemC yEq yUb

theorem init_rMin {caps : QTree} (hcap : CapsValid caps)
    {M : Matrix} {R C : L} {m n a b e : Nat}
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) (he : E M R C = e) :
    ∀ x ∈ R, e - getCap caps (m - 1) n ≤ deg M C x := by
  intro x hx
  have hes := edgeSplit (M := M) (C := C) hx
  have hsub := hcap (m - 1) n a b M (R.erase x) C (by rw [List.length_erase_of_mem hx, u]) v
    (h.restrict List.erase_sublist (List.Sublist.refl _))
  omega

theorem checkEProof_sound {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {M : Matrix} {R C : L} {m n a b e : Nat} {ep : EProof}
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b) (he : E M R C = e)
    (hok : checkEProof caps lbs m n a b e
      (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
      (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) ep = true) :
    False := by
  have hr0 := init_rMin hcap u v h he
  have hc0 := init_rMin hcap v u h.flip (by rw [Etr, he])
  cases ep with
  | hullRow stab A s c =>
    cases stab with
    | false =>
      exact checkHullSide_sound hcap hlb ha u v h he hc0 hok
    | true =>
      unfold checkEProof at hok
      dsimp only at hok
      have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
      cases hres : stabilizeLoop caps lbs m n a b e
          (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
          (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) (m + n)
          (e - getCap caps (m - 1) n) (e - getCap caps (n - 1) m) with
      | none => rw [hres] at hst; exact hst
      | some p =>
        rcases p with ⟨rMin, cMin⟩
        rw [hres] at hst hok
        exact checkHullSide_sound hcap hlb ha u v h he hst.2 hok
  | hullCol stab A s c =>
    cases stab with
    | false =>
      exact checkHullSide_sound hcap hlb hb v u h.flip (by rw [Etr, he]) hr0 hok
    | true =>
      unfold checkEProof at hok
      dsimp only at hok
      have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
      cases hres : stabilizeLoop caps lbs m n a b e
          (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
          (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) (m + n)
          (e - getCap caps (m - 1) n) (e - getCap caps (n - 1) m) with
      | none => rw [hres] at hst; exact hst
      | some p =>
        rcases p with ⟨rMin, cMin⟩
        rw [hres] at hst hok
        exact checkHullSide_sound hcap hlb hb v u h.flip (by rw [Etr, he]) hst.1 hok
  | rangeEmpty =>
    unfold checkEProof at hok
    dsimp only at hok
    have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
    cases hres : stabilizeLoop caps lbs m n a b e
        (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
        (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) (m + n)
        (e - getCap caps (m - 1) n) (e - getCap caps (n - 1) m) with
    | none => rw [hres] at hst; exact hst
    | some p =>
      rcases p with ⟨rMin, cMin⟩
      rw [hres] at hok; cases hok
  | farkas yEq yUb =>
    unfold checkEProof at hok
    dsimp only at hok
    have hst := stabilizeLoop_sound hcap hlb hm hn ha hb u v h he hr0 hc0 (fuel := m + n)
    cases hres : stabilizeLoop caps lbs m n a b e
        (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
        (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) (m + n)
        (e - getCap caps (m - 1) n) (e - getCap caps (n - 1) m) with
    | none => rw [hres] at hst; exact hst
    | some p =>
      rcases p with ⟨rMin, cMin⟩
      rw [hres] at hst hok
      exact checkFarkas_sound hcap hlb ha hb u v h he hst.1 hst.2 hok

/-! ## Section 9: Claim Verification and Certificate Runner -/

inductive StepProof where
  | avgRow
  | avgCol
  | bySteps (useColFloor : Bool) (floor : Nat) (proofs : List EProof)

structure Claim where
  m : Nat
  n : Nat
  a : Nat
  b : Nat
  w : Nat
  proof : StepProof

def checkFloorRow (caps lbs : QTree) (m n a b w : Nat) : Bool :=
  let u := getLb lbs (m - 1) n a b
  Nat.blt (getCap caps (m - 1) n) u || Nat.beq w 0 || Nat.blt ((m - 1) * (w - 1)) (m * u)

def checkFloorCol (caps lbs : QTree) (m n a b w : Nat) : Bool :=
  checkFloorRow caps lbs n m b a w

theorem checkFloorRow_sound {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {m n a b w : Nat} (hm : 1 < m) (hok : checkFloorRow caps lbs m n a b w = true) :
    Bound m n a b w := by
  unfold checkFloorRow at hok
  dsimp only at hok
  simp only [Bool.or_eq_true, Nat.blt_eq] at hok
  rcases hok with (hinf | hw0) | havg
  · intro M R C u v h
    have hne : R ≠ [] := by intro h0; rw [h0] at u; simp at u; omega
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    have hxm : x ∈ R := by simp [hx]
    have hlenR : (R.erase x).length = m - 1 := by rw [List.length_erase_of_mem hxm, u]
    have hsub := h.restrict (List.erase_sublist (a := x)) (List.Sublist.refl _)
    have hlo := getLb_sound hlb (m - 1) n a b M (R.erase x) C hlenR v hsub
    have hhi := hcap (m - 1) n a b M (R.erase x) C hlenR v hsub
    omega
  · have : w = 0 := Nat.eq_of_beq_eq_true hw0
    subst this
    exact zeroBound
  · exact Bound.average (getLb_sound hlb (m - 1) n a b) hm havg

theorem checkFloorCol_sound {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {m n a b w : Nat} (hn : 1 < n) (hok : checkFloorCol caps lbs m n a b w = true) :
    Bound m n a b w :=
  (checkFloorRow_sound hcap hlb hn hok).flip

def checkEList (caps lbs : QTree) (m n a b lbRemR capRemR lbRemC capRemC : Nat) : Nat → List EProof → Bool
  | _, [] => true
  | e, ep :: rest =>
    checkEProof caps lbs m n a b e lbRemR capRemR lbRemC capRemC ep &&
    checkEList caps lbs m n a b lbRemR capRemR lbRemC capRemC (e + 1) rest

theorem checkEList_sound {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {M : Matrix} {R C : L} {m n a b e0 : Nat} {eps : List EProof}
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (u : R.length = m) (v : C.length = n) (h : Good M R C a b)
    (hok : checkEList caps lbs m n a b
      (getLb lbs (m - 1) n a b) (getCap caps (m - 1) n)
      (getLb lbs (n - 1) m b a) (getCap caps (n - 1) m) e0 eps = true)
    (hlo : e0 ≤ E M R C) (hhi : E M R C < e0 + eps.length) :
    False := by
  induction eps generalizing e0 with
  | nil => simp at hhi; omega
  | cons ep rest ih =>
    simp only [checkEList, Bool.and_eq_true] at hok
    by_cases heq : E M R C = e0
    · exact checkEProof_sound hcap hlb hm hn ha hb u v h heq hok.1
    · exact ih hok.2 (by omega) (by simp at hhi; omega)

def checkClaim (caps lbs : QTree) (c : Claim) : Bool :=
  Nat.blt 1 c.m && Nat.blt 1 c.n && Nat.blt 1 c.a && Nat.blt 1 c.b &&
  Nat.blt c.m 40 && Nat.blt c.n 40 && Nat.blt c.a 10 && Nat.blt c.b 10 &&
  match c.proof with
  | .avgRow => checkFloorRow caps lbs c.m c.n c.a c.b c.w
  | .avgCol => checkFloorCol caps lbs c.m c.n c.a c.b c.w
  | .bySteps useCol floor eps =>
    (if useCol then checkFloorCol caps lbs c.m c.n c.a c.b floor
     else checkFloorRow caps lbs c.m c.n c.a c.b floor) &&
    let stop := min c.w (getCap caps c.m c.n + 1)
    Nat.ble stop (floor + eps.length) &&
    let lbRemR := getLb lbs (c.m - 1) c.n c.a c.b
    let capRemR := getCap caps (c.m - 1) c.n
    let lbRemC := getLb lbs (c.n - 1) c.m c.b c.a
    let capRemC := getCap caps (c.n - 1) c.m
    checkEList caps lbs c.m c.n c.a c.b lbRemR capRemR lbRemC capRemC floor eps

theorem checkClaim_sound {caps lbs : QTree} (hcap : CapsValid caps) (hlb : LbsValid lbs)
    {c : Claim} (hok : checkClaim caps lbs c = true) :
    c.m < 40 ∧ c.n < 40 ∧ c.a < 10 ∧ c.b < 10 ∧ Bound c.m c.n c.a c.b c.w := by
  unfold checkClaim at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hok
  obtain ⟨hm1, hn1, ha1, hb1, hm40, hn40, ha10, hb10, hpr⟩ := hok
  refine ⟨hm40, hn40, ha10, hb10, ?_⟩
  cases hp : c.proof with
  | avgRow =>
    rw [hp] at hpr
    exact checkFloorRow_sound hcap hlb hm1 hpr
  | avgCol =>
    rw [hp] at hpr
    exact checkFloorCol_sound hcap hlb hn1 hpr
  | bySteps useCol floor eps =>
    rw [hp] at hpr
    dsimp only at hpr
    simp only [Bool.and_eq_true, Nat.ble_eq] at hpr
    obtain ⟨hfl, hstop, hlist⟩ := hpr
    have hfloor : Bound c.m c.n c.a c.b floor := by
      by_cases huc : useCol = true
      · simp only [huc, ↓reduceIte] at hfl
        exact checkFloorCol_sound hcap hlb hn1 hfl
      · simp only [huc] at hfl
        exact checkFloorRow_sound hcap hlb hm1 hfl
    intro M R C u v h
    have hElo : floor ≤ E M R C := hfloor M R C u v h
    have hEcap : E M R C ≤ getCap caps c.m c.n := hcap c.m c.n c.a c.b M R C u v h
    by_cases hlt : E M R C < c.w
    · exfalso
      have hlt' : E M R C < min c.w (getCap caps c.m c.n + 1) := by omega
      exact checkEList_sound hcap hlb (by omega) (by omega) (by omega) (by omega) u v h hlist hElo
        (Nat.lt_of_lt_of_le hlt' hstop)
    · omega

def runClaims (caps lbs : QTree) : List Claim → Option QTree
  | [] => some lbs
  | c :: rest =>
    if checkClaim caps lbs c then
      runClaims caps (QTree.set 9 lbs (lbKey c.m c.n c.a c.b) c.w) rest
    else none

theorem runClaims_sound {caps lbs lbs' : QTree} {claims : List Claim}
    (hcap : CapsValid caps) (hlb : LbsValid lbs)
    (hrun : runClaims caps lbs claims = some lbs') :
    LbsValid lbs' := by
  induction claims generalizing lbs with
  | nil =>
    simp [runClaims] at hrun
    exact hrun ▸ hlb
  | cons c rest ih =>
    simp only [runClaims] at hrun
    split at hrun
    · rename_i hok
      obtain ⟨hm, hn, ha, hb, hB⟩ := checkClaim_sound hcap hlb hok
      exact ih (lbsValid_set hlb hm hn ha hb hB) hrun
    · cases hrun

/-! ## Section 10: Bridge to Ramsey.lean (IsValidMatrix / BipartiteRamseyLe) -/

def verifyCert (capEntries : List (Nat × Nat × Nat)) (claims : List Claim)
    (m n a b w : Nat) : Bool :=
  match runCaps (.leaf 1000000) capEntries with
  | none => false
  | some caps =>
    match runClaims caps (.leaf 0) claims with
    | none => false
    | some lbs => Nat.ble w (getLb lbs m n a b)

theorem verifyCert_sound {capEntries : List (Nat × Nat × Nat)} {claims : List Claim}
    {m n a b w : Nat} (hok : verifyCert capEntries claims m n a b w = true) :
    Bound m n a b w := by
  unfold verifyCert at hok
  cases h1 : runCaps (.leaf 1000000) capEntries with
  | none => rw [h1] at hok; cases hok
  | some caps =>
    rw [h1] at hok
    dsimp only at hok
    have hcap := runCaps_sound capsValid_init h1
    cases h2 : runClaims caps (.leaf 0) claims with
    | none => rw [h2] at hok; cases hok
    | some lbs =>
      rw [h2] at hok
      dsimp only at hok
      have hlb := runClaims_sound hcap lbsValid_init h2
      have hle : w ≤ getLb lbs m n a b := Nat.ble_eq.mp hok
      intro M R C u v h
      exact Nat.le_trans hle (getLb_sound hlb m n a b M R C u v h)

theorem good_of_valid {m n a b : Nat} {M : Matrix} (h : IsValidMatrix m n a b M) :
    Good M (List.range m) (List.range n) a b := by
  refine ⟨List.nodup_range, List.nodup_range, ?_, ?_⟩
  · intro i hi k hk hne j hj l hl hij hil hkj hkl
    by_cases hjl : j = l
    · exact hjl
    · exfalso
      apply h.1
      refine ⟨[i, k], [j, l], ?_, ?_, ?_⟩
      · refine ⟨by simp [hne], rfl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hi
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hk
          · cases hx
      · refine ⟨by simp [hjl], rfl, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hj
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hl
          · cases hy
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hij
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact hil
            · cases hy
        · rcases List.mem_cons.mp hx with rfl | hx
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact hkj
            · rcases List.mem_cons.mp hy with rfl | hy
              · exact hkl
              · cases hy
          · cases hx
  · intro r c nr nc lr lc sr sc hblue
    exact h.2 ⟨r, c, ⟨nr, lr, sr⟩, ⟨nc, lc, sc⟩, hblue⟩

theorem unsat_of_bound {m n a b w : Nat} (hlt : m * n < w) (hB : Bound m n a b w) :
    ∀ M, ¬ IsValidMatrix m n a b M := by
  intro M hvalid
  have hg := good_of_valid hvalid
  have hlo := hB M (List.range m) (List.range n) List.length_range List.length_range hg
  have hhi := E_le_mul M (List.range m) (List.range n)
  rw [List.length_range, List.length_range] at hhi
  omega

theorem unsat_of_verifyCert {capEntries : List (Nat × Nat × Nat)} {claims : List Claim}
    {m n a b w : Nat} (hlt : m * n < w)
    (hok : verifyCert capEntries claims m n a b w = true) :
    ∀ M, ¬ IsValidMatrix m n a b M :=
  unsat_of_bound hlt (verifyCert_sound hok)

end FlowDual
