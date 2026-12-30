module

public import Ramsey
public import BR26Lower

@[expose] public section

set_option maxHeartbeats 100000000
set_option maxRecDepth 4096

namespace Witness24
open MaskSearch

def matrix : Matrix := fun i j => [0,1,3,11,20].contains ((j+24-i)%24)
def row (i : Nat) : Nat :=
  [15726580,14675945,12574675,8372135,16744270,16711325,16645435,16513655,
   16250095,15722975,14668735,12560255,8343295,16686590,16595965,16414715,
   16052215,15327215,13877215,10977215,5177215,10354430,3931645,7863290][i]?.getD 0

theorem masks : (List.range 24).all (fun i =>
    (List.range 24).all fun j => (row i).testBit j == !matrix i j) := by decide +kernel

def rot (a i : Nat) := (i+23-a)%24

theorem rotate {s k a} (ha : a < 24) (hs : Selection 24 k s) :
    Selection 24 k (s.map (rot a)) := by
  refine ⟨?_,by simp [hs.2.1],?_⟩
  · obtain ⟨nd,len,sub⟩ := hs
    clear len
    induction s with
    | nil => simp
    | cons i s ih =>
      obtain ⟨ni,ns⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_,ih ns (fun _ h => sub (List.mem_cons_of_mem _ h))⟩
      intro mem
      obtain ⟨j,hj,e⟩ := List.mem_map.mp mem
      have := List.mem_range.mp (sub (List.mem_cons_of_mem i hj))
      have := List.mem_range.mp (sub (by simp : i ∈ i::s))
      unfold rot at e
      have : j = i := by omega
      exact ni (this ▸ hj)
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (Nat.mod_lt _ (by decide))

theorem redOK : redCheck 24 matrix := by decide +kernel
theorem blueOK : scan row 6 23 6 (row 23) := by decide +kernel

theorem noBlue : ¬ Box 24 24 7 7 matrix false := by
  rintro ⟨R,C,hr,hc,all⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil R (show R ≠ [] by
    intro e; have := hr.2.1; simp [e] at this)
  have alt := List.mem_range.mp (hr.2.2 ha)
  have r := rotate alt hr
  have c := rotate alt hc
  have hit : 23 ∈ R.map (rot a) := List.mem_map.mpr ⟨a,ha,by unfold rot; omega⟩
  have bits : ∀ i ∈ R.map (rot a), ∀ j ∈ C.map (rot a), (row i).testBit j := by
    intro i hi j hj
    have e := beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp masks i (r.2.2 hi)) j (c.2.2 hj))
    rw [e]
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp (hr.2.2 hx)
    have := List.mem_range.mp (hc.2.2 hy)
    have eq : (rot a y+24-rot a x)%24 = (y+24-x)%24 := by unfold rot; omega
    have z := all x hx y hy
    unfold matrix at *
    rw [eq,z]; rfl
  have sel : Selection 23 6 ((R.map (rot a)).erase 23) := by
    refine ⟨r.1.erase _,by rw [List.length_erase_of_mem hit,r.2.1],?_⟩
    intro i hi
    have := List.mem_range.mp (r.2.2 (List.erase_subset hi))
    have ne : i ≠ 23 := by intro e; subst i; exact r.1.not_mem_erase hi
    exact List.mem_range.mpr (by omega)
  have le := sound blueOK sel c.1 (bits 23 hit) (fun i hi => bits i (List.erase_subset hi))
  have := c.2.1
  omega
end Witness24

theorem br_2_7_ge_25 : BipartiteRamseyGe 7 25 :=
  MaskSearch.lower (MaskSearch.red Witness24.redOK) Witness24.noBlue

#print axioms br_2_7_ge_25
