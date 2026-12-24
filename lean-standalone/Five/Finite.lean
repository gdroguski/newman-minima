module

public import Five.Cases

@[expose] public section

namespace Newman

def offsets : List ℤ := [2,4,6,8,10,12]
def pool (x y : ℤ) := ((List.range 84).map (fun n : ℕ => (n:ℤ)*2-83)).filter
  (fun u => decide (Allowed u x y))

def test (i j b d : ℤ) : Bool :=
  let g := (d-b)/j
  let c := b+g*i
  if d = b+g*j ∧ g%2 = 1 ∧ -(7*g) ≤ b ∧ d < 7*g ∧ Allowed c (-i) (j-i) then
    decide ((7*g,b,c,d) ∈ cases23)
  else true

set_option maxHeartbeats 6000000 in
private theorem exhaustive :
    (offsets.all fun i => offsets.all fun j => if i < j then
      (pool i j).all fun b => (pool (-j) (i-j)).all fun d => test i j b d
      else true) = true := by decide +kernel

lemma mem_offsets {i : ℤ} (hi : 0 < i) (h : i < 14) (he : i%2 = 0) : i ∈ offsets := by
  simp only [offsets,List.mem_cons,List.not_mem_nil]; omega

lemma mem_pool {u i j : ℤ} (hu : Odd u) (hi : i%2 = 0) (hj : j%2 = 0)
    (li : -12 ≤ i) (ui : i ≤ 12) (lj : -12 ≤ j) (uj : j ≤ 12)
    (ne : i ≠ j) (lo : -12 ≤ i-j) (up : i-j ≤ 12)
    (ok : Allowed u i j) : u ∈ pool i j := by
  have bound (x : ℤ) (dx : u ∣ x) (nx : x ≠ 0) (lx : -84 ≤ x) (ux : x ≤ 84) :
      u.natAbs ≤ 84 := by
    by_contra! h
    exact nx (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dx (by omega))
  have small : u.natAbs ≤ 84 := by
    rcases ok with p|p|p|⟨p,q⟩
    · exact bound _ p (by omega) (by omega) (by omega)
    · exact bound _ p (by omega) (by omega) (by omega)
    · exact bound _ p (by omega) (by omega) (by omega)
    · have h' := dvd_sub q p
      rw [show 7*(7-j)-7*(7-i) = 7*(i-j) by ring] at h'
      exact bound _ h' (by omega) (by omega) (by omega)
  rw [pool,List.mem_filter,decide_eq_true_iff,List.mem_map]
  have od := Int.odd_iff.mp hu
  exact ⟨⟨((u+83)/2).toNat,by rw [List.mem_range]; omega,by omega⟩,ok⟩

lemma eliminate {g b c d i j : ℤ} (h : Bad 0 (7*g) b c d)
    (og : Odd g) (ob : Odd b) (od : Odd d) (lb : -(7*g) ≤ b) (ud : d < 7*g)
    (ipos : 0 < i) (ij : i < j) (jhi : j < 14) (ei : i%2 = 0) (ej : j%2 = 0)
    (ec : c=b+g*i) (ed : d=b+g*j)
    (p : Allowed b i j) (q : Allowed c (-i) (j-i)) (r : Allowed d (-j) (i-j)) : False := by
  have mb := mem_pool ob ei ej (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) p
  have md := mem_pool od (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) r
  have e := List.all_eq_true.mp (List.all_eq_true.mp exhaustive i
    (mem_offsets ipos (by omega) ei)) j (mem_offsets (by omega) jhi ej)
  rw [ite_eq_left ij] at e
  have t := List.all_eq_true.mp (List.all_eq_true.mp e b mb) d md
  have quo : (d-b)/j = g := by
    rw [ed,add_sub_cancel_left,Int.mul_ediv_cancel _ (by omega : j ≠ 0)]
  unfold test at t
  simp only [quo,← ec] at t
  rw [ite_eq_left ⟨ed,Int.odd_iff.mp og,lb,ud,q⟩] at t
  apply close_cases h
  exact of_decide_eq_true t

#print axioms eliminate
end Newman
