module

public import CyclicFlat

@[expose] public section

/-! A common quadratic phase for the rows. No primality of the cycle lengths is required. -/
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset Seed

variable {I J : Type} [Fintype I] [Fintype J]

def dot (a v : I → ℤ) := ∑ i, a i*v i

omit [Fintype J] in
lemma dot_avoid (a : J → I → ℤ) (s : Finset J) (good : (I → ℤ) → Prop)
    (zero : good 0) (add : ∀ u v : I → ℤ, good u → good v → ∀ t : ℤ,
      good (fun i => u i + t*v i))
    (ok : ∀ j ∈ s, ∃ v, good v ∧ dot (a j) v ≠ 0) :
    ∃ g, good g ∧ ∀ j ∈ s, dot (a j) g ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,zero,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨u,hu,old⟩ := ih (fun i h => ok i (mem_insert_of_mem h))
    obtain ⟨v,hv,nz⟩ := ok j (mem_insert_self ..)
    let T := 1+∑ i ∈ insert j s, |dot (a i) u|
    refine ⟨_,add u v hu hv T,?_⟩
    intro i hi
    have d : dot (a i) (fun k => u k + T*v k) = dot (a i) u + T * dot (a i) v := by
      simp only [dot, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    rw [d]
    by_cases q : dot (a i) v = 0
    · have h : i ≠ j := by rintro rfl; contradiction
      rw [q,mul_zero,add_zero]
      exact old i ((mem_insert.mp hi).resolve_left h)
    have h : |dot (a i) u| < T := by
      have := single_le_sum (f:=fun i => |dot (a i) u|) (fun i _ => abs_nonneg _) hi
      unfold T; omega
    intro z
    have t : |dot (a i) u| = |T| * |dot (a i) v| := by
      rw [← abs_mul,show T*dot (a i) v = - dot (a i) u by omega,abs_neg]
    have n : 1 ≤ |dot (a i) v| := Int.add_one_le_of_lt (abs_pos.mpr q)
    linarith [le_abs_self T,mul_le_mul_of_nonneg_left n (abs_nonneg T)]

lemma directions {a : J → I → ℤ} (fr : Free a) :
    (∃ g, ∀ i, dot (a i) g ≠ 0) ∧
    ∃ v : J → I → ℤ, (∀ j, dot (a j) (v j) = 0) ∧ ∀ j i, i ≠ j → dot (a i) (v j) ≠ 0 := by
  classical
  constructor
  · have e := dot_avoid a univ (fun _ => True) trivial (by intros; trivial)
    obtain ⟨g,_,hg⟩ := e (by
      intro i _
      obtain ⟨l,hl⟩ := fr.1 i
      exact ⟨Pi.single l 1,trivial, by simp [dot,Pi.single_apply,mul_ite,hl]⟩)
    exact ⟨g,fun i => hg i (mem_univ _)⟩
  have one (j : J) : ∃ v, dot (a j) v = 0 ∧ ∀ i, i ≠ j → dot (a i) v ≠ 0 := by
    have add (u v : I → ℤ) (hu : dot (a j) u = 0) (hv : dot (a j) v = 0) (t : ℤ) :
        dot (a j) (fun l => u l+t*v l) = 0 := by
      unfold dot at *
      simp only [mul_add,sum_add_distrib,hu,zero_add]
      rw [show (∑ l, a j l * (t * v l)) = t*(∑ l,a j l*v l) by
           rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,hv,mul_zero]
    obtain ⟨v,hv,h⟩ := dot_avoid a (univ.erase j) (fun v => dot (a j) v = 0)
      (by simp [dot]) add (by
        intro i hi
        obtain ⟨s,t,ne⟩ := fr.2 i j (mem_erase.mp hi).1
        let w : I → ℤ := Pi.single s (a j t) - Pi.single t (a j s)
        have eq (k : J) : dot (a k) w = a k s*a j t-a k t*a j s := by
          simp [w,dot,Pi.single_apply,mul_ite,mul_sub,sum_sub_distrib]
        exact ⟨w,by rw [eq];ring,by rw [eq,sub_ne_zero];exact ne⟩)
    exact ⟨v,hv,fun i hi => h i (by simp [hi])⟩
  choose v hv hh using one
  exact ⟨v,hv,hh⟩

def total (p : J → ℕ) := ∏ j, p j
def order [DecidableEq J] (p : J → ℕ) (i : J) := ∏ j ∈ univ.erase i, p j

lemma order_mul [DecidableEq J] (p : J → ℕ) (i : J) : order p i * p i = total p :=
  prod_erase_mul _ _ (mem_univ i)

lemma order_pos [DecidableEq J] {p : J → ℕ} (pp : ∀ i, 0 < p i) (i : J) :
    0 < order p i := prod_pos (fun j _ => pp j)

omit [Fintype I] [Fintype J] in
lemma unit_int {n : ℕ} (x : ℤ) (cop : IsCoprime x (n:ℤ)) : IsUnit (x : ZMod n) := by
  have h := cop.map (Int.castRingHom (ZMod n))
  simp only [map_natCast,Int.coe_castRingHom,ZMod.natCast_self] at h
  exact h.isUnit_of_dvd (dvd_zero _)

omit [Fintype I] [Fintype J] in
lemma center_cop [DecidableEq J] (p : J → ℕ) (s : Finset J) (x : J → ℤ)
    (cop : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → IsCoprime (p j:ℤ) (p k:ℤ))
    (nz : ∀ j ∈ s, IsCoprime (x j) (p j:ℤ)) :
    IsCoprime (∑ j ∈ s, x j * ∏ l ∈ s.erase j, (p l:ℤ)) (∏ j ∈ s, (p j:ℤ)) := by
  apply IsCoprime.prod_right
  intro j hj
  have h := (nz j hj).mul_left (IsCoprime.prod_left (t:=s.erase j) (s:=fun l => (p l:ℤ))
    (fun k hk => cop k (mem_erase.mp hk).2 j hj (mem_erase.mp hk).1))
  have rest : (p j : ℤ) ∣ ∑ k ∈ s.erase j, x k * ∏ l ∈ s.erase k, (p l:ℤ) := by
    apply dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm,hj⟩)) _
  obtain ⟨t,ht⟩ := rest
  rw [← sum_erase_add _ _ hj,ht,add_comm]
  exact h.add_mul_left_left t

#print axioms directions
#print axioms center_cop
end NewmanGeneral.FiniteWave
