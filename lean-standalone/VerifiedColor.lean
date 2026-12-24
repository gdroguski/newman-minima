module

public import DiscreteLaw
public import FlatSigns

@[expose] public section
open Finset Real
open Erdos228.Discrepancy
namespace NewmanGeneral

theorem colorLaw : ColorLaw := by
  classical
  intro J fj s g x L lp hx hg budget
  let v (j : J) (i : s) := g i.val j
  let z (i : s) := 2*x i.val-1
  have inside : InCube z := by
    intro i
    have := hx _ i.property
    unfold z;rw [abs_le];constructor <;> linarith
  have cap : (∑ _j : J, Real.exp (-L^2/196)) ≤ (Fintype.card s:ℝ)/16 := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] using budget
  obtain ⟨a,sg,bd⟩ := hasFullColoring_of_partialColoringPrinciple
    (fun I _ _ => Erdos228.EdgeWalk.partialColoringPrinciple I J)
    v z (fun _ => L) inside (fun _ => lp) cap
  let y (i : ℕ) := if h : i ∈ s then (a ⟨i,h⟩ + 1)/2 else 0
  refine ⟨y,?_,fun i hi => by simp [y,hi],?_⟩
  · intro i
    by_cases h : i ∈ s
    · rcases sg ⟨i,h⟩ with e|e <;> norm_num [y,h,e]
    · simp [y,h]
  · intro j
    have vn : ‖v j‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
      (fun i => by rw [Real.norm_eq_abs];exact hg _ i.property j)
    have h := (bd j).trans (mul_le_of_le_one_right (by positivity) vn)
    rw [Fintype.card_coe] at h
    have e : dot (a-z) (v j) = 2*(∑ i ∈ s,(y i-x i)*g i j) := by
      rw [← sum_attach,mul_sum]
      unfold dot
      apply sum_congr rfl
      intro i _
      simp only [Pi.sub_apply,z,v,y,dite_eq_left i.property]
      ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith [abs_nonneg (∑ i ∈ s,(y i-x i)*g i j)]
#print axioms colorLaw
end NewmanGeneral
