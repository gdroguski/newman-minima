module

public import Auxiliary

@[expose] public section
noncomputable section
namespace NewmanGeneral.Seed
open Finset Real

variable {I J : Type} [Fintype I] [Fintype J]

private lemma nonneg_coeff [DecidableEq (I → ℤ)] (S : Finset J)
    (v : J → I → ℤ) (c : J → ℝ)
    (nn : ∀ x, 0 ≤ value v c x)
    (out : ∀ i ∉ S, v i ≠ 0 → c i = 0) : 0 ≤ ∑ j with v j = 0, c j := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty =>
    have e : (∑ j with v j = 0, c j) = value v c 0 := by
      rw [sum_filter,value]
      apply sum_congr rfl
      intro i _
      by_cases h : v i = 0
      · simp [h,phase]
      · simp [h,out _ (notMem_empty _) h]
    rw [e];exact nn _
  | @insert j S hj ih =>
    by_cases h : v j = 0
    · exact ih c nn fun i hi e => out i (by simp [hi,show i ≠ j by intro w;exact e (w ▸ h)]) e
    obtain ⟨i,hi⟩ : ∃ i,v j i ≠ 0 := by
      by_contra! e
      exact h (funext e)
    let y : I → ℝ := Pi.single i ((π/2) / (v j i:ℝ))
    have z : phase (v j) y = π/2 := by
      have nz : (v j i:ℝ) ≠ 0 := by exact_mod_cast hi
      simp only [phase,y,Pi.single_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
      rw [mul_div_cancel₀ _ nz]
    let c' (k : J) := c k * Real.cos (phase (v k) y)
    have out' (k : J) (hk : k ∉ S) (ne : v k ≠ 0) : c' k = 0 := by
      by_cases kj : k=j
      · subst k;simp [c',z]
      · simp [c',out _ (by simp [kj,hk]) ne]
    have nn' (x : I → ℝ) : 0 ≤ value v c' x := by
      have eq : 2*value v c' x = value v c (x+y) + value v c (x-y) := by
        unfold value
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        have p : phase (v k) (x+y) = phase (v k) x + phase (v k) y := by
          simp [phase,mul_add,sum_add_distrib]
        have m : phase (v k) (x-y) = phase (v k) x - phase (v k) y := by
          simp [phase,mul_sub,sum_sub_distrib]
        rw [p,m,Real.cos_add,Real.cos_sub];unfold c';ring
      linarith [nn (x+y),nn (x-y)]
    have e : (∑ k with v k = 0, c k) = ∑ k with v k = 0, c' k := by
      apply sum_congr rfl
      intro k hk
      simp [c',(mem_filter.mp hk).2,phase]
    rw [e];exact ih c' nn' out'

lemma energy_cap {a b : ℝ} (ab : a*b=1) {v : J → I → ℤ} {c : J → ℝ}
    (free : Free v) (range : ∀ x, -a ≤ value v c x ∧ value v c x ≤ b) : energy c ≤ 1 := by
  classical
  have h : 0 ≤ aggregate v c a b 0 := by
    apply nonneg_coeff univ (index v) (factor c a b)
    · intro x
      have e := raw v c a b x 0
      simp only [zero_add,Real.cos_zero,mul_one] at e
      unfold value;rw [e]
      nlinarith [(range x).1,(range x).2,
         mul_nonneg (show 0 ≤ value v c x+a by linarith [(range x).1])
           (sub_nonneg.mpr (range x).2)]
    · intro i hi; exact (hi (mem_univ _)).elim
  rw [aggregate_zero _ _ _ free] at h;linarith

end NewmanGeneral.Seed
