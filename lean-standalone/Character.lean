module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A coefficient estimate for finite exponential sums with real frequencies.
Only two-point averages are used. -/
noncomputable section
namespace NewmanGeneral
open Finset Real Complex
open scoped ComplexConjugate

def E (x : ℝ) : ℂ := Complex.exp (↑x * I)
@[simp] lemma E_zero : E 0 = 1 := by simp [E]
@[simp] lemma E_norm (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
lemma E_add (x y : ℝ) : E (x+y) = E x * E y := by simp [E, add_mul, Complex.exp_add]
lemma E_neg (x : ℝ) : E (-x) = conj (E x) := by simp [E, ← Complex.exp_conj]
lemma E_pi : E π = -1 := Complex.exp_pi_mul_I

variable {J : Type} [Fintype J]

def series (u : J → ℝ) (c : J → ℂ) (t : ℝ) : ℂ :=
  ∑ j, c j * E (u j*t)

private lemma zero_bound (s : Finset J) (u : J → ℝ) (c : J → ℂ) (B : ℝ)
    (out : ∀ j ∉ s, u j ≠ 0 → c j = 0)
    (hb : ∀ t, ‖series u c t‖ ≤ B) :
    ‖∑ j with u j = 0, c j‖ ≤ B := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    have e : (∑ j with u j = 0, c j) = series u c 0 := by
      simp only [series,mul_zero,E_zero,mul_one,sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · exact (out j (notMem_empty _) h).symm
    rw [e]; exact hb 0
  | @insert i s hi ih =>
    by_cases h : u i = 0
    · apply ih c _ hb
      intro j hj ne
      exact out j (by simp [hj, show j ≠ i by intro e; exact ne (e ▸ h)]) ne
    let d := π / u i
    let c' (j : J) := c j * (1 + E (u j*d)) / 2
    have kill : ∀ j ∉ s, u j ≠ 0 → c' j = 0 := by
      intro j hj ne
      by_cases ji : j = i
      · subst j
        simp [c', d, mul_div_cancel₀ _ h, E_pi]
      · simp [c',out j (by simp [ji,hj]) ne]
    have bound (t : ℝ) : ‖series u c' t‖ ≤ B := by
      have e : series u c' t = (series u c t + series u c (t+d))/2 := by
        unfold series
        rw [← sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_add,E_add]
        dsimp [c'];ring
      rw [e,norm_div,Complex.norm_ofNat]
      linarith [norm_add_le (series u c t) (series u c (t+d)),hb t,hb (t+d)]
    have eq : (∑ j with u j = 0, c j) = ∑ j with u j = 0, c' j := by
      refine sum_congr rfl fun j hj => ?_
      have z := (mem_filter.mp hj).2
      simp only [c',z,zero_mul,E_zero]; ring
    rw [eq]; exact ih c' kill bound

theorem coefficient_bound (u : J → ℝ) (c : J → ℂ) (B r : ℝ)
    (hb : ∀ t, ‖series u c t‖ ≤ B) :
    ‖∑ j with u j = r, c j‖ ≤ B := by
  have b (t : ℝ) : ‖series (fun j => u j - r) c t‖ ≤ B := by
    have e : series (fun j => u j - r) c t = series u c t * E (-(r*t)) := by
      simp only [series,Finset.sum_mul,sub_eq_add_neg,add_mul,neg_mul,E_add,mul_assoc]
    rw [e,norm_mul,E_norm,mul_one]
    exact hb t
  simpa only [sub_eq_zero] using zero_bound univ (fun j => u j - r) c B
    (by intro j hj; exact (hj (mem_univ _)).elim) b

/-- Frequency coincidences may merge, and need never split. -/
theorem merge_bound (u v : J → ℝ) (c : J → ℂ) (B t : ℝ)
    (h : ∀ i j, u i = u j → v i = v j)
    (hb : ∀ s, ‖series u c s‖ ≤ B) :
    ‖series v c t‖ ≤ ((univ.image u).card:ℝ) * B := by
  classical
  let T := univ.image u
  have part : series v c t = ∑ r ∈ T, ∑ j with u j = r, c j * E (v j*t) := by
    exact (sum_fiberwise_of_maps_to (s:=univ) (t:=T) (g:=u)
      (fun i _ => mem_image_of_mem u (mem_univ i)) _).symm
  rw [part]
  apply le_trans (norm_sum_le _ _)
  have each (r : ℝ) (hr : r ∈ T) : ‖∑ j with u j = r, c j * E (v j*t)‖ ≤ B := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    have e : (∑ j with u j = u i, c j * E (v j*t)) =
        (∑ j with u j = u i, c j) * E (v i*t) := by
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [h j i (mem_filter.mp hj).2]
    rw [e,norm_mul,E_norm,mul_one]
    exact coefficient_bound u c B _ hb
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul T _ B each

#print axioms merge_bound
end NewmanGeneral
