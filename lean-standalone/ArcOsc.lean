module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral
open scoped Topology Interval

/-- On any interval away from the stationary point, the Jacobian p
cancels the identical factor in the derivative of the chirp. -/
theorem first {a b x d : ℝ} (ab : a ≤ b) (dp : 0 < d)
    (away : ∀ t ∈ Icc a b, d ≤ |t-x|)
    {G : ℝ → ℂ} {p : ℝ → ℝ} {w : ℂ}
    (gp : Continuous G) (pc : Continuous p)
    (gd : ∀ t : ℝ, HasDerivAt G (w*(t-x:ℝ)*p t*G t) t)
    (mg : ∀ t ∈ Icc a b, ‖G t‖ ≤ 1) :
    ‖w‖ * ‖∫ t in a..b,(p t:ℂ)*G t‖ ≤ 4/d := by
  let v (t : ℝ) := (t-x)⁻¹
  have nz (t : ℝ) (ht : t ∈ Set.uIcc a b) : t-x ≠ 0 :=
    abs_pos.mp (dp.trans_le (away t (by rwa [uIcc_of_le ab] at ht)))
  have der (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt v (-(v t)^2) t := by
    simpa [v, inv_pow,div_eq_mul_inv] using!
      (((hasDerivAt_id' t).sub_const x).inv (nz t ht))
  have vc : ContinuousOn v (Set.uIcc a b) :=
    fun t ht => (der t ht).continuousAt.continuousWithinAt
  have vi : IntervalIntegrable (fun t => (v t)^2) volume a b :=
    (vc.pow 2).intervalIntegrable
  have vi' : IntervalIntegrable (fun t => (↑(-(v t)^2):ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn (vc.pow 2).neg).intervalIntegrable
  have mean : (∫ t in a..b, (v t)^2) = v a - v b := by
    have e := integral_eq_sub_of_hasDerivAt der vi.neg
    rw [intervalIntegral.integral_neg] at e
    linarith
  have bd (t : ℝ) (ht : t ∈ Icc a b) : |v t| ≤ 1/d := by
    unfold v;rw [abs_inv,← one_div];exact one_div_le_one_div_of_le dp (away t ht)
  have bd' (t : ℝ) (ht : t ∈ Icc a b) : ‖(v t:ℂ)*G t‖ ≤ 1/d := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mg t ht)).trans (bd t ht)
  have e := integral_mul_deriv_eq_deriv_mul
    (u:=fun t => (v t:ℂ)) (u':=fun t => (↑(-(v t)^2):ℂ))
    (v:=G) (v':=fun t => w*(t-x:ℝ)*p t*G t)
    (fun t ht => (der t ht).ofReal_comp) (fun t _ => gd t) vi'
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have eq : w * (∫ t in a..b,(p t:ℂ)*G t) =
      (∫ t in a..b,(v t:ℂ)*(w*(t-x:ℝ)*p t*G t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have h : (t:ℂ)-x≠0 := by exact_mod_cast nz t ht
    unfold v;push_cast;field_simp
  have tail : ‖∫ t in a..b,(↑(-(v t)^2):ℂ)*G t‖ ≤ (∫ t in a..b,(v t)^2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ab ?_ vi
    filter_upwards with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (mg t (Ioc_subset_Icc_self ht))
  rw [← norm_mul,eq,e]
  rw [mean] at tail
  have A := left_mem_Icc.mpr ab
  have B := right_mem_Icc.mpr ab
  apply le_trans (norm_sub_le _ _)
  apply le_trans (add_le_add (norm_sub_le _ _) tail)
  rw [show (4:ℝ)/d = 4*(1/d) by ring]
  linarith only [bd' a A,bd' b B,(abs_le.mp (bd a A)).2,(abs_le.mp (bd b B)).1]
#print axioms first
end NewmanGeneral.Osc
