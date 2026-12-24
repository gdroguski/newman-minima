module

public import ArcStationary
public import ArcRealize

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {a b h s x d τ : ℝ} {f : ℝ → ℝ}

lemma prim_der {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (c : Continuous g) (a t : ℝ) :
    HasDerivAt (fun x => ∫ y in a..x, g y) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

lemma against {U U' W : ℝ → ℂ} {B : ℝ}
    (lt : a<b) (dc : ContinuousOn U' (Icc a b))
    (ud : ∀ t ∈ Icc a b, HasDerivAt U (U' t) t) (ub : ‖U b‖ ≤ 2)
    (dv : ∀ t ∈ Icc a b, ‖U' t‖ ≤ 14/(b-a))
    (wc : Continuous W) (_bp : 0 ≤ B)
    (pr : ∀ t ∈ Icc a b, ‖∫ x in a..t,W x‖ ≤ B) :
    ‖∫ t in a..b,U t*W t‖ ≤ 16*B := by
  let V (t : ℝ) := ∫ x in a..t, W x
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=U) (u':=U') (v:=V) (v':=W)
    (by rw [uIcc_of_le lt.le];exact ud) (fun t _ => prim_der wc _ _)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le lt.le];exact dc)) (wc.intervalIntegrable _ _)
  have bd : ‖∫ t in a..b,U' t*V t‖ ≤ 14*B := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=14/(b-a)*B) ?_)
    · rw [abs_of_pos (sub_pos.mpr lt)]
      have := sub_pos.mpr lt;exact le_of_eq (by field_simp)
    intro t ht
    have hu := uIoc_subset_uIcc ht
    rw [uIcc_of_le lt.le] at hu
    rw [norm_mul]
    exact mul_le_mul (dv t hu) (pr t hu) (norm_nonneg _) (by have := sub_pos.mpr lt;positivity)
  rw [eq,show V a = 0 from integral_same,mul_zero,sub_zero]
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul]
  have e := mul_le_mul ub (pr b (right_mem_Icc.mpr lt.le)) (norm_nonneg (V b)) (by norm_num)
  exact (add_le_add e bd).trans (le_of_eq (by ring))

lemma primitive_bound (hp : 0 < h) (sz : s≠0) (ab : a ≤ b)
    (hf : slope h s x (fun _ => 1) f) :
    ‖∫ t in a..b,(s:ℂ)*turn (f t)‖ ≤ 4*Real.sqrt |s|/h := by
  let y := Real.sqrt |s|
  have sp := abs_pos.mpr sz
  have yp : 0 < y := Real.sqrt_pos.mpr sp
  have y2 : |s|=y^2 := (Real.sq_sqrt sp.le).symm
  have t := crude hp (R:=1/y) (by positivity) sz continuous_const hf ab zero_le_one
    (by intros;norm_num)
  unfold seg wave at t
  simp only [Complex.ofReal_one,one_mul] at t
  rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [y2] at t
  have q : 2*(1/y)*1+4/(π*y^2*(1/y)) ≤ 4/y := by
    field_simp;linarith [Real.pi_gt_three]
  rw [le_div_iff₀ hp,y2]
  rw [Real.sqrt_sq yp.le]
  have e := (le_div_iff₀ yp).mp (t.trans q)
  linarith only [mul_le_mul_of_nonneg_right e yp.le]

lemma primitive_far (hp : 0<h) (sz : s≠0) (ab : a ≤ b)
    (hf : slope h s x (fun _ => 1) f) (dp : 0 < d)
    (far : ∀ t ∈ Icc a b, d ≤ |t-x|) :
    ‖∫ t in a..b,(s:ℂ)*turn (f t)‖ ≤ 2/(d*h^2) := by
  have sp := abs_pos.mpr sz
  have t := outside ab dp far continuous_const hf
  unfold wave at t
  simp only [Complex.ofReal_one,one_mul] at t
  rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [le_div_iff₀ dp] at t
  rw [le_div_iff₀ (by positivity)]
  have l := mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [Real.pi_gt_three])
    (show 0 ≤ 2*h^2* |s| *‖∫ t in a..b, turn (f t)‖*d by positivity)
  linarith only [l,t]

#print axioms primitive_bound

end NewmanGeneral.Osc

