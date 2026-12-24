module

public import ArcOsc
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral Complex
open scoped Topology Interval

def gauss (b : ℂ) (t : ℝ) := Complex.exp (-b*(t:ℂ)^2)

lemma g_cont (b : ℂ) : Continuous (gauss b) := by unfold gauss;fun_prop

lemma g_norm (b : ℂ) (hb : 0 ≤ b.re) (t : ℝ) : ‖gauss b t‖ ≤ 1 := by
  rw [gauss,norm_cexp_neg_mul_sq,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simpa) (sq_nonneg _)

lemma g_der (b : ℂ) (t : ℝ) :
    HasDerivAt (gauss b) ((-2*b)*(t:ℂ)*gauss b t) t := by
  unfold gauss
  convert (((hasDerivAt_id' t).ofReal_comp.pow 2).const_mul (-b)).cexp using 1
  simp only [Pi.pow_apply];push_cast; ring

lemma gt_tail {b : ℂ} (hb : 0 ≤ b.re) {l r R : ℝ} (lr : l ≤ r)
    (rp : 0 < R) (away : ∀ t ∈ Icc l r, R ≤ |t|) :
    2*‖b‖ * ‖∫ t in l..r, gauss b t‖ ≤ 4/R := by
  have t := first lr rp (x:=0) (by simpa using away) (g_cont b)
    (p:=fun _ => 1) (w:= -2*b) continuous_const
    (by intro t;simpa using g_der b t) (fun t _ => g_norm b hb t)
  simpa [norm_mul] using t

lemma gt_center {b : ℂ} (hb : 0 < b.re) {R : ℝ} (rp : 0 < R) :
    ‖b‖ * ‖(∫ t in -R..R,gauss b t) - (π/b)^(1/2:ℂ)‖ ≤ 4/R := by
  have conv : Tendsto (fun u : ℝ => ∫ t in -u..u, gauss b t) atTop
      (𝓝 ((π/b)^(1/2:ℂ))) := by
    rw [← integral_gaussian_complex hb]
    exact intervalIntegral_tendsto_integral (integrable_cexp_neg_mul_sq hb)
      tendsto_neg_atTop_atBot tendsto_id
  apply le_of_tendsto ((tendsto_const_nhds.sub conv).norm.const_mul ‖b‖)
  filter_upwards [eventually_ge_atTop R] with u hu
  have left := gt_tail hb.le (neg_le_neg hu) rp (by
    intro t ht; exact (le_neg.mpr ht.2).trans (neg_le_abs _))
  have right := gt_tail hb.le hu rp (fun t ht => ht.1.trans (le_abs_self _))
  have gi (a c : ℝ) : IntervalIntegrable (gauss b) volume a c := (g_cont b).intervalIntegrable _ _
  have eq : (∫ t in -R..R,gauss b t) - (∫ t in -u..u,gauss b t) =
       -((∫ t in -u..-R,gauss b t)+(∫ t in R..u,gauss b t)) := by
    rw [← integral_add_adjacent_intervals (gi (-u) (-R)) (gi (-R) u),
      ← integral_add_adjacent_intervals (gi (-R) R) (gi R u)]
    abel
  rw [eq,norm_neg]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg b)).trans (by linarith)

lemma gt_boundary {b : ℂ} (hb : b.re = 0) (nz : b ≠ 0) {R : ℝ} (rp : 0 < R) :
    ‖b‖ * ‖(∫ t in -R..R,gauss b t) - (π/b)^(1/2:ℂ)‖ ≤ 4/R := by
  let v (x : ℝ) := (x : ℂ)+b
  have sm : π/b ∈ Complex.slitPlane := by
    right
    have bi : b.im ≠ 0 := by
      intro bx;apply nz;exact Complex.ext (by simpa) (by simpa)
    rw [Complex.div_im];simp
    exact ⟨bi,nz⟩
  have tv : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 b) := by
    have t : Continuous v := by unfold v;fun_prop
    simpa [v] using (t.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto
  have tt : Continuous (fun x : ℂ => ∫ t in -R..R, gauss x t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=gauss) (by unfold Function.uncurry gauss;fun_prop) _ _
  have conv := tv.norm.mul (((tt.tendsto b).comp tv).sub
    ((tendsto_const_nhds.div tv nz).cpow (tendsto_const_nhds (x:=(1/2:ℂ))) sm)).norm
  refine le_of_tendsto conv ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact gt_center (b:=v x) (by simpa [v,hb] using hx) rp

def normal (s : ℝ) := ((π:ℂ) / (-(π:ℂ)*s*Complex.I))^(1/2:ℂ)

lemma normal_size {s : ℝ} (nz : s ≠ 0) : ‖normal s‖ * Real.sqrt |s| = 1 := by
  have nn : (0:ℝ) < |s| := abs_pos.mpr nz
  have hp := Real.pi_pos
  unfold normal
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast;rfl, Complex.norm_cpow_real,← Real.sqrt_eq_rpow,
      norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,← Real.sqrt_mul (by positivity)]
  convert Real.sqrt_one using 2; field_simp
#print axioms gt_boundary
#print axioms normal_size
end NewmanGeneral.Osc
