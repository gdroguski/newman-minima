module

public import ArcLocal

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {a b h s x d R : ℝ} {p f : ℝ → ℝ}

def phasor (s : ℝ) : ℂ := -(π:ℂ)*s*Complex.I
def quad (h s x P t : ℝ) := h^2*s*P*(t-x)^2/2

lemma rescale_formula (h s x t : ℝ) {P : ℝ} (pp : 0 ≤ P) :
    turn (quad h s x P t) =
     gauss (phasor s) ((t-x)*(h*Real.sqrt P)) := by
  unfold quad turn E gauss phasor
  rw [← Complex.ofReal_pow,mul_pow,mul_pow,Real.sq_sqrt pp]
  push_cast;congr 1;ring

lemma scaled_quad (hp : 0 < h) (s x R : ℝ) {P : ℝ} (pp : 0 < P) :
    (h:ℂ) * (∫ t in x-R/h..x+R/h,(P:ℂ)*turn (quad h s x P t)) =
      (Real.sqrt P:ℂ) *
        ∫ u in -(R*Real.sqrt P)..R*Real.sqrt P, gauss (phasor s) u := by
  simp_rw [rescale_formula _ _ _ _ pp.le]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_sub_right (fun v => gauss (phasor s) (v*(h*Real.sqrt P))) x,
    integral_comp_mul_right (gauss (phasor s)) (by positivity : h*Real.sqrt P ≠ 0)]
  rw [show (x-R/h-x)*(h*Real.sqrt P) = -(R*Real.sqrt P) by field_simp;ring,
    show (x+R/h-x)*(h*Real.sqrt P)=R*Real.sqrt P by field_simp;ring,
    Complex.real_smul]
  push_cast
  have sq : (Real.sqrt P:ℂ)^2 = P := by exact_mod_cast Real.sq_sqrt pp.le
  have cp : (Real.sqrt P:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pp).ne'
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp;rw [sq]

lemma phasor_size (s : ℝ) : ‖phasor s‖ = π* |s| := by
  simp [phasor]

lemma frozen_main (hp : 0 < h) (sz : s≠0) (rp : 0 < R) (x v : ℝ)
    {P : ℝ} (pp : 0 < P) :
    h * ‖(∫ t in x-R/h..x+R/h,(P:ℂ)*turn (v+quad h s x P t)) -
      turn v * ((Real.sqrt P:ℂ)/h * normal s)‖ ≤ 4/(π* |s| *R) := by
  have hpi : 0 < π* |s| := mul_pos Real.pi_pos (abs_pos.mpr sz)
  have nz : phasor s ≠ 0 := norm_pos_iff.mp ((phasor_size s).symm ▸ hpi)
  have b := gt_boundary (b:=phasor s) (by simp [phasor]) nz
    (show 0 < R*Real.sqrt P by positivity)
  have eq :
      (∫ t in x-R/h..x+R/h,(P:ℂ)*turn (v+quad h s x P t)) =
      turn v*(∫ t in x-R/h..x+R/h,(P:ℂ)*turn (quad h s x P t)) := by
    rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
    intro t _;dsimp; rw [turn_add];ring
  have hn : ‖(h:ℂ)‖=h := by simp [abs_of_pos hp]
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [eq,← mul_sub,norm_mul,turn_norm,one_mul,show ∀ z : ℂ, h * ‖z‖ = ‖(h:ℂ)*z‖ by intro z;rw [norm_mul,hn],mul_sub,scaled_quad hp s x R pp,
    show (h:ℂ)*((Real.sqrt P:ℂ)/h * normal s) = (Real.sqrt P:ℂ)*normal s by field_simp,
    ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg P)]
  rw [phasor_size] at b
  change π* |s| * ‖(∫ u in -(R*Real.sqrt P)..R*Real.sqrt P, gauss (phasor s) u)-normal s‖ ≤ _ at b
  rw [le_div_iff₀ (by positivity)] at b ⊢
  linarith only [b]

#print axioms frozen_main

end NewmanGeneral.Osc

