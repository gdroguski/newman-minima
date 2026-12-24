module

public import ArcFresnel
public import Waves

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

@[simp] lemma turn_zero : turn 0 = 1 := by simp [turn]
@[simp] lemma turn_norm (t : ℝ) : ‖turn t‖ = 1 := E_norm _
lemma turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  rw [turn,turn,turn,mul_add,E_add]
lemma turn_neg (x : ℝ) : turn (-x) = conj (turn x) := by
  rw [turn,turn,mul_neg,E_neg]
lemma turn_sub (x y : ℝ) : turn (x-y) = turn x * conj (turn y) := by
  rw [sub_eq_add_neg,turn_add,turn_neg]
lemma turn_cont : Continuous turn := by unfold turn E;fun_prop

def rot := (2:ℂ)*π*Complex.I
lemma rot_norm : ‖rot‖ = 2*π := by
  simp [rot]

lemma turn_der {f : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt f a x) :
    HasDerivAt (fun t => turn (f t)) (rot*a*turn (f x)) x := by
  unfold turn E rot
  convert (((h.const_mul (2*π)).ofReal_comp.mul_const Complex.I).cexp) using 1
  push_cast;ring

lemma turn_lip (x y : ℝ) : ‖turn x - turn y‖ ≤ 2*π* |x-y| := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=turn) (f':=fun t => rot*(↑(1:ℝ):ℂ)*turn t)
    (fun t _ => (turn_der (hasDerivAt_id' t)).hasDerivWithinAt)
    (fun t _ => by simp [rot_norm]) (mem_univ _) (mem_univ _)

def slope (h s x : ℝ) (p f : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt f (h^2*s*(t-x)*p t) t

variable {a b h s x d R : ℝ} {p f : ℝ → ℝ}

lemma slope.cont (hf : slope h s x p f) : Continuous f :=
  continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)

def wave (p f : ℝ → ℝ) (t : ℝ) := (p t:ℂ) * turn (f t)

lemma wave_cont (pc : Continuous p) (fc : Continuous f) : Continuous (wave p f) :=
  (Complex.continuous_ofReal.comp pc).mul (turn_cont.comp fc)

lemma outside (ab : a ≤ b) (dp : 0 < d) (away : ∀ t ∈ Icc a b,d ≤ |t-x|)
    (pc : Continuous p) (hf : slope h s x p f) :
    2*π*h^2* |s| * ‖∫ t in a..b,wave p f t‖ ≤ 4/d := by
  have v := first ab dp away (turn_cont.comp hf.cont) pc
    (w:=rot*((h:ℂ)^2*s)) (by
      intro t
      convert turn_der (hf t) using 1 <;> try rfl
      simp only [Function.comp_apply]
      push_cast;ring) (fun _ _ => (turn_norm _).le)
  simp only [norm_mul,rot_norm,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at v
  rw [mul_assoc (2*π)];exact v

lemma scaled_out (ab : a ≤ b) (hp : 0<h) (sz : s≠0) (rp : 0<R)
    (away : ∀ t ∈ Icc a b,R/h ≤ |t-x|)
    (pc : Continuous p) (hf : slope h s x p f) :
    h * ‖∫ t in a..b,wave p f t‖ ≤ 2/(π* |s| *R) := by
  have v := outside ab (div_pos rp hp) away pc hf
  have sp := abs_pos.mpr sz
  field_simp at v ⊢
  linarith only [v]

lemma phase_err {η : ℝ} (ep : 0 < η) (dp : 0 < d)
    (hf : slope h s x p f) {t : ℝ} (ht : |t-x| ≤ d)
    (close : ∀ u, |u-x| ≤ d → |p u-p x| ≤ η) :
    |f t - (f x + h^2*s*p x*(t-x)^2/2)| ≤ h^2* |s| *d*η*d := by
  let z (u : ℝ) := f u - h^2*s*p x*(u-x)^2/2
  have der (u : ℝ) : HasDerivAt z (h^2*s*(u-x)*(p u-p x)) u := by
    unfold z
    convert (hf u).sub (((((hasDerivAt_id' u).sub_const x).pow 2).const_mul
      (h^2*s*p x)).div_const 2) using 1
    ring
  have bound (u : ℝ) (hu : u ∈ Icc (x-d) (x+d)) :
      ‖h^2*s*(u-x)*(p u-p x)‖ ≤ h^2* |s| *d*η := by
    have hu' : |u-x| ≤ d := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    gcongr;exact close _ hu'
  have u := (convex_Icc (x-d) (x+d)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (der y).hasDerivWithinAt) bound (x:=x) (y:=t)
    ⟨by linarith, by linarith⟩ ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  simp only [Real.norm_eq_abs] at u
  rw [show f t-(f x+h^2*s*p x*(t-x)^2/2)=z t-z x by unfold z;ring]
  exact u.trans (mul_le_mul_of_nonneg_left ht (by positivity))

#print axioms phase_err
end NewmanGeneral.Osc
