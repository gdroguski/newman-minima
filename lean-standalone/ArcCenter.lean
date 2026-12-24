module

public import ArcScale

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {a b h s x d R η : ℝ} {p f : ℝ → ℝ}

def seg (p f : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, wave p f t

lemma split_seg (pc : Continuous p) (fc : Continuous f) (a b l u : ℝ) :
    seg p f a b = seg p f l u + seg p f a l + seg p f u b := by
  have ci (a b : ℝ) : IntervalIntegrable (wave p f) volume a b :=
    (wave_cont pc fc).intervalIntegrable _ _
  unfold seg
  rw [add_comm _ (∫ t in a..l, wave p f t),
      integral_add_adjacent_intervals (ci a l) (ci l u),
      integral_add_adjacent_intervals (ci a u) (ci u b)]

lemma frozen_error (hp : 0 < h) (rp : 0 < R) (ep : 0<η) (pc : Continuous p)
    (hf : slope h s x p f) (pp : 0 < p x) (pu : p x ≤ 1)
    (close : ∀ t, |t-x| ≤ R/h → |p t-p x| ≤ η) :
    h * ‖seg p f (x-R/h) (x+R/h) -
         (∫ t in x-R/h..x+R/h,(p x:ℂ)*turn (f x+quad h s x (p x) t))‖ ≤
         (1 + 2*π* |s| *R^2)*η*(2*R) := by
  let M := (1+2*π* |s| *R^2)*η
  have r : 0 < R/h := div_pos rp hp
  have main (t : ℝ) (ht : |t-x| ≤ R/h) :
      ‖wave p f t - (p x:ℂ)*turn (f x+quad h s x (p x) t)‖ ≤ M := by
    let y := f x+quad h s x (p x) t
    have e : wave p f t - (p x:ℂ)*turn y =
        ((p t:ℂ)-p x)*turn (f t) + p x*(turn (f t)-turn y) := by unfold wave;ring
    have b : |f t-y| ≤ |s| *R^2*η := by
      apply (phase_err ep r hf ht close).trans
      exact le_of_eq (by field_simp)
    change ‖wave p f t - (p x:ℂ)*turn y‖ ≤ M
    rw [e];apply le_trans (norm_add_le _ _)
    rw [norm_mul,norm_mul,turn_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp]
    have w := (turn_lip (f t) y).trans (mul_le_mul_of_nonneg_left b (by positivity))
    exact (add_le_add (close _ ht) ((mul_le_of_le_one_left (norm_nonneg _) pu).trans w)).trans
      (le_of_eq (by unfold M;ring))
  have g : Continuous (fun t => (p x:ℂ)*turn (f x+quad h s x (p x) t)) :=
    continuous_const.mul (turn_cont.comp (by unfold quad;fun_prop))
  unfold seg
  rw [← intervalIntegral.integral_sub ((wave_cont pc hf.cont).intervalIntegrable _ _)
    (g.intervalIntegrable _ _)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M) ?_) hp.le)
  · rw [show x+R/h-(x-R/h)=2*R/h by ring,abs_of_pos (by positivity)]
    unfold M;exact le_of_eq (by field_simp)
  intro t ht
  have h' := uIoc_subset_uIcc ht
  rw [uIcc_of_le (by linarith : x-R/h ≤ x+R/h)] at h'
  exact main t (abs_le.mpr ⟨by linarith [h'.1],by linarith [h'.2]⟩)

def goal (h s x : ℝ) (p f : ℝ → ℝ) :=
  turn (f x)*((Real.sqrt (p x):ℂ)/h*normal s)

lemma near_center (hp : 0 < h) (rp : 0 < R) (sz : s≠0) (ep : 0<η)
    (pc : Continuous p) (hf : slope h s x p f) (pp : 0 < p x) (pu : p x ≤ 1)
    (left : a ≤ x-R/h) (right : x+R/h ≤ b)
    (close : ∀ t, |t-x| ≤ R/h → |p t-p x| ≤ η) :
    h * ‖seg p f a b - goal h s x p f‖ ≤
      (1+2*π* |s| *R^2)*η*(2*R) + 8/(π* |s| *R) := by
  have l := scaled_out left hp sz rp (fun t ht =>
    le_trans (by linarith [ht.2] : R/h ≤ -(t-x)) (neg_le_abs _)) pc hf
  have u := scaled_out right hp sz rp (fun t ht =>
    le_trans (by linarith [ht.1] : R/h ≤ t-x) (le_abs_self _)) pc hf
  have sm := frozen_error hp rp ep pc hf pp pu close
  have mid := frozen_main hp sz rp x (f x) pp
  let z := goal h s x p f
  have inner : h*‖seg p f (x-R/h) (x+R/h) - z‖ ≤
      (1+2*π* |s| *R^2)*η*(2*R) + 4/(π* |s| *R) := by
    apply le_trans _ (add_le_add sm mid)
    rw [← mul_add];exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hp.le
  let g := seg p f (x-R/h) (x+R/h)
  have e : seg p f a b - z = (g-z)+seg p f a (x-R/h)+seg p f (x+R/h) b := by
    rw [split_seg pc hf.cont a b (x-R/h) (x+R/h)]
    unfold g;ring
  change h*‖seg p f a b-z‖ ≤ _
  rw [e,show (8:ℝ)/(π* |s| *R)=4/(π* |s| *R)+2/(π* |s| *R)+2/(π* |s| *R) by ring,← add_assoc,← add_assoc]
  apply le_trans _ (add_le_add (add_le_add inner l) u)
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) hp.le

#print axioms near_center

end NewmanGeneral.Osc

