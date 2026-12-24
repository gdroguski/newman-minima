module

public import ArcCenter

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {a b h s x d R η : ℝ} {p f : ℝ → ℝ}

lemma crude (hp : 0 < h) (rp : 0 < R) (sz : s≠0)
    (pc : Continuous p) (hf : slope h s x p f) (ab : a ≤ b) (ep : 0 ≤ η)
    (small : ∀ t ∈ Icc a b, |t-x| ≤ R/h → |p t| ≤ η) :
    h * ‖seg p f a b‖ ≤ 2*R*η + 4/(π* |s| *R) := by
  have sp := abs_pos.mpr sz
  have easy : 2/(π* |s| *R) ≤ 2*R*η+4/(π* |s| *R) :=
    (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  by_cases left : b ≤ x-R/h
  · exact (scaled_out ab hp sz rp (fun t ht =>
      le_trans (by linarith [ht.2] : R/h ≤ -(t-x)) (neg_le_abs _)) pc hf).trans easy
  by_cases right : x+R/h ≤ a
  · exact (scaled_out ab hp sz rp (fun t ht =>
      le_trans (by linarith [ht.1] : R/h ≤ t-x) (le_abs_self _)) pc hf).trans easy
  let l := max a (x-R/h)
  let u := min b (x+R/h)
  have w : 0 < R/h := by positivity
  have al : a ≤ l := le_max_left _ _
  have xl : x-R/h ≤ l := le_max_right _ _
  have ub : u ≤ b := min_le_left _ _
  have xu : u ≤ x+R/h := min_le_right _ _
  have lu : l ≤ u := max_le (le_min ab (by linarith)) (le_min (by linarith) (by linarith))
  have L : h*‖seg p f a l‖ ≤ 2/(π* |s| *R) := by
    rcases le_total a (x-R/h) with t|t
    · have eq : l=x-R/h := max_eq_right t
      exact scaled_out al hp sz rp (fun z hz =>
        le_trans (by linarith [hz.2] : R/h ≤ -(z-x)) (neg_le_abs _)) pc hf
    rw [show l=a from max_eq_left t,seg,integral_same,norm_zero,mul_zero];positivity
  have U : h*‖seg p f u b‖ ≤ 2/(π* |s| *R) := by
    rcases le_total (x+R/h) b with t|t
    · have eq : u=x+R/h := min_eq_right t
      exact scaled_out ub hp sz rp (fun z hz =>
        le_trans (by linarith [hz.1] : R/h ≤ z-x) (le_abs_self _)) pc hf
    rw [show u=b from min_eq_left t,seg,integral_same,norm_zero,mul_zero];positivity
  have mid : h*‖seg p f l u‖ ≤ 2*R*η := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_of_norm_le_const (C:=η) ?_) hp.le)
    · rw [abs_of_nonneg (sub_nonneg.mpr lu)]
      have z : h*(u-l) ≤ 2*R := by
        have := (le_div_iff₀ hp).mp (show (u-l)/2 ≤ R/h by linarith)
        linarith
      linarith only [mul_le_mul_of_nonneg_right z ep]
    intro t ht
    have d := uIoc_subset_uIcc ht
    rw [uIcc_of_le lu] at d
    rw [wave,norm_mul,turn_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact small t ⟨al.trans d.1,d.2.trans ub⟩
      (abs_le.mpr ⟨by linarith [d.1],by linarith [d.2]⟩)
  rw [split_seg pc hf.cont a b l u]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hp.le)
  rw [show (4:ℝ)/(π* |s| *R)=2/(π* |s| *R)+2/(π* |s| *R) by ring]
  linarith only [mid,L,U]

lemma edge (hp : 0 < h) (rp : 0 < R) (sz : s≠0) (ep : 0 < η) (ab : a ≤ b)
    (pc : Continuous p) (hf : slope h s x p f)
    (pa : |p a| ≤ η) (pb : |p b| ≤ η)
    (far : ¬(a ≤ x-R/h ∧ x+R/h ≤ b))
    (close : ∀ z ∈ Icc a b, ∀ t, |t-z| ≤ 2*(R/h) → |p t-p z| ≤ η) :
    h * ‖seg p f a b‖ ≤ 2*R*(2*η) + 4/(π* |s| *R) ∧
      (x ∈ Icc a b → |p x| ≤ 2*η) := by
  have low (t : ℝ) (ht : t ∈ Icc a b) (ht' : |t-x| ≤ R/h) : |p t| ≤ 2*η := by
    have q := abs_le.mp ht'
    push Not at far
    rcases lt_or_ge (x-R/h) a with e|e
    · have b1 := close a (left_mem_Icc.mpr ab) t
        (by rw [abs_le];constructor <;> linarith [ht.1])
      linarith [abs_sub_abs_le_abs_sub (p t) (p a)]
    have b1 := close b (right_mem_Icc.mpr ab) t
      (by rw [abs_le];constructor <;> linarith [ht.2,far e])
    linarith [abs_sub_abs_le_abs_sub (p t) (p b)]
  exact ⟨crude hp rp sz pc hf ab (by positivity) low,
    fun hx => low x hx (by rw [sub_self,abs_zero];positivity)⟩

#print axioms edge

end NewmanGeneral.Osc

