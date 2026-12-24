module

public import ArcSymbol

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {a b : ℝ} {w A L L' G : ℝ → ℂ}

/-- One step, including the boundary term. -/
lemma integrate_once (o : Outer) (ab : a ≤ b)
    (lc : ContinuousOn L' (Icc a b))
    (ld : ∀ t ∈ Icc a b, HasDerivAt L (L' t) t)
    (wc : Continuous w) (gc : Continuous G)
    (gd : ∀ t, HasDerivAt G ((o.D:ℂ)*o.V t*w t*G t) t)
    (eq : ∀ t ∈ Icc a b, L t*o.V t*w t = A t) :
    (o.D:ℂ) * (∫ t in a..b,A t * G t) =
       L b*G b - L a*G a - ∫ t in a..b,L' t*G t := by
  have vc : Continuous o.V := continuous_iff_continuousAt.mpr fun t => (o.vder t).continuousAt
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=L) (u':=L') (v:=G) (v':=fun t => (o.D:ℂ)*o.V t*w t*G t)
    (by rw [uIcc_of_le ab]; exact ld) (fun t _ => gd t)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ab];exact lc))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← e,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ab]
  intro t ht
  dsimp only
  rw [← eq t ht];ring

/-- Two steps yield a uniform second-order remainder. The Jacobian w
is fixed, continuous, nonzero and has uniformly bounded C¹ reciprocal. -/
theorem exterior_param (ap : 0 < a) (ab : a ≤ b) (bu : b < 1)
    (wc : Continuous w) (wn : ∀ t ∈ Icc a b,w t ≠ 0)
    (wi : smooth a b (fun _ : Outer => fun t => (w t)⁻¹))
    {F : ℕ → ℝ → ℂ} (reg : twice a b F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : Outer) (G : ℝ → ℂ), Continuous G → (∀ t, ‖G t‖=1) →
    (∀ t, HasDerivAt G ((o.D:ℂ)*o.V t*w t*G t) t) →
    ‖(o.D:ℂ) * ((o.D:ℂ) * (∫ t in a..b, F o.m t*w t*G t) -
      (F o.m b*G b / o.V b - F o.m a*G a / o.V a))‖ ≤ C := by
  obtain ⟨_,dv,inv,nz⟩ := Outer.regular ap bu
  obtain ⟨f,F',f',der⟩ := reg
  let L (o : Outer) (t : ℝ) := F o.m t / o.V t
  let v (o : Outer) (t : ℝ) := (F' o.m t*o.V t - F o.m t*o.dV) / o.V t ^ 2
  have vd (o : Outer) (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (L o) (v o t) t :=
    (der o.m t).div (o.vder t) (nz o t ht)
  let R (o : Outer) (t : ℝ) := v o t * (o.V t)⁻¹ * (w t)⁻¹
  have vs : smooth a b v := by
    have e := (((f'.reindex Outer.m).mul (Outer.regular ap bu).1).sub
      ((f.reindex Outer.m).mul dv)).mul (inv.mul inv)
    simpa only [v,sq,div_eq_mul_inv,mul_inv] using e
  have rs : smooth a b R := (vs.mul inv).mul wi
  obtain ⟨R',C,cp,hR⟩ := rs
  refine ⟨C+C+C*(b-a),by have := sub_nonneg.mpr ab;positivity,?_⟩
  intro o G gc gn gd
  have la := left_mem_Icc.mpr ab
  have lb := right_mem_Icc.mpr ab
  have one := integrate_once (A:=fun t => F o.m t*w t) o ab (vs.cont o) (vd o) wc gc gd
    (fun t ht => by unfold L;rw [div_mul_cancel₀ _ (nz o t ht)])
  have two := integrate_once (L:=R o) (A:=v o) o ab (hR o).1
    (fun t ht => ((hR o).2 t ht).1) wc gc gd (fun t ht => by
      unfold R;have := wn t ht;have := nz o t ht;field_simp)
  have ex (t : ℝ) : L o t * G t = F o.m t * G t / o.V t := by unfold L;ring
  rw [one,ex,ex,sub_sub_cancel_left, mul_neg,norm_neg,two]
  have bd (t : ℝ) (ht : t ∈ Icc a b) : ‖R o t*G t‖ ≤ C := by
    rw [norm_mul,gn,mul_one];exact ((hR o).2 _ ht).2.1
  apply le_trans (norm_sub_le _ _)
  apply add_le_add ((norm_sub_le _ _).trans (add_le_add (bd b lb) (bd a la)))
  rw [← abs_of_nonneg (sub_nonneg.mpr ab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have hx := uIoc_subset_uIcc ht
  rw [uIcc_of_le ab] at hx
  rw [norm_mul,gn,mul_one]
  exact ((hR o).2 _ hx).2.2
#print axioms exterior_param

end NewmanGeneral.Osc

