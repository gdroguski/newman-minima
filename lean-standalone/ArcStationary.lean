module

public import ArcEdge

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {a b h s x d R η ε : ℝ} {p f : ℝ → ℝ}

lemma tolerances (sz : s≠0) (ep : 0 < ε) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧
     (1+2*π* |s| *R^2)*η*(2*R) + 8/(π* |s| *R) ≤ ε ∧
     2*R*(2*η)+4/(π* |s| *R)+Real.sqrt (2*η)*‖normal s‖ ≤ ε := by
  have sp := abs_pos.mpr sz
  have t : Tendsto (fun r : ℝ => 8/(π* |s| *r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  obtain ⟨R,rp,lo⟩ := ((eventually_gt_atTop 0).and (t.eventually_lt_const ep)).exists
  have c1 : Continuous (fun η : ℝ => (1+2*π* |s| *R^2)*η*(2*R) + 8/(π* |s| *R)) := by fun_prop
  have c2 : Continuous (fun η : ℝ => 2*R*(2*η)+4/(π* |s| *R)+Real.sqrt (2*η)*‖normal s‖) := by fun_prop
  have z : 4/(π* |s| *R) < ε :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) (by positivity)) lo
  have h := (c1.tendsto 0).eventually_lt_const (u:=ε) (by simpa)
  have w := (c2.tendsto 0).eventually_lt_const (u:=ε) (by simpa)
  obtain ⟨η,yp,H,G⟩ := ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
    ((h.and w).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨R,η,rp,yp,H.le,G.le⟩

lemma close_on (pc : Continuous p) (a b : ℝ) (_rp : 0 < R) (yp : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ Icc a b, ∀ t,
      |t-z| ≤ 2*(R/Real.sqrt m) → |p t-p z| ≤ η := by
  obtain ⟨δ,dp,w⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (a-1) (b+1)) pc.continuousOn) η yp
  have sm : Tendsto (fun m : ℕ => 2*(R/Real.sqrt m)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a:=R)
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul 2
  filter_upwards [sm.eventually_lt_const (lt_min dp (show (0:ℝ)<1 by norm_num))]
    with m small
  intro z hz t ne
  obtain ⟨l,u⟩ := lt_min_iff.mp small
  rw [← Real.dist_eq]
  exact (w t ⟨by linarith [(abs_le.mp ne).1,hz.1],by linarith [(abs_le.mp ne).2,hz.2]⟩ z
     ⟨by linarith [hz.1],by linarith [hz.2]⟩ (by rw [Real.dist_eq];exact ne.trans_lt l)).le

def target (a b x : ℝ) (p f : ℝ → ℝ) (s : ℝ) :=
  if x ∈ Icc a b then turn (f x) * ((Real.sqrt (p x):ℂ) * normal s) else 0

/-- Uniform in the frequency, including arbitrarily close to either endpoint.
The profile p can be chosen after the tolerance. -/
theorem stationary (sz : s≠0) (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b : ℝ, a ≤ b → ∀ p : ℝ → ℝ, Continuous p →
      (∀ t ∈ Icc a b, 0 < p t ∧ p t ≤ 1) → |p a| ≤ η → |p b| ≤ η →
      ∀ᶠ m : ℕ in atTop, ∀ (x : ℝ) (f : ℝ → ℝ), slope (Real.sqrt m) s x p f →
        ‖(Real.sqrt m:ℂ)*seg p f a b - target a b x p f s‖ ≤ ε := by
  obtain ⟨R,y,rp,yp,cost,small⟩ := tolerances sz ep
  refine ⟨y,yp,?_⟩
  intro a b ab p pc pos pa pb
  filter_upwards [close_on pc a b rp yp,eventually_gt_atTop 0] with m he mp
  intro x f hf
  let h := Real.sqrt m
  have hp : 0 < h := by unfold h;positivity
  have r : 0 < R/h := by positivity
  have hn : ‖(h:ℂ)‖=h := by simp [abs_of_pos hp]
  change ‖(h:ℂ)*seg p f a b - _‖ ≤ ε
  by_cases inside : a ≤ x-R/h ∧ x+R/h ≤ b
  · have hx : x ∈ Icc a b := ⟨by linarith [inside.1],by linarith [inside.2]⟩
    have e := near_center hp rp sz yp pc hf (pos x hx).1 (pos x hx).2 inside.1 inside.2
      (fun t ht => he _ hx t (by change _ ≤ 2*(R/h);linarith))
    have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have g : target a b x p f s = (h:ℂ)*goal h s x p f := by
      rw [target,ite_eq_left hx,goal];field_simp
    rw [g,← mul_sub,norm_mul,hn]
    exact e.trans cost
  obtain ⟨ub,lo⟩ := edge hp rp sz yp ab pc hf pa pb inside he
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul,hn]
  apply le_trans _ small
  apply add_le_add ub
  unfold target;split_ifs with hx
  · rw [norm_mul,turn_norm,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt ((le_abs_self _).trans (lo hx))) (norm_nonneg _)
  · rw [norm_zero];positivity

#print axioms stationary

end NewmanGeneral.Osc

