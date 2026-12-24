module

public import ArcLocal

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {X Y : Type} {a b : ℝ} {F G : X → ℝ → ℂ}

/-- A uniform C¹ bound on a compact interval, with the derivative
defined on a neighborhood at every point including the two ends. -/
def smooth (a b : ℝ) (F : X → ℝ → ℂ) : Prop :=
  ∃ (F' : X → ℝ → ℂ) (C : ℝ), 0 ≤ C ∧
    ∀ i, ContinuousOn (F' i) (Icc a b) ∧ ∀ x ∈ Icc a b,
      HasDerivAt (F i) (F' i x) x ∧ ‖F i x‖ ≤ C ∧ ‖F' i x‖ ≤ C

def twice (a b : ℝ) (F : X → ℝ → ℂ) :=
  smooth a b F ∧ ∃ F', smooth a b F' ∧ ∀ i x, HasDerivAt (F i) (F' i x) x

lemma smooth.cont (h : smooth a b F) (i : X) : ContinuousOn (F i) (Icc a b) := by
  obtain ⟨_,_,_,d⟩ := h
  exact fun x hx => ((d i).2 x hx).1.continuousAt.continuousWithinAt

lemma smooth.bound (h : smooth a b F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ Icc a b → ‖F i x‖ ≤ C := by
  obtain ⟨_,C,hc,d⟩ := h
  exact ⟨C,hc,fun i x hx => ((d i).2 x hx).2.1⟩

lemma smooth.reindex (h : smooth a b F) (u : Y → X) : smooth a b (fun j => F (u j)) := by
  obtain ⟨f,C,c,d⟩ := h
  exact ⟨fun j => f (u j),C,c,fun j => d (u j)⟩

lemma smooth.const {c : X → ℂ} {M : ℝ} (pos : 0 ≤ M) (h : ∀ i, ‖c i‖ ≤ M) :
    smooth a b (fun i _ => c i) :=
  ⟨fun _ _ => 0,M,pos,fun i => ⟨continuousOn_const,fun x _ =>
    ⟨hasDerivAt_const _ _, h i,by simpa⟩⟩⟩

lemma smooth.fixed (z : ℂ) : smooth a b (fun _ : X => fun _ => z) :=
  smooth.const (norm_nonneg z) (fun _ => le_rfl)

lemma twice.fixed (z : X → ℂ) {M : ℝ} (pos : 0 ≤ M) (h : ∀ i,‖z i‖ ≤ M) :
    twice a b (fun i _ => z i) :=
  ⟨smooth.const pos h,fun _ _ => 0,smooth.fixed 0,fun _ _ => hasDerivAt_const _ _⟩

lemma smooth.single {f f' : ℝ → ℂ} (fc : Continuous f) (gc : Continuous f')
    (d : ∀ x, HasDerivAt f (f' x) x) : smooth a b (fun _ : X => f) := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a b) fc.continuousOn
  obtain ⟨u,hu⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a b) gc.continuousOn
  exact ⟨fun _ => f',max 0 (max c u),le_max_left _ _,fun _ =>
    ⟨gc.continuousOn,fun x hx => ⟨d x,
      (hc x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hu x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩⟩

lemma smooth.sub (h : smooth a b F) (j : smooth a b G) :
    smooth a b (fun i x => F i x - G i x) := by
  obtain ⟨f,c,hc,hf⟩ := h
  obtain ⟨g,d,hd,hg⟩ := j
  refine ⟨fun i x => f i x-g i x,c+d,by positivity,fun i =>
    ⟨(hf i).1.sub (hg i).1,?_⟩⟩
  intro x hx
  obtain ⟨a1,a2,a3⟩ := (hf i).2 x hx
  obtain ⟨b1,b2,b3⟩ := (hg i).2 x hx
  exact ⟨a1.sub b1,(norm_sub_le _ _).trans (add_le_add a2 b2),
    (norm_sub_le _ _).trans (add_le_add a3 b3)⟩

lemma smooth.mul (h : smooth a b F) (j : smooth a b G) :
    smooth a b (fun i x => F i x * G i x) := by
  have cf := h.cont; have cg := j.cont
  obtain ⟨f,c,hc,hf⟩ := h
  obtain ⟨g,d,hd,hg⟩ := j
  refine ⟨fun i x => f i x*G i x+F i x*g i x,c*d+c*d,by positivity,fun i =>
    ⟨((hf i).1.mul (cg i)).add ((cf i).mul (hg i).1),?_⟩⟩
  intro x hx
  obtain ⟨a1,a2,a3⟩ := (hf i).2 x hx
  obtain ⟨b1,b2,b3⟩ := (hg i).2 x hx
  refine ⟨a1.mul b1,?_,(norm_add_le _ _).trans ?_⟩
  · rw [norm_mul];exact (mul_le_mul a2 b2 (norm_nonneg _) hc).trans
      (le_add_of_nonneg_right (by positivity))
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul a3 b2 (norm_nonneg _) hc) (mul_le_mul a2 b3 (norm_nonneg _) hc)

lemma smooth.inv (h : smooth a b F) {d : ℝ} (dp : 0 < d)
    (low : ∀ i x, x ∈ Icc a b → d ≤ ‖F i x‖) :
    smooth a b (fun i x => (F i x)⁻¹) := by
  have cf := h.cont
  obtain ⟨f,c,hc,hf⟩ := h
  have nz (i) (x) (hx : x ∈ Icc a b) : F i x ≠ 0 := norm_pos_iff.mp (dp.trans_le (low i x hx))
  refine ⟨fun i x => -(f i x) / F i x ^2, d⁻¹+c/d^2,by positivity,fun i =>
    ⟨(hf i).1.neg.div ((cf i).pow 2) (fun x hx => pow_ne_zero _ (nz i x hx)),?_⟩⟩
  intro x hx
  obtain ⟨der,_,dv⟩ := (hf i).2 x hx
  refine ⟨der.inv (nz i x hx),?_,?_⟩
  · rw [norm_inv];exact (inv_anti₀ dp (low i x hx)).trans (le_add_of_nonneg_right (by positivity))
  rw [norm_div,norm_neg,norm_pow]
  exact (div_le_div₀ hc dv (by positivity : 0 < d^2) (pow_le_pow_left₀ dp.le (low i x hx) 2)).trans
    (le_add_of_nonneg_left (by positivity))

#print axioms smooth.inv

end NewmanGeneral.Osc

