module

public import ArcPath

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

structure Curve (a b : ℝ) (T ψ : ℝ → ℝ) : Prop where
  pos : 0 < a
  le : a ≤ b
  cap : b < 1
  reg : ∃ w w' : ℝ → ℝ, Continuous w ∧ Continuous w' ∧
    (∀ x, HasDerivAt w (w' x) x) ∧ (∀ x ∈ Icc a b,w x ≠ 0) ∧
    (∀ x, HasDerivAt T (w x) x) ∧ ∀ x, HasDerivAt ψ (x*w x) x
  mono : StrictMonoOn T (Icc a b) ∨ StrictAntiOn T (Icc a b)

variable {a b τ : ℝ} {T ψ : ℝ → ℝ}

lemma curve_of_speed {w w' : ℝ → ℝ} (ap : 0<a) (ab : a ≤ b) (bu : b<1)
    (wc : Continuous w) (dc : Continuous w') (wd : ∀ t, HasDerivAt w (w' t) t)
    (td : ∀ t, HasDerivAt T (w t) t) (pd : ∀ t, HasDerivAt ψ (t*w t) t)
    (sg : (∀ t ∈ Icc a b, 0<w t) ∨ ∀ t ∈ Icc a b,w t<0) :
    Curve a b T ψ := by
  have ct : ContinuousOn T (Icc a b) := fun t _ => (td t).continuousAt.continuousWithinAt
  refine ⟨ap,ab,bu,⟨w,w',wc,dc,wd,?_,td,pd⟩,?_⟩
  · intro t ht;rcases sg with s|s
    · exact (s t ht).ne'
    · exact (s t ht).ne
  rcases sg with s|s
  · left;apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ct
    intro x hx;rw [(td x).deriv];exact s x (interior_subset hx)
  right;apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ct
  intro x hx;rw [(td x).deriv];exact s x (interior_subset hx)

lemma Curve.inverse (c : Curve a b T ψ) :
    ∃ B : ℝ → ℝ, Continuous B ∧ (∀ y,B y ∈ Icc a b) ∧ ∀ x ∈ Icc a b, B (T x)=x := by
  obtain ⟨_,_,_,_,_,_,td,_⟩ := c.reg
  have ct : ContinuousOn T (Icc a b) := fun t _ => (td t).continuousAt.continuousWithinAt
  have inj : Set.InjOn T (Icc a b) := c.mono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have emb := (ct.domRestrict.isClosedEmbedding inj.injective).isEmbedding
  let l := min (T a) (T b)
  let r := max (T a) (T b)
  let clamp (y : ℝ) := max l (min r y)
  have ex (y : ℝ) : ∃ z : Icc a b, T z = clamp y := by
    have mem : clamp y ∈ Set.uIcc (T a) (T b) :=
      ⟨le_max_left _ _,max_le min_le_max (min_le_left _ _)⟩
    obtain ⟨t,mt,eq⟩ := ct.surjOn_uIcc (left_mem_Icc.mpr c.le) (right_mem_Icc.mpr c.le) mem
    exact ⟨⟨t,mt⟩,eq⟩
  choose z hz using ex
  have zc : Continuous z := by
    rw [emb.continuous_iff]
    change Continuous (fun x => T (z x))
    rw [show (fun x => T (z x))=clamp from funext hz]
    unfold clamp;fun_prop
  refine ⟨fun y => (z y).val,continuous_subtype_val.comp zc,fun y => (z y).property,?_⟩
  intro x hx
  have mem : T x ∈ Set.uIcc (T a) (T b) := by
    rw [mem_uIcc]
    rcases c.mono with m|m
    · exact Or.inl ⟨m.monotoneOn (left_mem_Icc.mpr c.le) hx hx.1,
        m.monotoneOn hx (right_mem_Icc.mpr c.le) hx.2⟩
    exact Or.inr ⟨m.antitoneOn hx (right_mem_Icc.mpr c.le) hx.2,
        m.antitoneOn (left_mem_Icc.mpr c.le) hx hx.1⟩
  apply inj (z (T x)).property hx
  rw [hz]
  exact (congrArg (max l) (min_eq_right mem.2)).trans (max_eq_right mem.1)

def arg (m : ℕ) (k : ℤ) (T ψ : ℝ → ℝ) (x : ℝ) := (m:ℝ)*ψ x - k*T x

lemma arg_d {m : ℕ} {k : ℤ} {w : ℝ → ℝ}
    (td : ∀ t, HasDerivAt T (w t) t) (pd : ∀ t, HasDerivAt ψ (t*w t) t) (x : ℝ) :
    HasDerivAt (arg m k T ψ) (((m:ℝ)*x-k)*w x) x := by
  unfold arg
  convert ((pd x).const_mul (m:ℝ)).sub ((td x).const_mul (k:ℝ)) using 1;ring

lemma arg_slope {m : ℕ} (mp : 0<m) (k : ℤ) (s : ℝ) {p : ℝ → ℝ}
    (td : ∀ t, HasDerivAt T (s*p t) t) (pd : ∀ t, HasDerivAt ψ (t*(s*p t)) t) :
    slope (Real.sqrt m) s ((k:ℝ)/m) p (arg m k T ψ) := by
  intro t
  convert arg_d (w:=fun t => s*p t) (m:=m) (k:=k) td pd t using 1
  rw [Real.sq_sqrt (by positivity)]
  field_simp

#print axioms Curve.inverse

end NewmanGeneral.Osc

