module

public import ArcPrimitive

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {a b τ : ℝ} {U V : ℕ → ℂ}

def ramp (a b u v x : ℝ) := u+ (v-u)/(b-a)*(x-a)

lemma ramp_der (a b u v t : ℝ) :
    HasDerivAt (ramp a b u v) ((v-u)/(b-a)) t := by
  unfold ramp;simpa only [mul_one] using! ((((hasDerivAt_id' t).sub_const a).const_mul ((v-u)/(b-a))).const_add u)

lemma ramp_range {l r u v x : ℝ} (lt : a<b)
    (hu : l ≤ u ∧ u ≤ r) (hv : l ≤ v ∧ v ≤ r) (hx : x ∈ Icc a b) :
    l ≤ ramp a b u v x ∧ ramp a b u v x ≤ r := by
  have p := sub_pos.mpr lt
  unfold ramp
  constructor <;> field_simp <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hv.1),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hu.1),
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hv.2),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hu.2)]

def tame (a b : ℝ) (A : Signal) :=
  ∃ A' : Signal, smooth a b A' ∧ (∀ m t, HasDerivAt (A m) (A' m t) t) ∧
    ∀ m t, t ∈ Icc a b → ‖A' m t‖ ≤ 14/(b-a)

lemma interpolate (lt : a<b) (ts : τ ≤ 1/4) (l : ∀ m,Band τ (U m)) (r : ∀ m,Band τ (V m)) :
    ∃ A : Signal, twice a b A ∧ tame a b A ∧
      (∀ m t,t ∈ Icc a b → Band τ (A m t)) ∧ ∀ m,A m a = U m ∧ A m b = V m := by
  let L (m : ℕ) := ‖U m‖
  let R (m : ℕ) := ‖V m‖
  let P (m : ℕ) := (U m).arg
  let Q (m : ℕ) := (V m).arg
  let D (m : ℕ) := (R m-L m)/(b-a)
  let W (m : ℕ) := (Q m-P m)/(b-a)
  let H (m : ℕ) (x : ℝ) := (ramp a b (L m) (R m) x:ℂ)
  let G (m : ℕ) (x : ℝ) := E (ramp a b (P m) (Q m) x)
  let A (m : ℕ) (x : ℝ) := H m x*G m x
  let T (m : ℕ) := (W m:ℂ)*Complex.I
  let A' (m : ℕ) (x : ℝ) := (D m:ℂ)*G m x + A m x*T m
  have j := sub_pos.mpr lt
  have d0 (m : ℕ) : ‖(D m:ℂ)‖ ≤ 1/(b-a) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold D L R
    rw [abs_div,abs_of_pos j]
    apply div_le_div_of_nonneg_right _ j.le
    rw [abs_le]
    constructor <;> linarith [(l m).1,(l m).2,(r m).1,(r m).2]
  have w0 (m : ℕ) : ‖T m‖ ≤ 8/(b-a) := by
    unfold T;rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
    unfold W
    rw [abs_div,abs_of_pos j]
    apply div_le_div_of_nonneg_right _ j.le
    exact (abs_sub _ _).trans ((add_le_add (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _)).trans
      (by linarith [Real.pi_lt_four]))
  have h (m x) : HasDerivAt (H m) (D m:ℂ) x := (ramp_der _ _ _ _ _).ofReal_comp
  have g (m x) : HasDerivAt (G m) (G m x*T m) x :=
    (((ramp_der _ _ _ _ _).ofReal_comp).mul_const Complex.I).cexp
  have ad (m x) : HasDerivAt (A m) (A' m x) x := by
    unfold A' A
    rw [mul_assoc (H m x)]
    exact (h m x).mul (g m x)
  have size (m x) (hx : x ∈ Icc a b) : Band τ (H m x) := by
    have e := ramp_range lt (l m) (r m) hx
    unfold H;rw [Band,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le zero_lt_one e.1)]
    exact e
  have an (m x) : ‖A m x‖=‖H m x‖ := by unfold A;rw [norm_mul,show ‖G m x‖=1 from E_norm _,mul_one]
  have sg : smooth a b G := by
    refine ⟨fun m x => G m x*T m, 1+8/(b-a),by positivity,fun m => ?_⟩
    have gc : Continuous (G m) := continuous_iff_continuousAt.mpr fun x => (g m x).continuousAt
    refine ⟨(gc.mul continuous_const).continuousOn,?_⟩
    intro x _
    have n : ‖G m x‖=1 := E_norm _
    refine ⟨g m x,by rw [n];exact le_add_of_nonneg_right (by positivity),?_⟩
    rw [norm_mul,n,one_mul];linarith [w0 m]
  have sh : smooth a b H := by
    refine ⟨fun m _ => (D m:ℂ),2+1/(b-a),by positivity,fun m => ⟨continuousOn_const,?_⟩⟩
    intro x hx
    refine ⟨h m x,?_,by linarith [d0 m]⟩
    exact (size m x hx).2.trans (by linarith [show 0<(1:ℝ)/(b-a) by positivity])
  have sa : smooth a b A := sh.mul sg
  have st : smooth a b (fun m _ => -(T m)) := smooth.const
    (by positivity : 0 ≤ 8/(b-a)) (fun m => by rw [norm_neg];exact w0 m)
  have sd := smooth.const (a:=a) (b:=b) (c:=fun m => (D m:ℂ)) (by positivity) d0
  have sa' : smooth a b A' := by
    simpa only [A',mul_neg,sub_neg_eq_add] using (sd.mul sg).sub (sa.mul st)
  refine ⟨A,⟨sa,A',sa',ad⟩,⟨A',sa',ad,?_⟩,?_,?_⟩
  · intro m x hx
    unfold A'
    apply le_trans (norm_add_le _ _)
    rw [norm_mul,norm_mul,show ‖G m x‖=1 from E_norm _,mul_one,an]
    have lim : ‖H m x‖ ≤ 5/4 := by linarith [(size m x hx).2]
    apply le_trans (add_le_add (d0 m) (mul_le_mul lim (w0 m) (norm_nonneg _) (by norm_num)))
    field_simp;norm_num
  · intro m x hx;rw [Band,an];exact size _ _ hx
  intro m
  have endp (u v : ℝ) : ramp a b u v b = v := by
    unfold ramp;rw [div_mul_cancel₀ _ j.ne'];ring
  have start (u v : ℝ) : ramp a b u v a = u := by simp [ramp]
  unfold A H G
  rw [start,start,endp,endp]
  exact ⟨Complex.norm_mul_exp_arg_mul_I _,Complex.norm_mul_exp_arg_mul_I _⟩

#print axioms interpolate

end NewmanGeneral.Osc

