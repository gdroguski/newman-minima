module

public import ArcSpan

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {a b τ : ℝ} {T ψ : ℝ → ℝ} {A : Signal}

lemma arg_eq (m : ℕ) (k : ℤ) (T ψ : ℝ → ℝ) (x : ℝ) :
    turn (arg m k T ψ x) = turn (m*ψ x)*toneAt k (T x) := by
  rw [arg,toneAt,← turn_add];congr 1;ring

lemma Curve.realize (c : Curve a b T ψ) (reg : twice a b A)
    (band : ∀ m x, x ∈ Icc a b → Band τ (A m x)) :
    ∃ U : Signal, Path τ (T a) (T b) a b U ∧
      (∀ m x, x ∈ Icc a b → U m (T x)=A m x*turn (m*ψ x)) ∧
      ∀ m k, moment (T a) (T b) (U m) k =
        ∫ x in a..b,A m x * (↑(deriv T x):ℂ) * turn (arg m k T ψ x) := by
  obtain ⟨B,bc,mb,hB⟩ := c.inverse
  obtain ⟨w,w',wc,dc,wd,wn,td,pd⟩ := c.reg
  have ac (m) : Continuous (A m) := by
    obtain ⟨_,_,d⟩ := reg.2
    exact continuous_iff_continuousAt.mpr fun x => (d m x).continuousAt
  have pc : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (pd x).continuousAt
  let U : Signal := fun m t => A m (B t)*turn (m*ψ (B t))
  have uc (m) : Continuous (U m) :=
    ((ac m).comp bc).mul (turn_cont.comp (continuous_const.mul (pc.comp bc)))
  have he (m) x (hx : x ∈ Icc a b) : U m (T x)=A m x*turn (m*ψ x) := by unfold U;rw [hB x hx]
  have changeVar (m : ℕ) (k : ℤ) :
      moment (T a) (T b) (U m) k = ∫ x in a..b,A m x * (w x:ℂ) * turn (arg m k T ψ x) := by
    let g (t : ℝ) := toneAt k t * U m t
    have gc : Continuous g := (turn_cont.comp (by fun_prop :
      Continuous (fun t : ℝ => -(k:ℝ)*t))).mul (uc m)
    have e := integral_deriv_smul_comp (a:=a) (b:=b) (f':=w) (fun x _ => td x) wc.continuousOn gc
    unfold moment
    rw [← e]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le c.le]
    intro x hx
    dsimp only [Function.comp_apply,g]
    rw [he _ _ hx,arg_eq,Complex.real_smul];ring
  refine ⟨U,⟨uc,?_,?_⟩,he,?_⟩
  · intro m t _
    simpa [U,Band] using band m (B t) (mb t)
  · let W (x : ℝ) := (w x:ℂ)
    have wc' : Continuous W := Complex.continuous_ofReal.comp wc
    have vn : ∀ t ∈ Icc a b, W t ≠ 0 := fun t ht => Complex.ofReal_ne_zero.mpr (wn t ht)
    obtain ⟨t,mt,bt⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr c.le) wc'.norm.continuousOn
    have wi : smooth a b (fun _ : Outer => W) :=
      smooth.single wc' (Complex.continuous_ofReal.comp dc) (fun t => (wd t).ofReal_comp)
    obtain ⟨C,cp,est⟩ := exterior_param c.pos c.le c.cap wc' vn
      (wi.inv (norm_pos_iff.mpr (vn t mt)) (fun _ _ h => bt h)) reg
    refine ⟨C,cp,fun o => ?_⟩
    let G (x : ℝ) := turn (arg o.m o.k T ψ x)
    have gd (x : ℝ) : HasDerivAt G ((o.D:ℂ)*o.V x*W x*G x) x := by
      rw [o.factor]
      unfold G W;convert turn_der (arg_d (m:=o.m) (k:=o.k) td pd x) using 1
      push_cast;ring
    have edge (t : ℝ) (ht : t ∈ Icc a b) : flux o (T t) t U = A o.m t*G t/o.V t := by
      unfold G flux;rw [he _ _ ht,arg_eq,mul_assoc]
    rw [remnant,edge b (right_mem_Icc.mpr c.le),edge a (left_mem_Icc.mpr c.le),changeVar]
    exact est o G (continuous_iff_continuousAt.mpr fun x => (gd x).continuousAt)
      (fun x => turn_norm _) gd
  intro m k;rw [changeVar]
  simp_rw [show ∀ x, deriv T x = w x from fun x => (td x).deriv]

#print axioms Curve.realize

end NewmanGeneral.Osc

