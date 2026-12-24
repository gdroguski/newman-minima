module

public import ArcRamp

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

def amount (l r : ℝ) (F : Signal) (m : ℕ) (k : ℤ) :=
  Real.sqrt m * ‖moment l r (F m) k‖

def restricted (l r u v : ℝ) (F : Signal) :=
  ∀ m : ℕ, 0 < m → ∀ k : ℤ,
  amount l r F m k ≤ 64*Real.sqrt |(r-l)/(v-u)| ∧
  ∀ d : ℝ, 0 < d → (∀ t ∈ Set.uIcc u v,d ≤ |t - (k:ℝ)/m|) →
    amount l r F m k ≤ 32/(d*Real.sqrt m)

variable {a b l r τ : ℝ} {F : Signal} {L R : ℕ → ℂ}

lemma ascending (ap : 0 < a) (lt : a<b) (bu : b<1) (lr : l≠r)
    (ts : τ ≤ 1/4) (left : ∀ m,Band τ (L m)) (right : ∀ m,Band τ (R m)) :
    ∃ U, Path τ l r a b U ∧ (∀ m,U m l=L m) ∧ (∀ m,U m r=R m) ∧ restricted l r a b U := by
  let s := (r-l)/(b-a)
  have sz : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr lr.symm) (sub_pos.mpr lt).ne'
  let T (t : ℝ) := l+s*(t-a)
  let ψ (t : ℝ) := s*t^2/2
  have td (t : ℝ) : HasDerivAt T s t := by
    simpa only [mul_one] using! ((((hasDerivAt_id' t).sub_const a).const_mul s).const_add l)
  have pd (t : ℝ) : HasDerivAt ψ (t*s) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul s).div_const 2) using 1;ring
  have cv : Curve a b T ψ := curve_of_speed (w:=fun _ => s) (w':=fun _ => 0)
    ap lt.le bu continuous_const continuous_const (fun _ => hasDerivAt_const _ _) td pd
    (by rcases sz.lt_or_gt with t|t;exact Or.inr fun _ _ => t;exact Or.inl fun _ _ => t)
  have ta : T a=l := by simp [T]
  have tb : T b=r := by unfold T s;rw [div_mul_cancel₀ _ (sub_pos.mpr lt).ne'];ring
  let twist (V : ℕ → ℂ) (t : ℝ) (m : ℕ) := V m * turn (-(m*ψ t))
  have bn (V : ℕ → ℂ) (hV : ∀ m, Band τ (V m)) (x : ℝ) (m : ℕ) :
      Band τ (twist V x m) := by simpa [Band,twist] using hV m
  have cancel (V : ℕ → ℂ) (x : ℝ) (m : ℕ) : twist V x m *turn (m*ψ x)=V m := by
    unfold twist; rw [mul_assoc,← turn_add,neg_add_cancel,turn_zero,mul_one]
  obtain ⟨A,reg,tame,mag,e⟩ := interpolate lt ts (bn L left a) (bn R right b)
  obtain ⟨U,hu,hx,he⟩ := cv.realize reg mag
  rw [ta,tb] at hu he
  refine ⟨U,hu,?_,?_,?_⟩
  · intro m
    rw [← ta,hx m _ (left_mem_Icc.mpr lt.le),(e m).1,cancel]
  · intro m
    rw [← tb,hx m _ (right_mem_Icc.mpr lt.le),(e m).2,cancel]
  intro m mp k
  let f := arg m k T ψ
  let h := Real.sqrt m
  have hp : 0<h := by unfold h;positivity
  have hf : slope h s ((k:ℝ)/m) (fun _ => 1) f :=
    arg_slope mp k s (by simpa using td) (by simpa using pd)
  obtain ⟨A',d,der,bound⟩ := tame
  have ub : ‖A m b‖ ≤ 2 := by linarith [(mag m b (right_mem_Icc.mpr lt.le)).2]
  have est (B : ℝ) (bp : 0 ≤ B)
      (pr : ∀ t ∈ Icc a b, ‖∫ x in a..t,(s:ℂ)*turn (f x)‖ ≤ B) :
      amount l r U m k ≤ h*(16*B) := by
    have q := against lt (d.cont m) (fun t _ => der m t) ub (bound m)
      (continuous_const.mul (turn_cont.comp hf.cont)) bp pr
    unfold amount
    rw [he]
    simp_rw [show ∀ x, deriv T x = s from fun x => (td x).deriv,mul_assoc]
    exact mul_le_mul_of_nonneg_left q hp.le
  constructor
  · apply (est (4*Real.sqrt |s|/h) (by positivity)
      (fun t ht => primitive_bound hp sz ht.1 hf)).trans
    change _ ≤ 64*Real.sqrt |s|
    exact le_of_eq (by field_simp;ring)
  intro w wp far
  rw [uIcc_of_le lt.le] at far
  apply (est (2/(w*h^2)) (by positivity)
    (fun t ht => primitive_far hp sz ht.1 hf wp (fun x hx => far x ⟨hx.1,hx.2.trans ht.2⟩))).trans
  change _ ≤ 32/(w*h)
  exact le_of_eq (by field_simp;ring)

lemma connector (ap : 0<a) (au : a<1) (bp : 0<b) (bu : b<1) (ne : a≠b) (lr : l≠r)
    (ts : τ ≤ 1/4) (left : ∀ m,Band τ (L m)) (right : ∀ m,Band τ (R m)) :
    ∃ U, Path τ l r a b U ∧ (∀ m,U m l=L m) ∧ (∀ m,U m r=R m) ∧ restricted l r a b U := by
  rcases ne.lt_or_gt with h|h
  · exact ascending ap h bu lr ts left right
  obtain ⟨U,path,h1,h2,q⟩ := ascending bp h au lr.symm ts right left
  refine ⟨U,path.reverse,h2,h1,?_⟩
  intro m mp k
  have e : amount l r U m k = amount r l U m k := by unfold amount moment;rw [integral_symm,norm_neg]
  rw [e,uIcc_comm (a:=a),show (r-l)/(b-a)=(l-r)/(a-b) by
    rw [← neg_sub r l,← neg_sub b a,neg_div_neg_eq] ]
  exact q m mp k
#print axioms connector

end NewmanGeneral.Osc

