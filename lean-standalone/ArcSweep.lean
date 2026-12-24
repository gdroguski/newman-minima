module

public import ArcShape
public import ArcWhole

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {H : ℕ} {τ η v c : ℝ} (P : Profile H τ η)

def sweep (h : Fin H) (v c x : ℝ) := c + v * P.W h x
def action (h : Fin H) (v x : ℝ) := v*(P.W h x*x-P.Φ h x)

lemma sweep_der (h : Fin H) (v c t : ℝ) :
    HasDerivAt (sweep P h v c) (v*P.p h t) t :=
  ((P.wd h t).const_mul v).const_add c

lemma action_der (h : Fin H) (v t : ℝ) :
    HasDerivAt (action P h v) (t*(v*P.p h t)) t := by
  convert (((P.wd h t).mul (hasDerivAt_id' t)).sub (P.fd h t)).const_mul v using 1
  · rfl
  ring

lemma sweep_curve (h : Fin H) (c : ℝ) (nz : v ≠ 0) :
    Curve (P.a h) (P.b h) (sweep P h v c) (action P h v) := by
  obtain ⟨d,hc,hd⟩ := P.pd h
  apply curve_of_speed (w:=fun x => v*P.p h x) (w':=fun x => v*d x)
    (P.ap h) (P.ab h).le (P.bu h) (continuous_const.mul (P.pc h)) (continuous_const.mul hc)
    (fun x => (hd x).const_mul _) (sweep_der P h v c) (action_der P h v)
  rcases nz.lt_or_gt with t|t
  · right;exact fun x hx => mul_neg_of_neg_of_pos t (P.small h x hx).1
  left;exact fun x hx => mul_pos t (P.small h x hx).1

lemma at_center (h : Fin H) (v c : ℝ) {m : ℕ} (mp : 0 < m) (k : ℤ) :
    arg m k (sweep P h v c) (action P h v) ((k:ℝ)/m) =
    -(k:ℝ)*c - v*(m*P.Φ h ((k:ℝ)/m)) := by
  unfold arg sweep action;field_simp;ring

def modulated (A : ℂ) (v : ℝ) := A / ((↑|v|:ℂ)*normal v)

lemma modulated_norm (A : ℂ) (nz : v ≠ 0) :
    ‖modulated A v‖ = ‖A‖ / Real.sqrt |v| := by
  rw [modulated,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  have e : |v| * ‖normal v‖ = Real.sqrt |v| := by
    have := congrArg (fun z : ℝ => z*Real.sqrt |v|) (normal_size nz)
    rw [mul_assoc,Real.mul_self_sqrt (abs_nonneg v),one_mul,mul_comm] at this
    exact this
  rw [e]

lemma modulated_band {A : ℂ} (nz : v ≠ 0)
    (amp : Real.sqrt |v| ≤ ‖A‖ ∧ ‖A‖ ≤ (1+τ)*Real.sqrt |v|) :
    Band τ (modulated A v) := by
  have sp := Real.sqrt_pos.mpr (abs_pos.mpr nz)
  rw [Band,modulated_norm _ nz]
  exact ⟨(one_le_div sp).mpr amp.1,(div_le_iff₀ sp).mpr amp.2⟩

lemma modulated_eval (A : ℂ) (nz : v ≠ 0) :
    modulated A v * (↑|v|:ℂ) * normal v = A := by
  have p := normal_size nz
  have n : normal v ≠ 0 := by intro e;rw [e,norm_zero,zero_mul] at p;norm_num at p
  have h : (↑|v|:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr nz).ne'
  unfold modulated;field_simp

def region (h : Fin H) (t : ℝ) := t ∈ Icc (P.a h) (P.b h)
instance (h : Fin H) (t : ℝ) : Decidable (region P h t) := by unfold region;infer_instance

def mainTerm (h : Fin H) (v c : ℝ) (A : ℂ) (m : ℕ) (k : ℤ) :=
  if region P h ((k:ℝ)/m) then
    A * turn (-(k:ℝ)*c-v*(m*P.Φ h ((k:ℝ)/m))) * Real.sqrt (P.p h ((k:ℝ)/m))
  else 0

lemma target_hit (h : Fin H) (c : ℝ) (A : ℂ) (nz : v≠0) {m : ℕ} (mp : 0 < m) (k : ℤ) :
    modulated A v * (↑|v|:ℂ) * target (P.a h) (P.b h) ((k:ℝ)/m)
      (P.p h) (arg m k (sweep P h v c) (action P h v)) v = mainTerm P h v c A m k := by
  unfold mainTerm target region
  rw [at_center P h _ _ mp]
  by_cases hx : (k:ℝ)/m ∈ Icc (P.a h) (P.b h)
  · simp only [hx,ite_true]
    conv => rhs; rw [← modulated_eval A nz]
    ring
  simp [hx]

#print axioms target_hit

end NewmanGeneral.Osc

