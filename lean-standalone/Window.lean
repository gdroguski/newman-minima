module

public import Mesh

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Filter Real Topology

/-- Four sufficient conditions for the real, intermediate, transition and exterior arcs. -/
def SafeArc (l b : ℝ) (g : ℂ) (v : ℝ) : Prop :=
  ‖g‖ + l ≤ b ∨
  ‖g‖ + l ≤ |v| ∨
  (|b| ≤ l/8 ∧ ((-l/8 ≤ g.im ∧ -l/8 ≤ v) ∨ (g.im ≤ l/8 ∧ v ≤ l/8))) ∨
  |b| + |v| ≤ l/2

lemma safe_lower {l b : ℝ} {g : ℂ} {v : ℝ} (pos : 0 < l) (lg : l ≤ ‖g‖)
    (safe : SafeArc l b g v) :
    l/2 ≤ ‖(⟨b + g.re,g.im + v⟩ : ℂ)‖ := by
  let z : ℂ := ⟨b+g.re,g.im+v⟩
  have re : |b + g.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have im : |g.im+v| ≤ ‖z‖ := Complex.abs_im_le_norm z
  change l/2 ≤ ‖z‖
  rcases safe with h|h|⟨h,hh⟩|h
  · have := (abs_le.mp (Complex.abs_re_le_norm g)).1
    linarith [(abs_le.mp re).2]
  · have hr := Complex.abs_im_le_norm g
    have := abs_sub (g.im+v) g.im
    rw [add_sub_cancel_left] at this
    linarith
  · by_contra! e
    have rb : |g.re| ≤ 5*l/8 := by
      have := abs_sub (b+g.re) b
      rw [add_sub_cancel_left] at this
      linarith
    have ib : |g.im| ≤ 5*l/8 := by
      obtain ⟨s,t⟩ := abs_le.mp im
      rw [abs_le]
      rcases hh with ⟨_,_⟩|⟨_,_⟩ <;> constructor <;> linarith
    have norm := Complex.sq_norm_sub_sq_re g
    have a1 := pow_le_pow_left₀ (abs_nonneg _) rb 2
    have a2 := pow_le_pow_left₀ (abs_nonneg _) ib 2
    rw [sq_abs] at a1 a2
    nlinarith
  · have e : z - g = (⟨b,v⟩ : ℂ) := by apply Complex.ext <;> simp [z]
    have hn := norm_sub_norm_le g z
    rw [norm_sub_rev,e] at hn
    have he : ‖(⟨b,v⟩ : ℂ)‖ ≤ |b|+|v| := Complex.norm_le_abs_re_add_abs_im (⟨b,v⟩:ℂ)
    linarith

/-- Analytic input. It contains only fractional coefficients, a finite mesh,
the four local estimates, and numerical budgets. It does not assert existence of
any binary polynomial. -/
def Window (n : ℕ) (l : ℝ) : Prop :=
  ∃ (D J : ℕ) (p : ℕ → ℝ) (s : ℝ),
    (∀ i ∈ range (D+1), 0 ≤ p i ∧ p i ≤ 1) ∧
    (∑ i ∈ range (D+1),p i = (n:ℝ)) ∧ n ≤ D+1 ∧ 0 < J ∧ 2*π/(J:ℝ) ≤ 1 ∧
    0 < s ∧ s ≤ 1 ∧
    Real.exp (s^2*variance p (range (D+1)))*(4*(J:ℝ)) < Real.exp (s*(l/32)) ∧
    (n:ℝ)*D*(4*π/J) ≤ l/8 ∧
    ∀ j : Fin J, ∃ (b : ℝ) (g : ℂ) (v : ℝ),
      ‖meanPoly p (range (D+1)) (mesh J j)‖ = ‖(⟨b+g.re,g.im+v⟩:ℂ)‖ ∧
      l ≤ ‖g‖ ∧ SafeArc l b g v

theorem window_bound {n : ℕ} {l : ℝ} (lp : 0 < l) (h : Window n l) : l/4 ≤ mu n := by
  obtain ⟨D,J,p,s,hp,size,nd,jp,small,sp,ss,cost,mesherr,arc⟩ := h
  have low (j : Fin J) : l/2 ≤ ‖meanPoly p (range (D+1)) (mesh J j)‖ := by
    obtain ⟨b,g,v,eq,lg,safe⟩ := arc j
    rw [eq];exact safe_lower lp lg safe
  have := from_mesh p hp size nd jp small sp ss cost low
  linarith

def Windows : Prop := ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, Window n (a*Real.sqrt n)

theorem sqrt_order (hw : Windows) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ mu n ∧ mu n ≤ Real.sqrt n := by
  obtain ⟨a,ha,h⟩ := hw
  refine ⟨a/4,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 5] with n hn ge
  have np : 0 < n := by omega
  have b := window_bound (by positivity) hn
  have upper := optimum_ceiling ge (mu_spec n)
  constructor
  · linarith
  · exact Real.le_sqrt_of_sq_le (by linarith)

theorem sharp_exponent (hw : Windows) : exponent = 1/2 := by
  obtain ⟨c,cp,h⟩ := sqrt_order hw
  have t : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => Real.log c / Real.log (n:ℝ) + 1/2) atTop (𝓝 (1/2:ℝ)) := by
    simpa using ((tendsto_const_nhds (x:=Real.log c)).div_atTop t).add_const (1/2:ℝ)
  refine le_antisymm exponent_bounds.2 (le_of_tendsto_of_tendsto lim exponent_limit ?_)
  filter_upwards [h,eventually_gt_atTop 1] with n hn gt
  have n1 : (1:ℝ) < n := by exact_mod_cast gt
  have np : (0:ℝ) < n := by linarith
  have lp := Real.log_pos n1
  have r := Real.log_le_log (by positivity) hn.1
  rw [Real.log_mul cp.ne' (by positivity),Real.log_sqrt np.le] at r
  change Real.log c / Real.log (n:ℝ) + 1/2 ≤ Real.log (mu n)/Real.log n
  field_simp
  linarith

#print axioms safe_lower
#print axioms window_bound
#print axioms sqrt_order
#print axioms sharp_exponent
#check sqrt_order
#check sharp_exponent
end NewmanGeneral
