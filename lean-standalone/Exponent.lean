module

public import Growth
public import Nineteen
public import Bound

@[expose] public section

/-! Growth by number of terms, without a degree restriction. -/
noncomputable section
namespace NewmanGeneral
open Finset Filter Real Topology

def rate (n : ℕ) := Real.log (mu n) / Real.log n
def rates : Set ℝ := {x | ∃ q : ℕ, 1 < q ∧ 1 < mu q ∧ rate q = x}
def exponent := sSup rates
def alpha := Real.log (20181 / 10000) / Real.log 19

theorem alpha_power : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^alpha ≤ mu n := by
  simpa only [alpha, Nat.cast_ofNat] using
    full_power (by decide : 1 < 19) base_size base_lower (by norm_num)

lemma alpha_pos : 0 < alpha :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem divergence : Tendsto mu atTop atTop := by
  obtain ⟨c,cp,h⟩ := alpha_power
  exact tendsto_atTop_mono' atTop h
    (Tendsto.const_mul_atTop cp ((tendsto_rpow_atTop alpha_pos).comp tendsto_natCast_atTop_atTop))

lemma alpha_le_rate : alpha ≤ rate 19 := by
  have lb := lower_mu base_lower
  rw [base_size] at lb
  unfold rate alpha
  rw [Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) lb)
    (Real.log_pos (by norm_num)).le

lemma rate19 : rate 19 ∈ rates := by
  have lb := lower_mu base_lower
  rw [base_size] at lb
  exact ⟨19,by decide,by linarith,rfl⟩

lemma rates_bdd : BddAbove rates := by
  refine ⟨1,?_⟩
  rintro _ ⟨q,hq,h,rfl⟩
  have qp : (1:ℝ) < q := by exact_mod_cast hq
  rw [rate,div_le_iff₀ (Real.log_pos qp),one_mul]
  exact Real.log_le_log (by linarith) (mu_spec q).bounds.2

lemma rate_lower {x : ℝ} (hx : x < exponent) :
    ∀ᶠ n : ℕ in atTop, x < rate n := by
  obtain ⟨_,⟨q,hq,hm,rfl⟩,lt⟩ := exists_lt_of_lt_csSup (s:=rates) ⟨_,rate19⟩ hx
  obtain ⟨S,hs,lb⟩ := mu_support q
  obtain ⟨c,hc,h⟩ := full_power hq hs lb hm
  have growth : Tendsto (fun n : ℕ => c*(n:ℝ)^(rate q - x)) atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop (sub_pos.mpr lt)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1,h,growth.eventually (eventually_gt_atTop 1)] with n hn b g
  have np : (1:ℝ) < n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  change 1 < c*(n:ℝ)^(rate q - x) at g
  rw [Real.rpow_sub pos,← mul_div_assoc,lt_div_iff₀ (Real.rpow_pos_of_pos pos x),one_mul] at g
  have e := Real.log_lt_log (Real.rpow_pos_of_pos pos x) (g.trans_le b)
  rw [Real.log_rpow pos] at e
  exact (lt_div_iff₀ (Real.log_pos np)).mpr e

theorem exponent_limit : Tendsto (fun n : ℕ => Real.log (mu n)/Real.log n)
    atTop (𝓝 exponent) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => rate_lower h,?_⟩
  intro b lt
  filter_upwards [eventually_gt_atTop 1,divergence.eventually (eventually_gt_atTop 1)] with n hn hm
  exact lt_of_le_of_lt (le_csSup rates_bdd (show rate n ∈ rates from ⟨n,hn,hm,rfl⟩)) lt

theorem exponent_bounds : Real.log (20181/10000) / Real.log 19 ≤ exponent ∧ exponent ≤ 1/2 := by
  refine ⟨alpha_le_rate.trans (le_csSup rates_bdd rate19),?_⟩
  apply le_of_tendsto exponent_limit
  filter_upwards [eventually_ge_atTop 5,divergence.eventually (eventually_gt_atTop 1)] with n hn hm
  have np : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have bd := optimum_ceiling hn (mu_spec n)
  have mp : 0 < mu n := by linarith
  have e := Real.log_le_log (pow_pos mp 2) (show (mu n)^2 ≤ (n:ℝ) by linarith)
  rw [Real.log_pow] at e
  rw [div_le_iff₀ (Real.log_pos np)]
  norm_num at e
  linarith

/-- All exponents strictly below the limit hold eventually with constant 1. -/
theorem eventual_power {x : ℝ} (hx : x < exponent) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^x < mu n := by
  filter_upwards [rate_lower hx,eventually_gt_atTop 1,divergence.eventually (eventually_gt_atTop 1)]
    with n h hn hm
  have np : (1:ℝ) < n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  rw [rate,lt_div_iff₀ (Real.log_pos np),← Real.log_rpow pos] at h
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos pos x) (by linarith)).mp h

#print axioms alpha_power
#print axioms divergence
#print axioms exponent_limit
#print axioms exponent_bounds
#print axioms eventual_power
#check alpha_power
#check divergence
#check exponent_limit
#check exponent_bounds
end NewmanGeneral
