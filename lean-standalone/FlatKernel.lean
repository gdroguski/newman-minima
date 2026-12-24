module

-- Locally adapted from open-math-agents PR 3834 (commit 22725d2606ffd73f0208ed4d1039dbb8217b7358).
-- Changes for the Newman proof: use a local sign sum instead of FormalConjectures,
-- expose Bounds, and give the final theorem an explicit type and a new name.
-- Split into four modules for bounded memory, with Mathlib 4.35 compatibility edits.
public import FlatCosine

@[expose] public section

/-! Flat Littlewood polynomials exist, by Balister, Bollobás, Morris, Sahasrabudhe and Tiba.
Formalization by Boris Alexeev and OpenAI Codex in https://github.com/plby/lean-proofs.
Copyright (c) 2026 Boris Alexeev. All rights reserved. Released under the Apache 2.0 license.

The Rudin–Shapiro cosine block supplies the lower bound outside a family of exceptional
intervals. A discrepancy argument chooses signs for the odd sine terms so they supply the
lower bound on those intervals. The centered polynomial combines both estimates and
preserves the signs of all coefficients.

The large-degree construction is from the formalization in project PR 3180.
For each remaining degree n ≥ 2, the polynomial z + ⋯ + zⁿ − 1 has no unit-circle
root. Compactness gives bounds in that degree, and finite induction makes them uniform.

Ported from the single-file assembly at
https://github.com/Jayyhk/erdos-lean/blob/aaf98282ccdf700e0422c2ccbc0a131ec6180732/problems/228/Erdos228.lean
-/

namespace Erdos228

open Real (abs_cos_le_one abs_sin_le_one analyticAt_sin continuous_cos continuous_sin
  continuous_sinc cos cos_add_int_mul_two_pi cos_int_mul_two_pi_sub cos_neg
  cos_nonneg_of_mem_Icc exp_log hasDerivAt_sin log log_nonneg log_two_lt_d9 norm_eq_abs
  one_le_sqrt pi_gt_d2 pi_lt_d2 pi_lt_four pi_ne_zero pi_pos sin sin_add_pi
  sin_eq_zero_iff_of_lt_of_lt sin_ge_sub_cube sin_le sin_le_sin_of_le_of_le_pi_div_two
  sin_neg sin_nonneg_of_nonneg_of_le_pi sin_pi_div_two sin_pi_sub
  sin_pos_of_pos_of_lt_pi sin_zero sinc sinc_eq_dslope sinc_neg sinc_of_ne_zero sq_sqrt
  sqrt sqrt_le_iff sqrt_le_sqrt sqrt_mul sqrt_nonneg sqrt_pos sqrt_sq sqrt_sq_eq_abs
  tendsto_sqrt_atTop)
open Finset (abs_sum_le_sum_abs card_le_one card_union_le mem_filter orderIsoOfFin sum_add_distrib
  sum_attach sum_bij sum_congr sum_div sum_eq_single sum_eq_zero sum_image sum_le_sum
  sum_neg_distrib sum_range_add sum_range_sub sum_range_succ sum_sub_distrib sum_subtype
  sum_union)
open Polynomial (card_roots' coeff_C_mul coeff_X_pow_mul' coeff_add coeff_eq_zero_of_degree_lt
  coeff_monomial coeff_one coeff_sub degree_eq_of_le_of_coeff_ne_zero
  degree_le_iff_coeff_zero derivative eval_X eval_add eval_eq_sum eval_finsetSum
  eval_monomial eval_mul eval_pow eval_sub lcoeff lcoeff_apply mem_rootSet mem_roots
  mem_support_iff monomial natDegree_eq_of_le_of_coeff_ne_zero
  natDegree_le_iff_coeff_eq_zero natDegree_mul_le natDegree_sub_le sum_def)
open Complex (abs_im_le_norm abs_re_le_norm add_re exp_nat_mul imLm mul_im mul_re normSq
  normSq_apply normSq_eq_norm_sq norm_I norm_exp_ofReal_mul_I norm_natCast ofRealCLM
  ofReal_im ofReal_re re reCLM reLm sq_norm)
open Fintype (card_coe card_fin card_sum)
open intervalIntegral (integral_add_adjacent_intervals integral_comp_add_right integral_comp_sub_right
  integral_eq_sub_of_hasDerivAt integral_mono_on norm_integral_le_of_norm_le_const)
open Filter (atTop eventually_ge_atTop)
open scoped Real BigOperators

open Bernstein
open Intervals
open GaussianWalk
open ProjectionWalk
open Discrepancy
open KernelClaims
open Rounding
open OddSine

section

namespace Kernel

open scoped Interval
open Real Set MeasureTheory intervalIntegral

lemma two_mul_sin_mul_oddCosSum (n : ℕ) (t : ℝ) :
    2 * sin t * (∑ j ∈ Finset.range n,
      cos (((2 * j + 1 : ℕ) : ℝ) * t)) =
      sin ((2 * n : ℕ) * t) := by
  have hterm (j : ℕ) :
      2 * sin t * cos (((2 * j + 1 : ℕ) : ℝ) * t) =
        sin (((2 * (j + 1) : ℕ) : ℝ) * t) -
          sin (((2 * j : ℕ) : ℝ) * t) := by
    rw [Real.two_mul_sin_mul_cos]
    have hsub : t - ((2 * j + 1 : ℕ) : ℝ) * t =
        -(((2 * j : ℕ) : ℝ) * t) := by
      push_cast
      ring
    have hadd : t + ((2 * j + 1 : ℕ) : ℝ) * t =
        ((2 * (j + 1) : ℕ) : ℝ) * t := by
      push_cast
      ring
    rw [hsub, hadd, sin_neg]
    ring
  calc
    2 * sin t * (∑ j ∈ Finset.range n,
        cos (((2 * j + 1 : ℕ) : ℝ) * t)) =
        ∑ j ∈ Finset.range n,
          (2 * sin t * cos (((2 * j + 1 : ℕ) : ℝ) * t)) := by
            rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range n,
        (sin (((2 * (j + 1) : ℕ) : ℝ) * t) -
          sin (((2 * j : ℕ) : ℝ) * t)) := by
            apply sum_congr rfl
            intro j hj
            exact hterm j
    _ = sin (((2 * n : ℕ) : ℝ) * t) - sin 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul,
        sin_zero] using
        (sum_range_sub
          (fun j : ℕ => sin (((2 * j : ℕ) : ℝ) * t)) n)
    _ = sin ((2 * n : ℕ) * t) := by simp

lemma two_mul_oddCosSum_eq (n : ℕ) {t : ℝ} (ht : sin t ≠ 0) :
    2 * (∑ j ∈ Finset.range n,
      cos (((2 * j + 1 : ℕ) : ℝ) * t)) =
      sin ((2 * n : ℕ) * t) / sin t := by
  have h := two_mul_sin_mul_oddCosSum n t
  apply (eq_div_iff ht).2
  rw [← h]
  ring

lemma two_mul_sin_mul_sin (u v : ℝ) :
    2 * sin u * sin v = cos (u - v) - cos (u + v) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

theorem odd_dirichlet_kernel (n : ℕ) {θ θ₀ : ℝ}
    (hsub : sin (θ - θ₀) ≠ 0) (hadd : sin (θ + θ₀) ≠ 0) :
    4 * (∑ j ∈ Finset.range n,
      sin (((2 * j + 1 : ℕ) : ℝ) * θ₀) *
        sin (((2 * j + 1 : ℕ) : ℝ) * θ)) =
      sin ((2 * n : ℕ) * (θ - θ₀)) / sin (θ - θ₀) -
        sin ((2 * n : ℕ) * (θ + θ₀)) / sin (θ + θ₀) := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, Finset.mul_sum]
  have hprod (j : ℕ) :
      2 * (sin (((2 * j + 1 : ℕ) : ℝ) * θ₀) *
        sin (((2 * j + 1 : ℕ) : ℝ) * θ)) =
        cos (((2 * j + 1 : ℕ) : ℝ) * (θ - θ₀)) -
          cos (((2 * j + 1 : ℕ) : ℝ) * (θ + θ₀)) := by
    calc
      2 * (sin (((2 * j + 1 : ℕ) : ℝ) * θ₀) *
          sin (((2 * j + 1 : ℕ) : ℝ) * θ)) =
          2 * sin (((2 * j + 1 : ℕ) : ℝ) * θ₀) *
            sin (((2 * j + 1 : ℕ) : ℝ) * θ) := by ring
      _ = cos ((((2 * j + 1 : ℕ) : ℝ) * θ₀) -
            (((2 * j + 1 : ℕ) : ℝ) * θ)) -
          cos ((((2 * j + 1 : ℕ) : ℝ) * θ₀) +
            (((2 * j + 1 : ℕ) : ℝ) * θ)) :=
        two_mul_sin_mul_sin _ _
      _ = cos (((2 * j + 1 : ℕ) : ℝ) * (θ - θ₀)) -
          cos (((2 * j + 1 : ℕ) : ℝ) * (θ + θ₀)) := by
            have hneg : (((2 * j + 1 : ℕ) : ℝ) * θ₀) -
                (((2 * j + 1 : ℕ) : ℝ) * θ) =
                -(((2 * j + 1 : ℕ) : ℝ) * (θ - θ₀)) := by ring
            have hplus : (((2 * j + 1 : ℕ) : ℝ) * θ₀) +
                (((2 * j + 1 : ℕ) : ℝ) * θ) =
                ((2 * j + 1 : ℕ) : ℝ) * (θ + θ₀) := by ring
            rw [hneg, cos_neg, hplus]
  rw [sum_congr rfl (fun j _ => hprod j), sum_sub_distrib,
    mul_sub, two_mul_oddCosSum_eq n hsub, two_mul_oddCosSum_eq n hadd]

lemma cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (t : ℝ) := 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hderiv (t : ℝ) :
      deriv f t = -t + t ^ 3 / 6 + sin t := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hderiv]
    have ht0 : 0 ≤ t := by
      rw [interior_Ici, mem_Ioi] at ht
      exact ht.le
    linarith [sin_ge_sub_cube ht0]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 by exact hx) hx
  dsimp [f] at h
  norm_num at h
  exact h

lemma sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (t : ℝ) := t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hderiv (t : ℝ) :
      deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hderiv]
    have ht0 : 0 ≤ t := by
      rw [interior_Ici, mem_Ioi] at ht
      exact ht.le
    linarith [cos_le_taylor_four ht0]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 by exact hx) hx
  dsimp [f] at h
  norm_num at h
  exact h

lemma sinc_le_taylor_four {x : ℝ} (hx : 0 ≤ x) :
    sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
  obtain rfl | hxpos := hx.eq_or_lt
  · norm_num
  rw [sinc_of_ne_zero hxpos.ne']
  apply (div_le_iff₀ hxpos).2
  nlinarith [sin_le_taylor_five hxpos.le]

noncomputable def sineIntegral (b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..b, sinc x

lemma sineIntegral_upper {b : ℝ} (hb : 0 ≤ b) :
    sineIntegral b ≤ b - b ^ 3 / 18 + b ^ 5 / 600 := by
  have hs : IntervalIntegrable sinc volume 0 b :=
    continuous_sinc.intervalIntegrable 0 b
  have hp1 : IntervalIntegrable (fun x : ℝ => 1 - x ^ 2 / 6) volume 0 b :=
    (by fun_prop : Continuous (fun x : ℝ => 1 - x ^ 2 / 6)).intervalIntegrable 0 b
  have hp2 : IntervalIntegrable (fun x : ℝ => x ^ 4 / 120) volume 0 b :=
    (by fun_prop : Continuous (fun x : ℝ => x ^ 4 / 120)).intervalIntegrable 0 b
  have hp : IntervalIntegrable
      (fun x : ℝ => 1 - x ^ 2 / 6 + x ^ 4 / 120) volume 0 b := hp1.add hp2
  have hmono := integral_mono_on hb hs hp
    (fun x hx => sinc_le_taylor_four hx.1)
  calc
    sineIntegral b = ∫ x in (0 : ℝ)..b, sinc x := rfl
    _ ≤ ∫ x in (0 : ℝ)..b, (1 - x ^ 2 / 6 + x ^ 4 / 120) := hmono
    _ = b - b ^ 3 / 18 + b ^ 5 / 600 := by
      rw [intervalIntegral.integral_add hp1 hp2]
      simp [intervalIntegral.integral_sub, intervalIntegral.integral_div, integral_pow]
      ring

theorem sineIntegral_pi_lt_two : sineIntegral π < 2 := by
  have hSi := sineIntegral_upper pi_pos.le
  have hpi : π < (3.15 : ℝ) := pi_lt_d2
  have hcube : (3.14 : ℝ) ^ 3 < π ^ 3 :=
    pow_lt_pow_left₀ pi_gt_d2 (by norm_num) (by norm_num)
  have hfifth : π ^ 5 < (3.15 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num)
  norm_num at hpi hcube hfifth ⊢
  nlinarith

end Kernel

end

open Kernel


section

namespace OddKernelIdentity

open scoped Interval
open Set MeasureTheory

noncomputable section

def oddKernel (n : ℕ) (x θ : ℝ) : ℝ :=
  4 * ∑ j ∈ Finset.range n,
    sin ((oddFrequency j : ℝ) * x) *
      sin ((oddFrequency j : ℝ) * θ)

def integratedOddKernel (n : ℕ) (I : RealInterval)
    (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2, oddKernel n x θ

theorem integratedOddKernel_eq_sum (n : ℕ)
    (I : RealInterval) (θ : ℝ) :
    integratedOddKernel n I θ =
      4 * ∑ j ∈ Finset.range n,
        (∫ x in I.1..I.2,
          sin ((oddFrequency j : ℝ) * x)) *
            sin ((oddFrequency j : ℝ) * θ) := by
  classical
  simp only [integratedOddKernel, oddKernel,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const]
  · intro j hj
    exact (by fun_prop : Continuous (fun x : ℝ ↦
      sin ((oddFrequency j : ℝ) * x) *
        sin ((oddFrequency j : ℝ) * θ))).intervalIntegrable _ _

theorem targetSine_eq_sum_integratedOddKernel {n : ℕ}
    (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) :
    targetSine F α θ =
      (K * sqrt n) *
        ∑ I : ↥F.base, α I * integratedOddKernel n I.1 θ := by
  classical
  rw [show targetSine F α θ =
      ∑ j ∈ Finset.range n,
        (∑ I : ↥F.base,
          α I * (4 * K * sqrt n *
            ∫ x in I.1.1..I.1.2,
              sin ((oddFrequency j : ℝ) * x))) *
          sin ((oddFrequency j : ℝ) * θ) by
    simp only [targetSine,
      oddSineSum]
    apply sum_congr rfl
    intro j hj
    rw [fourierTarget,
      dite_eq_left (Finset.mem_range.mp hj)]
  ]
  simp_rw [integratedOddKernel_eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro I hI
  apply sum_congr rfl
  intro j hj
  ring

theorem targetSine_div_eq_sum_integratedOddKernel {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) :
    targetSine F α θ /
        (K * sqrt n) =
      ∑ I : ↥F.base, α I * integratedOddKernel n I.1 θ := by
  rw [targetSine_eq_sum_integratedOddKernel]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num [K])
    (Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)))

theorem oddKernel_eq_quotient (n : ℕ) {x θ : ℝ}
    (hsub : sin (x - θ) ≠ 0)
    (hadd : sin (x + θ) ≠ 0) :
    oddKernel n x θ =
      sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
        sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ) := by
  simpa [oddKernel, oddFrequency, mul_comm] using
    (odd_dirichlet_kernel n
      (θ := x) (θ₀ := θ) hsub hadd)

theorem oddKernel_eq_quotient_of_theta_mem_Icc (n : ℕ) {x θ : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < π / 2)
    (hθ : θ ∈ Icc 0 (π / 2))
    (hxt : x ≠ θ) :
    oddKernel n x θ =
      sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
        sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ) := by
  rcases hθ with ⟨ht₀, ht₁⟩
  apply oddKernel_eq_quotient
  · intro hzero
    have hdiff : x - θ = 0 :=
      (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos])
        (by linarith [pi_pos])).mp hzero
    exact hxt (sub_eq_zero.mp hdiff)
  · intro hzero
    have hsum : x + θ = 0 :=
      (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos])
        (by linarith [pi_pos])).mp hzero
    linarith

theorem integral_oddKernel_eq_quotient_of_theta_mem_Icc (n : ℕ)
    {a b θ : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < π / 2)
    (hθ : θ ∈ Icc 0 (π / 2)) :
    (∫ x in a..b, oddKernel n x θ) =
      ∫ x in a..b,
        (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
          sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)) := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume θ] with x hxt hx
  rw [uIoc_of_le hab] at hx
  exact oddKernel_eq_quotient_of_theta_mem_Icc n
    (ha.trans hx.1) (hx.2.trans_lt hb) hθ hxt

theorem integratedOddKernel_eq_quotient_of_mem_base_theta_mem_Icc {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n)
    (I : RealInterval) (hI : I ∈ F.base)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    integratedOddKernel n I θ =
      ∫ x in I.1..I.2,
        (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
          sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)) := by
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast hn
  have hmesh : 0 < 100 * π / (n : ℝ) := by positivity
  apply integral_oddKernel_eq_quotient_of_theta_mem_Icc n
  · exact F.ordered I hI
  · linarith [F.away_from_axes I hI |>.1]
  · linarith [F.away_from_axes I hI |>.2]
  · exact hθ

theorem targetSine_div_eq_sum_quotientIntegral_of_theta_mem_Icc {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n)
    (α : ↥F.base → ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    targetSine F α θ /
        (K * sqrt n) =
      ∑ I : ↥F.base, α I *
        ∫ x in I.1.1..I.1.2,
          (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
            sin ((2 * n : ℕ) * (x + θ)) /
              sin (x + θ)) := by
  rw [targetSine_div_eq_sum_integratedOddKernel hn]
  apply sum_congr rfl
  intro I hI
  rw [integratedOddKernel_eq_quotient_of_mem_base_theta_mem_Icc
    hn F I.1 I.2 hθ]

end

end OddKernelIdentity

end

section

namespace KernelNearGeometry

open Set

noncomputable section

open OddSine

def intervalGap (θ : ℝ) (I : RealInterval) : ℝ :=
  max (I.1 - θ) (max (θ - I.2) 0)

theorem intervalGap_eq_zero_of_mem {θ : ℝ} {I : RealInterval}
    (hθ : InInterval I θ) :
    intervalGap θ I = 0 := by
  rw [InInterval, mem_Icc] at hθ
  simp only [intervalGap]
  rw [max_eq_right (sub_nonpos.mpr hθ.2)]
  rw [max_eq_right (sub_nonpos.mpr hθ.1)]

theorem intervalGap_eq_left {θ : ℝ} {I : RealInterval}
    (hI : I.1 ≤ I.2) (hθ : θ ≤ I.1) :
    intervalGap θ I = I.1 - θ := by
  have hθ' : θ ≤ I.2 := hθ.trans hI
  simp only [intervalGap]
  rw [max_eq_right (sub_nonpos.mpr hθ')]
  rw [max_eq_left (sub_nonneg.mpr hθ)]

theorem intervalGap_eq_right {θ : ℝ} {I : RealInterval}
    (hI : I.1 ≤ I.2) (hθ : I.2 ≤ θ) :
    intervalGap θ I = θ - I.2 := by
  have hθ' : I.1 ≤ θ := hI.trans hθ
  simp only [intervalGap]
  rw [max_eq_left (sub_nonneg.mpr hθ)]
  rw [max_eq_right]
  exact (sub_nonpos.mpr hθ').trans (sub_nonneg.mpr hθ)

def Near (n : ℕ) (θ : ℝ) (I : RealInterval) : Prop :=
  intervalGap θ I < π / n

noncomputable def nearIntervals {n : ℕ} (F : IntervalFamily n) (θ : ℝ) :
    Finset RealInterval :=
  @Finset.filter _ (Near n θ) (Classical.decPred _) F.base

def InBaseUnion {n : ℕ} (F : IntervalFamily n) (θ : ℝ) : Prop :=
  ∃ I ∈ F.base, InInterval I θ

noncomputable def nearLeftIntervals {n : ℕ} (F : IntervalFamily n) (θ : ℝ) :
    Finset RealInterval :=
  @Finset.filter _ (fun I ↦ Near n θ I ∧ I.2 < θ)
    (Classical.decPred _) F.base

noncomputable def nearRightIntervals {n : ℕ} (F : IntervalFamily n) (θ : ℝ) :
    Finset RealInterval :=
  @Finset.filter _ (fun I ↦ Near n θ I ∧ θ < I.1)
    (Classical.decPred _) F.base

noncomputable def nearBaseIntervals {n : ℕ} (F : IntervalFamily n)
    (θ : ℝ) : Finset ↥F.base :=
  @Finset.filter ↥F.base (fun I ↦ Near n θ I.1)
    (Classical.decPred _) Finset.univ

theorem nearIntervals_eq_image_nearBaseIntervals {n : ℕ}
    (F : IntervalFamily n) (θ : ℝ) :
    nearIntervals F θ =
      (nearBaseIntervals F θ).image (fun I ↦ I.1) := by
  classical
  ext I
  simp [nearIntervals, nearBaseIntervals, and_comm]

theorem eq_of_mem_intervals {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ} {I J : RealInterval}
    (hI : I ∈ F.base) (hJ : J ∈ F.base)
    (hθI : InInterval I θ) (hθJ : InInterval J θ) :
    I = J := by
  by_contra hne
  have hsep := F.separated hI hJ hne θ hθI θ hθJ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi : 0 < π / (n : ℝ) := div_pos pi_pos hnR
  exact (not_le_of_gt hpi) (by simpa using hsep)

theorem intervalGap_ge_of_mem_of_ne {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ} {I J : RealInterval}
    (hI : I ∈ F.base) (hJ : J ∈ F.base) (hne : I ≠ J)
    (hθ : InInterval I θ) :
    π / n ≤ intervalGap θ J := by
  have hnotJ : ¬InInterval J θ := by
    intro hθJ
    exact hne (eq_of_mem_intervals hn F hI hJ hθ hθJ)
  rw [InInterval, mem_Icc] at hnotJ
  rcases not_and_or.mp hnotJ with hleft | hright
  · have hleft' : θ < J.1 := lt_of_not_ge hleft
    rw [intervalGap_eq_left (F.ordered J hJ) hleft'.le]
    have hsep := F.separated hI hJ hne θ hθ J.1
      ⟨le_rfl, F.ordered J hJ⟩
    rw [abs_of_neg (sub_neg.mpr hleft')] at hsep
    linarith
  · have hright' : J.2 < θ := lt_of_not_ge hright
    rw [intervalGap_eq_right (F.ordered J hJ) hright'.le]
    have hsep := F.separated hI hJ hne θ hθ J.2
      ⟨F.ordered J hJ, le_rfl⟩
    rw [abs_of_pos (sub_pos.mpr hright')] at hsep
    exact hsep

theorem nearBaseIntervals_eq_singleton_of_mem {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ} {I : RealInterval}
    (hI : I ∈ F.base) (hθ : InInterval I θ) :
    nearBaseIntervals F θ = {⟨I, hI⟩} := by
  classical
  ext J
  simp only [nearBaseIntervals, mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hnear
    apply Subtype.ext
    by_contra hne
    have hgap := intervalGap_ge_of_mem_of_ne hn F hI J.property
      (fun h ↦ hne h.symm) hθ
    exact (not_lt_of_ge hgap) hnear
  · intro hJI
    subst J
    rw [Near, intervalGap_eq_zero_of_mem hθ]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos pi_pos hnR

theorem card_nearBaseIntervals_eq_card_nearIntervals {n : ℕ}
    (F : IntervalFamily n) (θ : ℝ) :
    (nearBaseIntervals F θ).card = (nearIntervals F θ).card := by
  rw [nearIntervals_eq_image_nearBaseIntervals]
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm

theorem nearIntervals_eq_left_union_right_of_not_inBaseUnion {n : ℕ}
    (F : IntervalFamily n) {θ : ℝ}
    (hout : ¬InBaseUnion F θ) :
    nearIntervals F θ =
      nearLeftIntervals F θ ∪ nearRightIntervals F θ := by
  classical
  ext I
  simp only [nearIntervals, nearLeftIntervals, nearRightIntervals,
    mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hI, hnear⟩
    have hnot : ¬InInterval I θ := fun h ↦ hout ⟨I, hI, h⟩
    rw [InInterval, mem_Icc] at hnot
    rcases not_and_or.mp hnot with hright | hleft
    · exact Or.inr ⟨hI, hnear, lt_of_not_ge hright⟩
    · exact Or.inl ⟨hI, hnear, lt_of_not_ge hleft⟩
  · rintro (hleft | hright)
    · exact ⟨hleft.1, hleft.2.1⟩
    · exact ⟨hright.1, hright.2.1⟩

theorem card_nearLeftIntervals_le_one {n : ℕ} (_hn : 0 < n)
    (F : IntervalFamily n) (θ : ℝ) :
    (nearLeftIntervals F θ).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro I hI J hJ
  simp only [nearLeftIntervals, mem_filter] at hI hJ
  by_contra hne
  have hsep := F.separated hI.1 hJ.1 hne I.2
    ⟨F.ordered I hI.1, le_rfl⟩ J.2 ⟨F.ordered J hJ.1, le_rfl⟩
  have hgapI : θ - I.2 < π / n := by
    rw [← intervalGap_eq_right (F.ordered I hI.1) hI.2.2.le]
    exact hI.2.1
  have hgapJ : θ - J.2 < π / n := by
    rw [← intervalGap_eq_right (F.ordered J hJ.1) hJ.2.2.le]
    exact hJ.2.1
  have habs : |I.2 - J.2| < π / n := by
    rw [abs_lt]
    constructor <;> linarith [hI.2.2, hJ.2.2]
  exact (not_lt_of_ge hsep) habs

theorem card_nearRightIntervals_le_one {n : ℕ} (_hn : 0 < n)
    (F : IntervalFamily n) (θ : ℝ) :
    (nearRightIntervals F θ).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro I hI J hJ
  simp only [nearRightIntervals, mem_filter] at hI hJ
  by_contra hne
  have hsep := F.separated hI.1 hJ.1 hne I.1
    ⟨le_rfl, F.ordered I hI.1⟩ J.1 ⟨le_rfl, F.ordered J hJ.1⟩
  have hgapI : I.1 - θ < π / n := by
    rw [← intervalGap_eq_left (F.ordered I hI.1) hI.2.2.le]
    exact hI.2.1
  have hgapJ : J.1 - θ < π / n := by
    rw [← intervalGap_eq_left (F.ordered J hJ.1) hJ.2.2.le]
    exact hJ.2.1
  have habs : |I.1 - J.1| < π / n := by
    rw [abs_lt]
    constructor <;> linarith [hI.2.2, hJ.2.2]
  exact (not_lt_of_ge hsep) habs

theorem card_nearIntervals_le_two_of_not_inBaseUnion {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (hout : ¬InBaseUnion F θ) :
    (nearIntervals F θ).card ≤ 2 := by
  rw [nearIntervals_eq_left_union_right_of_not_inBaseUnion F hout]
  calc
    (nearLeftIntervals F θ ∪ nearRightIntervals F θ).card ≤
        (nearLeftIntervals F θ).card +
          (nearRightIntervals F θ).card :=
      card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add
      (card_nearLeftIntervals_le_one hn F θ)
      (card_nearRightIntervals_le_one hn F θ)
    _ = 2 := rfl

theorem card_nearBaseIntervals_le_two_of_not_inBaseUnion {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n) {θ : ℝ}
    (hout : ¬InBaseUnion F θ) :
    (nearBaseIntervals F θ).card ≤ 2 := by
  rw [card_nearBaseIntervals_eq_card_nearIntervals]
  exact card_nearIntervals_le_two_of_not_inBaseUnion hn F hout

theorem existsUnique_baseInterval_of_dangerous_firstQuadrant {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    (hdangerous : IsDangerous F θ) :
    ∃! I : RealInterval, I ∈ F.base ∧ InInterval I θ := by
  rcases hdangerous with ⟨I, hI, hmain | hneg | hreflect | htranslate⟩
  · refine ⟨I, ⟨hI, hmain⟩, ?_⟩
    rintro J ⟨hJ, hθJ⟩
    exact eq_of_mem_intervals hn F hJ hI hθJ hmain
  · have hquadI := F.in_first_quadrant I hI
    rw [InInterval, mem_Icc] at hneg
    have hθ0 : θ = 0 := by linarith [hθ.1, hquadI.1, hneg.1]
    have hmain : InInterval I θ := by
      rw [InInterval, mem_Icc]
      simpa [hθ0] using hneg
    refine ⟨I, ⟨hI, hmain⟩, ?_⟩
    rintro J ⟨hJ, hθJ⟩
    exact eq_of_mem_intervals hn F hJ hI hθJ hmain
  · have hquadI := F.in_first_quadrant I hI
    rw [InInterval, mem_Icc] at hreflect
    have hθMid : θ = π / 2 := by
      linarith [hθ.2, hquadI.2, hreflect.2]
    have harg : π - θ = θ := by
      rw [hθMid]
      ring
    have hmain : InInterval I θ := by
      rw [InInterval, mem_Icc, ← harg]
      exact hreflect
    refine ⟨I, ⟨hI, hmain⟩, ?_⟩
    rintro J ⟨hJ, hθJ⟩
    exact eq_of_mem_intervals hn F hJ hI hθJ hmain
  · have hquadI := F.in_first_quadrant I hI
    rw [InInterval, mem_Icc] at htranslate
    exfalso
    nlinarith [hθ.2, hquadI.1, htranslate.1, pi_pos]

theorem existsUnique_baseSubtype_of_dangerous_firstQuadrant {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    (hdangerous : IsDangerous F θ) :
    ∃! I : ↥F.base, InInterval I.1 θ := by
  obtain ⟨I, hI, hunique⟩ :=
    existsUnique_baseInterval_of_dangerous_firstQuadrant hn F hθ hdangerous
  refine ⟨⟨I, hI.1⟩, hI.2, ?_⟩
  intro J hθJ
  apply Subtype.ext
  exact hunique J.1 ⟨J.property, hθJ⟩

theorem sum_nearBaseIntervals_eq_of_mem {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ} {I : RealInterval}
    (hI : I ∈ F.base) (hθ : InInterval I θ)
    (f : ↥F.base → ℝ) :
    ∑ J ∈ nearBaseIntervals F θ, f J = f ⟨I, hI⟩ := by
  rw [nearBaseIntervals_eq_singleton_of_mem hn F hI hθ]
  simp

theorem abs_sum_nearBaseIntervals_le_two_mul_of_not_inBaseUnion {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n) {θ C : ℝ}
    (hout : ¬InBaseUnion F θ) (hC : 0 ≤ C)
    (f : ↥F.base → ℝ)
    (hf : ∀ I ∈ nearBaseIntervals F θ, |f I| ≤ C) :
    |∑ I ∈ nearBaseIntervals F θ, f I| ≤ 2 * C := by
  classical
  have hcard := card_nearBaseIntervals_le_two_of_not_inBaseUnion hn F hout
  calc
    |∑ I ∈ nearBaseIntervals F θ, f I| ≤
        ∑ I ∈ nearBaseIntervals F θ, |f I| := by
          exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I ∈ nearBaseIntervals F θ, C := by
      exact sum_le_sum fun I hI ↦ hf I hI
    _ = ((nearBaseIntervals F θ).card : ℝ) * C := by simp
    _ ≤ 2 * C := by
      gcongr
      exact_mod_cast hcard

end

end KernelNearGeometry

end

open KernelNearGeometry


section
namespace SineIntegralGrid

open scoped Interval
open Real Set MeasureTheory intervalIntegral

noncomputable section

private def lowerSincPolynomial (x : ℝ) : ℝ :=
  1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040

private def geometricLower (x : ℝ) : ℝ :=
  1 - x / π + (x / π) ^ 2 - (x / π) ^ 3

private lemma sin_taylor_seven_le {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  let q (t : ℝ) := cos t -
    (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hqderiv (t : ℝ) :
      deriv q t = -sin t + t - t ^ 3 / 6 + t ^ 5 / 120 := by
    simp (disch := fun_prop) [q]
    ring
  have hqmono : MonotoneOn q (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hqderiv]
    have ht0 : 0 ≤ t := by
      rw [interior_Ici, mem_Ioi] at ht
      exact ht.le
    linarith [sin_le_taylor_five ht0]
  have hq {t : ℝ} (ht : 0 ≤ t) :
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ cos t := by
    have h := hqmono (show (0 : ℝ) ∈ Ici 0 by simp)
      (show t ∈ Ici 0 by exact ht) ht
    dsimp [q] at h
    norm_num at h
    linarith
  let f (t : ℝ) := sin t -
    (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hfderiv (t : ℝ) :
      deriv f t = cos t -
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
    simp (disch := fun_prop) [f]
    ring
  have hfmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hfderiv]
    have ht0 : 0 ≤ t := by
      rw [interior_Ici, mem_Ioi] at ht
      exact ht.le
    linarith [hq ht0]
  have h := hfmono (show (0 : ℝ) ∈ Ici 0 by simp)
    (show x ∈ Ici 0 by exact hx) hx
  dsimp [f] at h
  norm_num at h
  linarith

private lemma lowerSincPolynomial_le_sinc {x : ℝ} (hx : 0 ≤ x) :
    lowerSincPolynomial x ≤ sinc x := by
  obtain rfl | hxpos := hx.eq_or_lt
  · norm_num [lowerSincPolynomial]
  rw [sinc_of_ne_zero hxpos.ne']
  apply (le_div_iff₀ hxpos).2
  have h := sin_taylor_seven_le hxpos.le
  dsimp [lowerSincPolynomial]
  nlinarith

private lemma sinc_nonneg_on_zero_pi {x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x ≤ π) : 0 ≤ sinc x := by
  obtain rfl | hxpos := hx0.eq_or_lt
  · simp
  rw [sinc_of_ne_zero hxpos.ne']
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx0 hxpi) hx0

private lemma geometricLower_nonneg {x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x ≤ π) : 0 ≤ geometricLower x := by
  have hpi : 0 < π := pi_pos
  have hu0 : 0 ≤ x / π := div_nonneg hx0 hpi.le
  have hu1 : x / π ≤ 1 := (div_le_one hpi).2 hxpi
  dsimp [geometricLower]
  nlinarith [sq_nonneg (x / π)]

private lemma geometricLower_le_weight {x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x ≤ π) :
    geometricLower x ≤ π / (x + π) := by
  have hpi : 0 < π := pi_pos
  have hxpi_pos : 0 < x + π := add_pos_of_nonneg_of_pos hx0 hpi
  apply (le_div_iff₀ hxpi_pos).2
  dsimp [geometricLower]
  field_simp
  ring_nf
  nlinarith [sq_nonneg (x ^ 2)]

private lemma sinc_add_pi_eq_weight (x : ℝ) (hx0 : 0 ≤ x)
    (hxpi : x ≤ π) :
    sinc x + sinc (x + π) =
      sinc x * (π / (x + π)) := by
  by_cases hx : x = 0
  · subst x
    simp [sinc_of_ne_zero pi_ne_zero]
  have hxpi0 : x + π ≠ 0 := by positivity
  rw [sinc_of_ne_zero hx, sinc_of_ne_zero hxpi0, sin_add_pi]
  field_simp
  ring

private lemma polynomial_pair_le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) π) :
    lowerSincPolynomial x * geometricLower x ≤
      sinc x + sinc (x + π) := by
  have hsinc0 := sinc_nonneg_on_zero_pi hx.1 hx.2
  have hpoly := lowerSincPolynomial_le_sinc hx.1
  have hgeom0 := geometricLower_nonneg hx.1 hx.2
  have hweight := geometricLower_le_weight hx.1 hx.2
  rw [sinc_add_pi_eq_weight x hx.1 hx.2]
  exact (mul_le_mul_of_nonneg_right hpoly hgeom0).trans
    (mul_le_mul_of_nonneg_left hweight hsinc0)

private lemma integral_polynomial_pair :
    (∫ x in (0 : ℝ)..π,
      lowerSincPolynomial x * geometricLower x) =
      -(73 * π ^ 7) / 12700800 +
        43 * π ^ 5 / 100800 - 7 * π ^ 3 / 360 +
          7 * π / 12 := by
  let F (x : ℝ) :=
    -x ^ 7 / 35280 + x ^ 5 / 600 - x ^ 3 / 18 + x +
    x ^ 8 / (40320 * π) - x ^ 6 / (720 * π) +
    x ^ 4 / (24 * π) - x ^ 2 / (2 * π) -
    x ^ 9 / (45360 * π ^ 2) + x ^ 7 / (840 * π ^ 2) -
    x ^ 5 / (30 * π ^ 2) + x ^ 3 / (3 * π ^ 2) +
    x ^ 10 / (50400 * π ^ 3) - x ^ 8 / (960 * π ^ 3) +
    x ^ 6 / (36 * π ^ 3) - x ^ 4 / (4 * π ^ 3)
  rw [integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun x => lowerSincPolynomial x * geometricLower x)]
  · dsimp [F]
    field_simp [pi_ne_zero]
    ring
  · intro x hx
    have hdiff : DifferentiableAt ℝ F x := by
      dsimp [F]
      fun_prop
    have hderiv : deriv F x =
        lowerSincPolynomial x * geometricLower x := by
      simp (disch := fun_prop) [F, lowerSincPolynomial, geometricLower]
      field_simp [pi_ne_zero]
      ring
    rw [← hderiv]
    exact hdiff.hasDerivAt
  · exact (by fun_prop : Continuous
      (fun x : ℝ => (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) *
        (1 - x / π + (x / π) ^ 2 - (x / π) ^ 3))).intervalIntegrable _ _

private lemma four_thirds_lt_integral_polynomial_pair :
    (4 : ℝ) / 3 < ∫ x in (0 : ℝ)..π,
      lowerSincPolynomial x * geometricLower x := by
  rw [integral_polynomial_pair]
  have hpi : (3.14 : ℝ) < π := pi_gt_d2
  have hpi' : π < (3.15 : ℝ) := pi_lt_d2
  have h3 : π ^ 3 < (3.15 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hpi' pi_pos.le (by norm_num)
  have h5 : (3.14 : ℝ) ^ 5 < π ^ 5 :=
    pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
  have h7 : π ^ 7 < (3.15 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hpi' pi_pos.le (by norm_num)
  norm_num at hpi hpi' h3 h5 h7 ⊢
  linarith

theorem four_thirds_lt_sineIntegral_two_pi :
    (4 : ℝ) / 3 < sineIntegral (2 * π) := by
  have hsinc : IntervalIntegrable sinc volume (0 : ℝ) π :=
    continuous_sinc.intervalIntegrable _ _
  have hsinc' : IntervalIntegrable (fun x : ℝ => sinc (x + π))
      volume (0 : ℝ) π :=
    (continuous_sinc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hpoly : IntervalIntegrable
      (fun x : ℝ => lowerSincPolynomial x * geometricLower x)
      volume (0 : ℝ) π :=
    (by fun_prop : Continuous
      (fun x : ℝ => (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) *
        (1 - x / π + (x / π) ^ 2 - (x / π) ^ 3))).intervalIntegrable _ _
  have hmono := integral_mono_on pi_pos.le hpoly
    (hsinc.add hsinc') polynomial_pair_le
  calc
    (4 : ℝ) / 3 < ∫ x in (0 : ℝ)..π,
        lowerSincPolynomial x * geometricLower x :=
      four_thirds_lt_integral_polynomial_pair
    _ ≤ ∫ x in (0 : ℝ)..π,
        (sinc x + sinc (x + π)) := hmono
    _ = sineIntegral (2 * π) := by
      rw [intervalIntegral.integral_add hsinc hsinc']
      rw [integral_comp_add_right sinc Real.pi]
      have hadd := integral_add_adjacent_intervals hsinc
        (continuous_sinc.intervalIntegrable π (2 * π))
      unfold sineIntegral
      convert hadd using 1 <;> ring

private def evenPoint (k : ℕ) : ℝ := (k : ℝ) * (2 * π)

private lemma evenPoint_nonneg (k : ℕ) : 0 ≤ evenPoint k :=
  mul_nonneg (Nat.cast_nonneg k) (by positivity)

private lemma evenPoint_pos {k : ℕ} (hk : 0 < k) : 0 < evenPoint k := by
  dsimp [evenPoint]
  exact mul_pos (by exact_mod_cast hk) (by positivity)

private lemma sin_evenPoint_add (k : ℕ) (x : ℝ) :
    sin (evenPoint k + x) = sin x := by
  rw [add_comm]
  exact Real.sin_add_nat_mul_two_pi x k

private lemma sinc_even_pair_nonneg {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π) :
    0 ≤ sinc (evenPoint k + x) +
      sinc (evenPoint k + π + x) := by
  have hc : 0 < evenPoint k := evenPoint_pos hk
  have hcx : 0 < evenPoint k + x := add_pos_of_pos_of_nonneg hc hx0
  have hcxpi : 0 < evenPoint k + π + x := by positivity
  have hsin : 0 ≤ sin x :=
    sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  rw [sinc_of_ne_zero hcx.ne', sinc_of_ne_zero hcxpi.ne']
  rw [sin_evenPoint_add]
  have hphase : evenPoint k + π + x = evenPoint k + (x + π) := by ring
  rw [hphase, sin_evenPoint_add, sin_add_pi]
  have hden : evenPoint k + x ≤ evenPoint k + (x + π) := by
    linarith [pi_pos]
  have hrecip := one_div_le_one_div_of_le hcx hden
  calc
    0 ≤ sin x *
        (1 / (evenPoint k + x) - 1 / (evenPoint k + (x + π))) :=
      mul_nonneg hsin (sub_nonneg.2 hrecip)
    _ = sin x / (evenPoint k + x) +
        -sin x / (evenPoint k + (x + π)) := by ring

private lemma sinc_odd_pair_nonpos (k : ℕ)
    {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π) :
    sinc (evenPoint k + π + x) +
      sinc (evenPoint (k + 1) + x) ≤ 0 := by
  have hfirst : 0 < evenPoint k + π + x := by
    have := evenPoint_nonneg k
    positivity
  have hsecond : 0 < evenPoint (k + 1) + x := by
    apply add_pos_of_pos_of_nonneg
    · exact evenPoint_pos (Nat.succ_pos k)
    · exact hx0
  have hsin : 0 ≤ sin x :=
    sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  rw [sinc_of_ne_zero hfirst.ne', sinc_of_ne_zero hsecond.ne']
  have hphase1 : evenPoint k + π + x = evenPoint k + (x + π) := by ring
  rw [hphase1, sin_evenPoint_add, sin_add_pi, sin_evenPoint_add]
  have heven : evenPoint (k + 1) = evenPoint k + 2 * π := by
    simp [evenPoint]
    ring
  have hden : evenPoint k + (x + π) ≤ evenPoint (k + 1) + x := by
    rw [heven]
    linarith [pi_pos]
  have hfirst' : 0 < evenPoint k + (x + π) := by
    linarith
  have hrecip := one_div_le_one_div_of_le hfirst' hden
  calc
    -sin x / (evenPoint k + (x + π)) +
        sin x / (evenPoint (k + 1) + x) =
        sin x *
          (1 / (evenPoint (k + 1) + x) -
            1 / (evenPoint k + (x + π))) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsin (sub_nonpos.2 hrecip)

private lemma integral_nonpos_of_nonpos {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc a b, f x ≤ 0) :
    (∫ x in a..b, f x) ≤ 0 := by
  have h := intervalIntegral.integral_nonneg (μ := volume) hab
    (fun x hx => neg_nonneg.2 (hf x hx))
  rw [intervalIntegral.integral_neg] at h
  linarith

private lemma even_full_block_nonneg {k : ℕ} (hk : 0 < k) :
    0 ≤ ∫ x in evenPoint k..evenPoint (k + 1), sinc x := by
  have hs : IntervalIntegrable sinc volume
      (evenPoint k) (evenPoint k + π) :=
    continuous_sinc.intervalIntegrable _ _
  have hs' : IntervalIntegrable sinc volume
      (evenPoint k + π) (evenPoint (k + 1)) :=
    continuous_sinc.intervalIntegrable _ _
  have hshift1 := integral_comp_add_right sinc (evenPoint k)
    (a := (0 : ℝ)) (b := π)
  have hshift2 := integral_comp_add_right sinc
    (evenPoint k + π) (a := (0 : ℝ)) (b := π)
  have hp : 0 ≤ ∫ x in (0 : ℝ)..π,
      (sinc (evenPoint k + x) +
        sinc (evenPoint k + π + x)) := by
    apply intervalIntegral.integral_nonneg pi_pos.le
    intro x hx
    exact sinc_even_pair_nonneg hk hx.1 hx.2
  have hadd := integral_add_adjacent_intervals hs hs'
  have hi1 : (∫ x in evenPoint k..evenPoint k + π, sinc x) =
      ∫ x in (0 : ℝ)..π, sinc (evenPoint k + x) := by
    rw [add_comm (evenPoint k)]
    convert hshift1.symm using 1 <;> ring
  have hi2 : (∫ x in evenPoint k + Real.pi..evenPoint (k + 1), sinc x) =
      ∫ x in (0 : ℝ)..π, sinc (evenPoint k + π + x) := by
    convert hshift2.symm using 1 <;> simp [evenPoint] <;> ring
  rw [← hadd]
  rw [hi1, hi2]
  have ha : IntervalIntegrable (fun x : ℝ => sinc (evenPoint k + x))
      volume (0 : ℝ) π := by
    exact (continuous_sinc.comp
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hb : IntervalIntegrable
      (fun x : ℝ => sinc (evenPoint k + π + x))
      volume (0 : ℝ) π := by
    exact (continuous_sinc.comp
      ((continuous_const.add continuous_const).add continuous_id)).intervalIntegrable _ _
  have hsum := intervalIntegral.integral_add ha hb
  rw [← hsum]
  exact hp

private lemma odd_full_block_nonpos (k : ℕ) :
    (∫ x in evenPoint k + Real.pi..evenPoint (k + 1) + π,
      sinc x) ≤ 0 := by
  have hs : IntervalIntegrable sinc volume
      (evenPoint k + π) (evenPoint (k + 1)) :=
    continuous_sinc.intervalIntegrable _ _
  have hs' : IntervalIntegrable sinc volume
      (evenPoint (k + 1)) (evenPoint (k + 1) + π) :=
    continuous_sinc.intervalIntegrable _ _
  have hshift1 := integral_comp_add_right sinc
    (evenPoint k + π) (a := (0 : ℝ)) (b := π)
  have hshift2 := integral_comp_add_right sinc
    (evenPoint (k + 1)) (a := (0 : ℝ)) (b := π)
  have hp : (∫ x in (0 : ℝ)..π,
      (sinc (evenPoint k + π + x) +
        sinc (evenPoint (k + 1) + x))) ≤ 0 := by
    apply integral_nonpos_of_nonpos pi_pos.le
    intro x hx
    exact sinc_odd_pair_nonpos k hx.1 hx.2
  have hadd := integral_add_adjacent_intervals hs hs'
  have hi1 : (∫ x in evenPoint k + Real.pi..evenPoint (k + 1), sinc x) =
      ∫ x in (0 : ℝ)..π, sinc (evenPoint k + π + x) := by
    convert hshift1.symm using 1 <;> simp [evenPoint] <;> ring
  have hi2 : (∫ x in evenPoint (k + 1)..evenPoint (k + 1) + π,
      sinc x) =
      ∫ x in (0 : ℝ)..π, sinc (evenPoint (k + 1) + x) := by
    rw [add_comm (evenPoint (k + 1))]
    convert hshift2.symm using 1 <;> ring
  rw [← hadd]
  rw [hi1, hi2]
  have ha : IntervalIntegrable
      (fun x : ℝ => sinc (evenPoint k + π + x))
      volume (0 : ℝ) π := by
    exact (continuous_sinc.comp
      ((continuous_const.add continuous_const).add continuous_id)).intervalIntegrable _ _
  have hb : IntervalIntegrable
      (fun x : ℝ => sinc (evenPoint (k + 1) + x))
      volume (0 : ℝ) π := by
    exact (continuous_sinc.comp
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hsum := intervalIntegral.integral_add ha hb
  rw [← hsum]
  exact hp

private lemma sinc_nonneg_even_half (k : ℕ) {x : ℝ}
    (hlo : evenPoint k ≤ x) (hhi : x ≤ evenPoint k + π) :
    0 ≤ sinc x := by
  by_cases hx : x = 0
  · subst x
    simp
  have hx0 : 0 ≤ x := (evenPoint_nonneg k).trans hlo
  have ht0 : 0 ≤ x - evenPoint k := sub_nonneg.2 hlo
  have htpi : x - evenPoint k ≤ π := by linarith
  have hsin_t : 0 ≤ sin (x - evenPoint k) :=
    sin_nonneg_of_nonneg_of_le_pi ht0 htpi
  have hphase : evenPoint k + (x - evenPoint k) = x := by ring
  have hsin : sin x = sin (x - evenPoint k) := by
    calc
      sin x = sin (evenPoint k + (x - evenPoint k)) :=
        congrArg sin hphase.symm
      _ = sin (x - evenPoint k) := sin_evenPoint_add _ _
  rw [sinc_of_ne_zero hx, hsin]
  exact div_nonneg hsin_t hx0

private lemma sinc_nonpos_odd_half (k : ℕ) {x : ℝ}
    (hlo : evenPoint k + π ≤ x) (hhi : x ≤ evenPoint (k + 1)) :
    sinc x ≤ 0 := by
  have hc0 := evenPoint_nonneg k
  have hxpos : 0 < x := lt_of_lt_of_le (by linarith [pi_pos] :
    0 < evenPoint k + π) hlo
  let t := x - (evenPoint k + π)
  have ht0 : 0 ≤ t := sub_nonneg.2 hlo
  have heven : evenPoint (k + 1) = evenPoint k + 2 * π := by
    simp [evenPoint]
    ring
  have htpi : t ≤ π := by
    dsimp [t]
    rw [heven] at hhi
    linarith
  have hsint : 0 ≤ sin t :=
    sin_nonneg_of_nonneg_of_le_pi ht0 htpi
  have hphase : x = evenPoint k + (t + π) := by
    dsimp [t]
    ring
  have hden : 0 ≤ evenPoint k + (t + π) := by
    rw [← hphase]
    exact hxpos.le
  rw [sinc_of_ne_zero hxpos.ne', hphase, sin_evenPoint_add,
    sin_add_pi]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hsint) hden

private lemma even_partial_block_nonneg {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hlo : evenPoint k ≤ x) (hhi : x ≤ evenPoint (k + 1)) :
    0 ≤ ∫ t in evenPoint k..x, sinc t := by
  by_cases hmid : x ≤ evenPoint k + π
  · apply intervalIntegral.integral_nonneg (μ := volume) hlo
    intro t ht
    exact sinc_nonneg_even_half k ht.1 (ht.2.trans hmid)
  · have hxmid : evenPoint k + π ≤ x := le_of_not_ge hmid
    have htail : (∫ t in x..evenPoint (k + 1), sinc t) ≤ 0 := by
      apply integral_nonpos_of_nonpos hhi
      intro t ht
      exact sinc_nonpos_odd_half k (hxmid.trans ht.1) ht.2
    have hadd := integral_add_adjacent_intervals (μ := volume)
      (continuous_sinc.intervalIntegrable (evenPoint k) x)
      (continuous_sinc.intervalIntegrable x (evenPoint (k + 1)))
    linarith [even_full_block_nonneg hk]

private lemma odd_partial_block_nonpos (k : ℕ) {x : ℝ}
    (hlo : evenPoint k + π ≤ x)
    (hhi : x ≤ evenPoint (k + 1) + π) :
    (∫ t in evenPoint k + Real.pi..x, sinc t) ≤ 0 := by
  by_cases hmid : x ≤ evenPoint (k + 1)
  · apply integral_nonpos_of_nonpos hlo
    intro t ht
    exact sinc_nonpos_odd_half k ht.1 (ht.2.trans hmid)
  · have hxmid : evenPoint (k + 1) ≤ x := le_of_not_ge hmid
    have htail : 0 ≤ ∫ t in x..evenPoint (k + 1) + π,
        sinc t := by
      apply intervalIntegral.integral_nonneg (μ := volume) hhi
      intro t ht
      exact sinc_nonneg_even_half (k + 1) (hxmid.trans ht.1) ht.2
    have hadd := integral_add_adjacent_intervals (μ := volume)
      (continuous_sinc.intervalIntegrable (evenPoint k + π) x)
      (continuous_sinc.intervalIntegrable x (evenPoint (k + 1) + π))
    linarith [odd_full_block_nonpos k]

private lemma even_grid_tail_nonneg (k : ℕ) :
    0 ≤ ∫ x in evenPoint 1..evenPoint (k + 1), sinc x := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hadd := integral_add_adjacent_intervals (μ := volume)
        (continuous_sinc.intervalIntegrable (evenPoint 1) (evenPoint (k + 1)))
        (continuous_sinc.intervalIntegrable (evenPoint (k + 1))
          (evenPoint (k + 2)))
      have hblock := even_full_block_nonneg (k := k + 1) (Nat.succ_pos k)
      rw [← hadd]
      exact add_nonneg ih hblock

private lemma odd_grid_tail_nonpos (k : ℕ) :
    (∫ x in Real.pi..evenPoint k + π, sinc x) ≤ 0 := by
  induction k with
  | zero => simp [evenPoint]
  | succ k ih =>
      have hadd := integral_add_adjacent_intervals (μ := volume)
        (continuous_sinc.intervalIntegrable π (evenPoint k + π))
        (continuous_sinc.intervalIntegrable (evenPoint k + π)
          (evenPoint (k + 1) + π))
      have hblock := odd_full_block_nonpos k
      rw [← hadd]
      exact add_nonpos ih hblock

private lemma even_tail_nonneg_of_le_fourteen_pi {x : ℝ}
    (hlo : evenPoint 1 ≤ x) (hhi : x ≤ evenPoint 7) :
    0 ≤ ∫ t in evenPoint 1..x, sinc t := by
  have join (k : ℕ) (hk : 0 < k) (hklow : evenPoint k ≤ x)
      (hkhi : x ≤ evenPoint (k + 1)) :
      0 ≤ ∫ t in evenPoint 1..x, sinc t := by
    have hadd := integral_add_adjacent_intervals (μ := volume)
      (continuous_sinc.intervalIntegrable (evenPoint 1) (evenPoint k))
      (continuous_sinc.intervalIntegrable (evenPoint k) x)
    rw [← hadd]
    exact add_nonneg (by simpa [Nat.sub_add_cancel hk] using even_grid_tail_nonneg (k - 1))
      (even_partial_block_nonneg hk hklow hkhi)
  by_cases h2 : x ≤ evenPoint 2
  · exact join 1 (by norm_num) hlo h2
  by_cases h3 : x ≤ evenPoint 3
  · exact join 2 (by norm_num) (le_of_not_ge h2) h3
  by_cases h4 : x ≤ evenPoint 4
  · exact join 3 (by norm_num) (le_of_not_ge h3) h4
  by_cases h5 : x ≤ evenPoint 5
  · exact join 4 (by norm_num) (le_of_not_ge h4) h5
  by_cases h6 : x ≤ evenPoint 6
  · exact join 5 (by norm_num) (le_of_not_ge h5) h6
  exact join 6 (by norm_num) (le_of_not_ge h6) hhi

private lemma odd_tail_nonpos_of_le_fourteen_pi {x : ℝ}
    (hlo : π ≤ x) (hhi : x ≤ evenPoint 7) :
    (∫ t in Real.pi..x, sinc t) ≤ 0 := by
  have join (k : ℕ) (hklow : evenPoint k + π ≤ x)
      (hkhi : x ≤ evenPoint (k + 1) + π) :
      (∫ t in Real.pi..x, sinc t) ≤ 0 := by
    have hadd := integral_add_adjacent_intervals (μ := volume)
      (continuous_sinc.intervalIntegrable π (evenPoint k + π))
      (continuous_sinc.intervalIntegrable (evenPoint k + π) x)
    rw [← hadd]
    exact add_nonpos (odd_grid_tail_nonpos k)
      (odd_partial_block_nonpos k hklow hkhi)
  by_cases h1 : x ≤ evenPoint 1 + π
  · exact join 0 (by simpa [evenPoint] using hlo) h1
  by_cases h2 : x ≤ evenPoint 2 + π
  · exact join 1 (le_of_not_ge h1) h2
  by_cases h3 : x ≤ evenPoint 3 + π
  · exact join 2 (le_of_not_ge h2) h3
  by_cases h4 : x ≤ evenPoint 4 + π
  · exact join 3 (le_of_not_ge h3) h4
  by_cases h5 : x ≤ evenPoint 5 + π
  · exact join 4 (le_of_not_ge h4) h5
  by_cases h6 : x ≤ evenPoint 6 + π
  · exact join 5 (le_of_not_ge h5) h6
  have hlast : x ≤ evenPoint 7 + π := hhi.trans (le_add_of_nonneg_right pi_pos.le)
  exact join 6 (le_of_not_ge h6) hlast

theorem sineIntegral_mem_zero_two {x : ℝ} (hx0 : 0 ≤ x)
    (hx14 : x ≤ 14 * π) :
    sineIntegral x ∈ Icc (0 : ℝ) 2 := by
  have hxEven : x ≤ evenPoint 7 := by
    dsimp [evenPoint]
    convert hx14 using 1 <;> ring
  constructor
  · by_cases hxpi : x ≤ π
    · apply intervalIntegral.integral_nonneg hx0
      intro t ht
      exact sinc_nonneg_on_zero_pi ht.1 (ht.2.trans hxpi)
    by_cases hx2 : x ≤ evenPoint 1
    · have htail : (∫ t in x..evenPoint 1, sinc t) ≤ 0 := by
        apply integral_nonpos_of_nonpos hx2
        intro t ht
        have htpi : π ≤ t := (le_of_not_ge hxpi).trans ht.1
        exact sinc_nonpos_odd_half 0 (by simpa [evenPoint] using htpi) ht.2
      have hadd := integral_add_adjacent_intervals (μ := volume)
        (continuous_sinc.intervalIntegrable (0 : ℝ) x)
        (continuous_sinc.intervalIntegrable x (evenPoint 1))
      have hfirst := four_thirds_lt_sineIntegral_two_pi
      unfold sineIntegral at hfirst ⊢
      have heq : evenPoint 1 = 2 * π := by simp [evenPoint]
      rw [heq] at hadd htail
      linarith
    · have htail := even_tail_nonneg_of_le_fourteen_pi (le_of_not_ge hx2) hxEven
      have hadd := integral_add_adjacent_intervals (μ := volume)
        (continuous_sinc.intervalIntegrable (0 : ℝ) (evenPoint 1))
        (continuous_sinc.intervalIntegrable (evenPoint 1) x)
      have hfirst := four_thirds_lt_sineIntegral_two_pi
      unfold sineIntegral at hfirst ⊢
      have heq : evenPoint 1 = 2 * π := by simp [evenPoint]
      rw [heq] at hadd htail
      linarith
  · by_cases hxpi : x ≤ π
    · have htail : 0 ≤ ∫ t in x..π, sinc t := by
        apply intervalIntegral.integral_nonneg hxpi
        intro t ht
        exact sinc_nonneg_on_zero_pi (hx0.trans ht.1) ht.2
      have hadd := integral_add_adjacent_intervals (μ := volume)
        (continuous_sinc.intervalIntegrable (0 : ℝ) x)
        (continuous_sinc.intervalIntegrable x π)
      have hpi := sineIntegral_pi_lt_two
      unfold sineIntegral at hpi ⊢
      linarith
    · have htail := odd_tail_nonpos_of_le_fourteen_pi (le_of_not_ge hxpi) hxEven
      have hadd := integral_add_adjacent_intervals (μ := volume)
        (continuous_sinc.intervalIntegrable (0 : ℝ) π)
        (continuous_sinc.intervalIntegrable π x)
      have hpi := sineIntegral_pi_lt_two
      unfold sineIntegral at hpi ⊢
      linarith

theorem four_thirds_le_sineIntegral_of_two_pi_le {x : ℝ}
    (hx2 : 2 * π ≤ x) (hx14 : x ≤ 14 * π) :
    (4 : ℝ) / 3 ≤ sineIntegral x := by
  have hlo : evenPoint 1 ≤ x := by simpa [evenPoint] using hx2
  have hhi : x ≤ evenPoint 7 := by
    dsimp [evenPoint]
    convert hx14 using 1 <;> ring
  have htail := even_tail_nonneg_of_le_fourteen_pi hlo hhi
  have hadd := integral_add_adjacent_intervals (μ := volume)
    (continuous_sinc.intervalIntegrable (0 : ℝ) (evenPoint 1))
    (continuous_sinc.intervalIntegrable (evenPoint 1) x)
  have hfirst := four_thirds_lt_sineIntegral_two_pi
  unfold sineIntegral at hfirst ⊢
  have heq : evenPoint 1 = 2 * π := by simp [evenPoint]
  rw [heq] at hadd htail
  linarith

theorem sineIntegral_neg (x : ℝ) :
    sineIntegral (-x) = -sineIntegral x := by
  unfold sineIntegral
  have h := intervalIntegral.integral_comp_neg (f := sinc)
    (a := (0 : ℝ)) (b := x)
  simp only [sinc_neg] at h
  calc
    (∫ y in (0 : ℝ)..-x, sinc y) =
        -(∫ y in -x..(0 : ℝ), sinc y) :=
      intervalIntegral.integral_symm (-x) 0
    _ = -(∫ y in (0 : ℝ)..x, sinc y) := by
      simpa using (congrArg Neg.neg h).symm

theorem integral_scaled_sinc_eq_sineIntegral_sub (n : ℕ) (hn : 0 < n)
    (u v θ : ℝ) :
    (∫ x in u..v,
      2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))) =
      sineIntegral (2 * (n : ℝ) * (v - θ)) -
        sineIntegral (2 * (n : ℝ) * (u - θ)) := by
  let c : ℝ := 2 * (n : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have hcomp := intervalIntegral.integral_comp_mul_add sinc hc (-c * θ)
    (a := u) (b := v)
  have hscale : (∫ x in u..v, c * sinc (c * x + -c * θ)) =
      ∫ y in c * u + -c * θ..c * v + -c * θ, sinc y := by
    rw [intervalIntegral.integral_const_mul]
    rw [hcomp]
    simp [hc]
  have hadd := integral_add_adjacent_intervals (μ := volume)
    (continuous_sinc.intervalIntegrable (0 : ℝ) (c * u + -c * θ))
    (continuous_sinc.intervalIntegrable (c * u + -c * θ)
      (c * v + -c * θ))
  unfold sineIntegral
  rw [show (∫ x in u..v,
      2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))) =
      ∫ x in u..v, c * sinc (c * x + -c * θ) by
        congr 1
        funext x
        dsimp [c]
        ring]
  rw [hscale]
  have hu : c * u + -c * θ = c * (u - θ) := by ring
  have hv : c * v + -c * θ = c * (v - θ) := by ring
  rw [hu, hv] at hadd ⊢
  linarith

private lemma four_thirds_le_sineIntegral_add_of_add_eq_two_pi
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 2 * π) :
    (4 : ℝ) / 3 ≤ sineIntegral u +
      sineIntegral v := by
  have hbound (z w : ℝ) (hzpi : π ≤ z) (hz2 : z ≤ 2 * π)
      (hw0 : 0 ≤ w) (hw14 : w ≤ 14 * π) :
      (4 : ℝ) / 3 ≤ sineIntegral w +
        sineIntegral z := by
    have htail : (∫ t in z..2 * π, sinc t) ≤ 0 := by
      apply integral_nonpos_of_nonpos hz2
      intro t ht
      exact sinc_nonpos_odd_half 0 (by simpa [evenPoint] using hzpi.trans ht.1)
        (by simpa [evenPoint] using ht.2)
    have hadd := integral_add_adjacent_intervals (μ := volume)
      (continuous_sinc.intervalIntegrable (0 : ℝ) z)
      (continuous_sinc.intervalIntegrable z (2 * π))
    have hw := sineIntegral_mem_zero_two hw0 hw14
    rcases hw with ⟨hw_nonneg, hw_le⟩
    have hfirst := four_thirds_lt_sineIntegral_two_pi
    unfold sineIntegral at hfirst hw_nonneg hw_le ⊢
    linarith
  by_cases hupi : u ≤ π
  · have hvpi : π ≤ v := by linarith
    have hv2 : v ≤ 2 * π := by linarith
    have hu14 : u ≤ 14 * π := by nlinarith [pi_pos]
    exact hbound v u hvpi hv2 hu hu14
  · have hvpi : v ≤ π := by linarith
    have hupi' : π ≤ u := le_of_not_ge hupi
    have hu2 : u ≤ 2 * π := by linarith
    have hv14 : v ≤ 14 * π := by nlinarith [pi_pos]
    simpa [add_comm] using hbound u v hupi' hu2 hv hv14

theorem principal_grid_interval_inside (n : ℕ) (hn : 0 < n)
    (a b : ℤ) (hab : a < b)
    (hshort : (b : ℝ) * π / n - (a : ℝ) * π / n ≤
      6 * π / n)
    {θ : ℝ}
    (hθ : θ ∈ Icc ((a : ℝ) * π / n)
      ((b : ℝ) * π / n)) :
    (∫ x in (a : ℝ) * π / n..(b : ℝ) * π / n,
      2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))) ∈
      Icc ((4 : ℝ) / 3) 4 := by
  let L : ℝ := (a : ℝ) * π / n
  let U : ℝ := (b : ℝ) * π / n
  let c : ℝ := 2 * (n : ℝ)
  let u : ℝ := c * (θ - L)
  let v : ℝ := c * (U - θ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := by dsimp [c]; positivity
  have hu : 0 ≤ u := mul_nonneg hc.le (sub_nonneg.2 hθ.1)
  have hv : 0 ≤ v := mul_nonneg hc.le (sub_nonneg.2 hθ.2)
  have huv : u + v = c * (U - L) := by
    dsimp [u, v]
    ring
  have htotal : u + v = 2 * ((b - a : ℤ) : ℝ) * π := by
    rw [huv]
    dsimp [c, U, L]
    push_cast
    field_simp
  have hsum12 : u + v ≤ 12 * π := by
    have hm := mul_le_mul_of_nonneg_left hshort hc.le
    calc
      u + v = c * (U - L) := huv
      _ ≤ c * (6 * π / n) := by simpa [U, L] using hm
      _ = 12 * π := by
        dsimp [c]
        field_simp
        norm_num
  have hu14 : u ≤ 14 * π := by
    nlinarith [pi_pos]
  have hv14 : v ≤ 14 * π := by
    nlinarith [pi_pos]
  have huMem := sineIntegral_mem_zero_two hu hu14
  have hvMem := sineIntegral_mem_zero_two hv hv14
  rcases huMem with ⟨huSi0, huSi2⟩
  rcases hvMem with ⟨hvSi0, hvSi2⟩
  have hlower : (4 : ℝ) / 3 ≤ sineIntegral u +
      sineIntegral v := by
    by_cases hgap : b - a = 1
    · apply four_thirds_le_sineIntegral_add_of_add_eq_two_pi hu hv
      rw [htotal, hgap]
      norm_num
    · have hgap2 : (2 : ℤ) ≤ b - a := by omega
      have htotal4 : 4 * π ≤ u + v := by
        rw [htotal]
        have hcast : (2 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast hgap2
        nlinarith [pi_pos]
      by_cases hu2 : 2 * π ≤ u
      · have hmain := four_thirds_le_sineIntegral_of_two_pi_le hu2 hu14
        linarith
      · have hv2 : 2 * π ≤ v := by linarith
        have hmain := four_thirds_le_sineIntegral_of_two_pi_le hv2 hv14
        linarith
  have hupper : sineIntegral u +
      sineIntegral v ≤ 4 := by linarith
  have hid := integral_scaled_sinc_eq_sineIntegral_sub n hn L U θ
  have hL : 2 * (n : ℝ) * (L - θ) = -u := by
    dsimp [c, u]
    ring
  have hU : 2 * (n : ℝ) * (U - θ) = v := by rfl
  dsimp [L, U] at hid ⊢
  rw [hid, hL, hU, sineIntegral_neg]
  constructor <;> linarith

theorem principal_grid_interval_outside_near (n : ℕ) (hn : 0 < n)
    (a b : ℤ) (hab : a < b)
    (hshort : (b : ℝ) * π / n - (a : ℝ) * π / n ≤
      6 * π / n)
    {θ : ℝ}
    (hnear :
      (θ ≤ (a : ℝ) * π / n ∧
        (a : ℝ) * π / n - θ ≤ π / n) ∨
      ((b : ℝ) * π / n ≤ θ ∧
        θ - (b : ℝ) * π / n ≤ π / n)) :
    |∫ x in (a : ℝ) * π / n..(b : ℝ) * π / n,
      2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))| ≤ 2 := by
  let L : ℝ := (a : ℝ) * π / n
  let U : ℝ := (b : ℝ) * π / n
  let c : ℝ := 2 * (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := by dsimp [c]; positivity
  have hwidth : c * (U - L) ≤ 12 * π := by
    have hm := mul_le_mul_of_nonneg_left hshort hc.le
    dsimp [c, U, L] at hm ⊢
    field_simp at hm ⊢
    nlinarith
  have hUL0 : 0 ≤ U - L := by
    have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    dsimp [U, L]
    have hmul : (a : ℝ) * π ≤ (b : ℝ) * π :=
      mul_le_mul_of_nonneg_right habR.le pi_pos.le
    exact sub_nonneg.2 (div_le_div_of_nonneg_right hmul hnR.le)
  have hid := integral_scaled_sinc_eq_sineIntegral_sub n hn L U θ
  rcases hnear with hleft | hright
  · let z : ℝ := c * (L - θ)
    let w : ℝ := c * (U - θ)
    have hz0 : 0 ≤ z := mul_nonneg hc.le (sub_nonneg.2 hleft.1)
    have hzw : w = z + c * (U - L) := by dsimp [z, w]; ring
    have hw0 : 0 ≤ w := by
      rw [hzw]
      exact add_nonneg hz0 (mul_nonneg hc.le hUL0)
    have hz2 : z ≤ 2 * π := by
      have hm := mul_le_mul_of_nonneg_left hleft.2 hc.le
      dsimp [c, z, L] at hm ⊢
      field_simp at hm ⊢
      nlinarith
    have hw14 : w ≤ 14 * π := by rw [hzw]; linarith
    have hzMem := sineIntegral_mem_zero_two hz0 (hz2.trans (by nlinarith [pi_pos]))
    have hwMem := sineIntegral_mem_zero_two hw0 hw14
    rcases hzMem with ⟨hzSi0, hzSi2⟩
    rcases hwMem with ⟨hwSi0, hwSi2⟩
    have hL : 2 * (n : ℝ) * (L - θ) = z := by rfl
    have hU : 2 * (n : ℝ) * (U - θ) = w := by rfl
    dsimp [L, U] at hid ⊢
    rw [hid, hL, hU]
    rw [abs_le]
    constructor <;> linarith
  · let z : ℝ := c * (θ - U)
    let w : ℝ := c * (θ - L)
    have hz0 : 0 ≤ z := mul_nonneg hc.le (sub_nonneg.2 hright.1)
    have hzw : w = z + c * (U - L) := by dsimp [z, w]; ring
    have hw0 : 0 ≤ w := by
      rw [hzw]
      exact add_nonneg hz0 (mul_nonneg hc.le hUL0)
    have hz2 : z ≤ 2 * π := by
      have hm := mul_le_mul_of_nonneg_left hright.2 hc.le
      dsimp [c, z, U] at hm ⊢
      field_simp at hm ⊢
      nlinarith
    have hw14 : w ≤ 14 * π := by rw [hzw]; linarith
    have hzMem := sineIntegral_mem_zero_two hz0 (hz2.trans (by nlinarith [pi_pos]))
    have hwMem := sineIntegral_mem_zero_two hw0 hw14
    rcases hzMem with ⟨hzSi0, hzSi2⟩
    rcases hwMem with ⟨hwSi0, hwSi2⟩
    have hL : 2 * (n : ℝ) * (L - θ) = -w := by dsimp [c, w]; ring
    have hU : 2 * (n : ℝ) * (U - θ) = -z := by dsimp [c, z]; ring
    dsimp [L, U] at hid ⊢
    rw [hid, hL, hU, sineIntegral_neg z, sineIntegral_neg w]
    rw [abs_le]
    constructor <;> linarith

end

end SineIntegralGrid

end

section

namespace KernelDistantClaim

open scoped Interval
open Real Set MeasureTheory intervalIntegral

noncomputable section

open OddSine

def principalIntegral (n : ℕ) (I : RealInterval) (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2,
    2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))

def distantBaseIntervals {n : ℕ} (F : IntervalFamily n)
    (θ : ℝ) : Finset ↥F.base :=
  @Finset.filter ↥F.base
    (fun I ↦ ¬Near n θ I.1)
    (Classical.decPred _) Finset.univ

theorem distantBaseIntervals_eq_sdiff {n : ℕ}
    (F : IntervalFamily n) (θ : ℝ) :
    distantBaseIntervals F θ =
      Finset.univ \
        nearBaseIntervals F θ := by
  classical
  ext I
  simp [distantBaseIntervals,
    nearBaseIntervals]

private def distantIntervals {n : ℕ} (F : IntervalFamily n)
    (θ : ℝ) : Finset RealInterval :=
  @Finset.filter RealInterval
    (fun I ↦ ¬Near n θ I)
    (Classical.decPred _) F.base

private lemma sum_distantBaseIntervals_eq_sum_distantIntervals {n : ℕ}
    (F : IntervalFamily n) (θ : ℝ) (f : RealInterval → ℝ) :
    ∑ I ∈ distantBaseIntervals F θ, f I.1 =
      ∑ I ∈ distantIntervals F θ, f I := by
  classical
  apply sum_bij (fun I _ ↦ I.1)
  · intro I hI
    simp only [distantBaseIntervals, mem_filter, Finset.mem_univ,
      true_and] at hI
    simp [distantIntervals, I.property, hI]
  · intro I hI J hJ hIJ
    exact Subtype.ext hIJ
  · intro I hI
    simp only [distantIntervals, mem_filter] at hI
    refine ⟨⟨I, hI.1⟩, ?_, rfl⟩
    simp [distantBaseIntervals, hI.2]
  · intro I hI
    rfl

private lemma shifted_endpoint_cos_eq {n : ℕ} (hn : 0 < n)
    {I : RealInterval}
    (hgrid : ∃ a b : ℤ,
      I.1 = (a : ℝ) * π / n ∧ I.2 = (b : ℝ) * π / n)
    (θ : ℝ) :
    cos ((2 * (n : ℝ)) * (I.2 - θ)) =
      cos ((2 * (n : ℝ)) * (I.1 - θ)) := by
  obtain ⟨a, b, ha, hb⟩ := hgrid
  rw [ha, hb]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  calc
    cos ((2 * (n : ℝ)) * ((b : ℝ) * π / n - θ)) =
        cos ((b : ℝ) * (2 * π) - (2 * (n : ℝ)) * θ) := by
          congr 1
          field_simp [hn0]
    _ = cos ((2 * (n : ℝ)) * θ) :=
      cos_int_mul_two_pi_sub _ b
    _ = cos ((a : ℝ) * (2 * π) - (2 * (n : ℝ)) * θ) :=
      (cos_int_mul_two_pi_sub _ a).symm
    _ = cos ((2 * (n : ℝ)) * ((a : ℝ) * π / n - θ)) := by
          congr 1
          field_simp [hn0]

theorem principalIntegral_eq_reciprocal_sine_of_zero_not_mem
    {n : ℕ} (hn : 0 < n)
    {I : RealInterval} {θ : ℝ}
    (hzero : ∀ u ∈ uIcc (I.1 - θ) (I.2 - θ), u ≠ 0) :
    principalIntegral n I θ =
      ∫ u in (I.1 - θ)..(I.2 - θ),
        u⁻¹ * sin ((2 * (n : ℝ)) * u) := by
  rw [principalIntegral]
  rw [integral_comp_sub_right
    (fun u : ℝ ↦ 2 * (n : ℝ) * sinc (2 * (n : ℝ) * u)) θ]
  apply intervalIntegral.integral_congr
  intro u hu
  have hn0 : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hu0 := hzero u hu
  change 2 * (n : ℝ) * sinc (2 * (n : ℝ) * u) =
    u⁻¹ * sin (2 * (n : ℝ) * u)
  rw [sinc_of_ne_zero (mul_ne_zero hn0 hu0)]
  field_simp [hn0, hu0]

theorem abs_principalIntegral_le_endpointVariation {n : ℕ} (hn : 0 < n)
    {I : RealInterval} {θ : ℝ} (hord : I.1 ≤ I.2)
    (hgrid : ∃ a b : ℤ,
      I.1 = (a : ℝ) * π / n ∧ I.2 = (b : ℝ) * π / n)
    (hside : I.2 ≤ θ - π / n ∨
      θ + π / n ≤ I.1) :
    |principalIntegral n I θ| ≤
      ((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpiN : 0 < π / (n : ℝ) := div_pos pi_pos hnR
  have hleftOrRight : I.2 < θ ∨ θ < I.1 := by
    rcases hside with hleft | hright
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hzero : ∀ u ∈ uIcc (I.1 - θ) (I.2 - θ), u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le (sub_le_sub_right hord θ)] at hu
    rcases hleftOrRight with hleft | hright
    · have : u < 0 := lt_of_le_of_lt hu.2 (sub_neg.mpr hleft)
      exact this.ne
    · have : 0 < u := lt_of_lt_of_le (sub_pos.mpr hright) hu.1
      exact this.ne'
  rw [principalIntegral_eq_reciprocal_sine_of_zero_not_mem hn hzero]
  have hlocal :=
    abs_integral_mul_sin_le_of_deriv_nonpos
      (h := fun u : ℝ ↦ u⁻¹) (h' := fun u : ℝ ↦ -(u ^ 2)⁻¹)
      hn (sub_le_sub_right hord θ)
      (fun u hu ↦ hasDerivAt_inv (hzero u (by
        simpa [uIcc_of_le (sub_le_sub_right hord θ)] using hu)))
      (by
        apply ContinuousOn.neg
        apply ContinuousOn.inv₀ (by fun_prop)
        intro u hu
        exact pow_ne_zero 2 (hzero u (by
          simpa [uIcc_of_le (sub_le_sub_right hord θ)] using hu)))
      (fun u hu ↦ neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg u)))
      (shifted_endpoint_cos_eq hn hgrid θ)
  have hanti : (I.2 - θ)⁻¹ ≤ (I.1 - θ)⁻¹ := by
    rcases hleftOrRight with hleft | hright
    · exact inv_antitoneOn_Iio
        (show I.1 - θ ∈ Iio 0 by exact sub_neg.mpr (hord.trans_lt hleft))
        (show I.2 - θ ∈ Iio 0 by exact sub_neg.mpr hleft)
        (sub_le_sub_right hord θ)
    · exact inv_antitoneOn_Ioi
        (show I.1 - θ ∈ Ioi 0 by exact sub_pos.mpr hright)
        (show I.2 - θ ∈ Ioi 0 by exact sub_pos.mpr (hright.trans_le hord))
        (sub_le_sub_right hord θ)
  rw [abs_of_nonpos (sub_nonpos.mpr hanti)] at hlocal
  convert hlocal using 1
  ring

private lemma endpoint_variation_le_of_monotone
    (s : Finset RealInterval) (f : ℝ → ℝ) (L U : ℝ)
    (hord : ∀ I ∈ s, I.1 < I.2)
    (hLU : L ≤ U)
    (hinside : ∀ I ∈ s, L ≤ I.1 ∧ I.2 ≤ U)
    (hsep : Set.Pairwise (↑s : Set RealInterval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1))
    (hmono : MonotoneOn f (Icc L U)) :
    ∑ I ∈ s, (f I.2 - f I.1) ≤ f U - f L := by
  classical
  let t : Finset (Lex RealInterval) := s.image toLex
  let m := t.card
  let e : Fin m ≃o ↑t := orderIsoOfFin t rfl
  have emem (k : Fin m) : ofLex ((e k : ↑t) : Lex RealInterval) ∈ s := by
    have hk := (e k).property
    change ((e k : ↑t) : Lex RealInterval) ∈ s.image toLex at hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨I, hI, hEq⟩
    simpa [← hEq] using hI
  let A : ℕ → ℝ := fun k ↦
    if hk : k < m then
      f (ofLex ((e ⟨k, hk⟩ : ↑t) : Lex RealInterval)).1 else f U
  let B : ℕ → ℝ := fun k ↦
    if hk : k < m then
      f (ofLex ((e ⟨k, hk⟩ : ↑t) : Lex RealInterval)).2 else f U
  let E : ℕ → ℝ := fun k ↦ B k - A k
  have hchain : ∀ k < m, B k ≤ A (k + 1) := by
    intro k hk
    simp only [B, A, dite_eq_left hk]
    by_cases hks : k + 1 < m
    · rw [dite_eq_left hks]
      apply hmono
      · exact ⟨(hinside _ (emem ⟨k, hk⟩)).1.trans
            (hord _ (emem ⟨k, hk⟩)).le,
          (hinside _ (emem ⟨k, hk⟩)).2⟩
      · exact ⟨(hinside _ (emem ⟨k + 1, hks⟩)).1,
          (hord _ (emem ⟨k + 1, hks⟩)).le.trans
            (hinside _ (emem ⟨k + 1, hks⟩)).2⟩
      have horder : e ⟨k, hk⟩ ≤ e ⟨k + 1, hks⟩ :=
        e.le_iff_le.mpr (by simp)
      have hleft : (ofLex ((e ⟨k, hk⟩ : ↑t) : Lex RealInterval)).1 ≤
          (ofLex ((e ⟨k + 1, hks⟩ : ↑t) : Lex RealInterval)).1 := by
        exact (Prod.Lex.le_iff.mp horder).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
      have hne : ofLex ((e ⟨k, hk⟩ : ↑t) : Lex RealInterval) ≠
          ofLex ((e ⟨k + 1, hks⟩ : ↑t) : Lex RealInterval) := by
        intro heq
        have heq' : e ⟨k, hk⟩ = e ⟨k + 1, hks⟩ := by
          apply Subtype.ext
          exact ofLex.injective heq
        have : (⟨k, hk⟩ : Fin m) = ⟨k + 1, hks⟩ := e.injective heq'
        simp at this
      rcases hsep (emem ⟨k, hk⟩) (emem ⟨k + 1, hks⟩) hne with hgood | hbad
      · exact hgood
      · have hstrict := hord _ (emem ⟨k + 1, hks⟩)
        linarith
    · rw [dite_eq_right hks]
      exact hmono
        ⟨(hinside _ (emem ⟨k, hk⟩)).1.trans (hord _ (emem ⟨k, hk⟩)).le,
          (hinside _ (emem ⟨k, hk⟩)).2⟩
        ⟨hLU, le_rfl⟩ (hinside _ (emem ⟨k, hk⟩)).2
  have htelescope :=
    sum_interval_error_le_of_monotone_endpoints
      (n := 1) (m := m) (A := A) (B := B) (E := E) (by norm_num)
      (fun k hk ↦ by simp [E]) hchain
  have hsum : (∑ I ∈ s, (f I.2 - f I.1)) =
      ∑ k ∈ Finset.range m, E k := by
    calc
      (∑ I ∈ s, (f I.2 - f I.1)) =
          ∑ J ∈ t, (f (ofLex J).2 - f (ofLex J).1) := by
            symm
            simpa [t] using (sum_image (s := s)
              (f := fun J : Lex RealInterval ↦
                f (ofLex J).2 - f (ofLex J).1) toLex.injective.injOn)
      _ = ∑ J : ↑t, (f (ofLex (J.1 : Lex RealInterval)).2 -
          f (ofLex (J.1 : Lex RealInterval)).1) := by
            symm
            exact (sum_subtype (M := ℝ) (s := t) (p := fun J ↦ J ∈ t)
              (by simp) (fun J : Lex RealInterval ↦
                f (ofLex J).2 - f (ofLex J).1)).symm
      _ = ∑ i : Fin m, (f (ofLex ((e i : ↑t) : Lex RealInterval)).2 -
          f (ofLex ((e i : ↑t) : Lex RealInterval)).1) := by
            exact (e.toEquiv.sum_comp (fun J : ↑t ↦
              f (ofLex (J.1 : Lex RealInterval)).2 -
                f (ofLex (J.1 : Lex RealInterval)).1)).symm
      _ = ∑ i : Fin m, E i := by
            apply sum_congr rfl
            intro i _
            simp [E, A, B, i.isLt]
      _ = ∑ k ∈ Finset.range m, E k := Fin.sum_univ_eq_sum_range E m
  rw [hsum]
  by_cases hm : m = 0
  · simpa [hm] using sub_nonneg.mpr
      (hmono ⟨le_rfl, hLU⟩ ⟨hLU, le_rfl⟩ hLU)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hA0 : A 0 =
        f (ofLex ((e ⟨0, hmpos⟩ : ↑t) : Lex RealInterval)).1 := by
      simp [A, hmpos]
    have hAm : A m = f U := by simp [A]
    rw [hA0, hAm] at htelescope
    simp only [Nat.cast_one, div_one] at htelescope
    exact htelescope.trans (sub_le_sub_left
      (hmono ⟨le_rfl, hLU⟩
        ⟨(hinside _ (emem ⟨0, hmpos⟩)).1,
          (hord _ (emem ⟨0, hmpos⟩)).le.trans
            (hinside _ (emem ⟨0, hmpos⟩)).2⟩
        (hinside _ (emem ⟨0, hmpos⟩)).1) _)

private lemma endpoint_variation_le_of_antitone
    (s : Finset RealInterval) (f : ℝ → ℝ) (L U : ℝ)
    (hord : ∀ I ∈ s, I.1 < I.2)
    (hLU : L ≤ U)
    (hinside : ∀ I ∈ s, L ≤ I.1 ∧ I.2 ≤ U)
    (hsep : Set.Pairwise (↑s : Set RealInterval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1))
    (hanti : AntitoneOn f (Icc L U)) :
    ∑ I ∈ s, (f I.1 - f I.2) ≤ f L - f U := by
  have h := endpoint_variation_le_of_monotone s (-f) L U hord hLU hinside hsep
    (fun _ hx _ hy hxy ↦ neg_le_neg (hanti hx hy hxy))
  simpa only [Pi.neg_apply, neg_sub_neg] using h

private lemma pairwise_disjoint_base {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) :
    Set.Pairwise (↑F.base : Set RealInterval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1) := by
  intro I hI J hJ hne
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpiN : 0 < π / (n : ℝ) := div_pos pi_pos hnR
  rcases le_total I.1 J.1 with hle | hle
  · left
    by_contra hnot
    have hJlt : J.1 < I.2 := lt_of_not_ge hnot
    have hsep := F.separated hI hJ hne J.1
      ⟨hle, hJlt.le⟩ J.1 ⟨le_rfl, F.ordered J hJ⟩
    have : π / (n : ℝ) ≤ 0 := by simpa using hsep
    exact (not_le_of_gt hpiN) this
  · right
    by_contra hnot
    have hIlt : I.1 < J.2 := lt_of_not_ge hnot
    have hsep := F.separated hI hJ hne I.1
      ⟨le_rfl, F.ordered I hI⟩ I.1 ⟨hle, hIlt.le⟩
    have : π / (n : ℝ) ≤ 0 := by simpa using hsep
    exact (not_le_of_gt hpiN) this

private def leftDistantIntervals {n : ℕ} (F : IntervalFamily n)
    (θ : ℝ) : Finset RealInterval :=
  @Finset.filter RealInterval (fun I ↦ I.2 ≤ θ)
    (Classical.decPred _) (distantIntervals F θ)

private def rightDistantIntervals {n : ℕ} (F : IntervalFamily n)
    (θ : ℝ) : Finset RealInterval :=
  @Finset.filter RealInterval (fun I ↦ ¬I.2 ≤ θ)
    (Classical.decPred _) (distantIntervals F θ)

private lemma leftDistant_upper {n : ℕ} (_hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ} {I : RealInterval}
    (hI : I ∈ leftDistantIntervals F θ) :
    I.2 ≤ θ - π / n := by
  simp only [leftDistantIntervals, distantIntervals, mem_filter] at hI
  have hgap : π / (n : ℝ) ≤
      intervalGap θ I := by
    exact le_of_not_gt hI.1.2
  rw [intervalGap_eq_right
    (F.ordered I hI.1.1) hI.2] at hgap
  linarith

private lemma rightDistant_lower {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ} {I : RealInterval}
    (hI : I ∈ rightDistantIntervals F θ) :
    θ + π / n ≤ I.1 := by
  simp only [rightDistantIntervals, distantIntervals, mem_filter] at hI
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpiN : 0 < π / (n : ℝ) := div_pos pi_pos hnR
  have hright : θ ≤ I.1 := by
    by_contra hnot
    have hleft : I.1 < θ := lt_of_not_ge hnot
    have hright : θ < I.2 := lt_of_not_ge hI.2
    apply hI.1.2
    rw [Near,
      intervalGap_eq_zero_of_mem]
    · exact hpiN
    · exact ⟨hleft.le, hright.le⟩
  have hgap : π / (n : ℝ) ≤
      intervalGap θ I := by
    exact le_of_not_gt hI.1.2
  rw [intervalGap_eq_left
    (F.ordered I hI.1.1) hright] at hgap
  linarith

private lemma side_pairwise_disjoint {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) (s : Finset RealInterval)
    (hs : s ⊆ F.base) :
    Set.Pairwise (↑s : Set RealInterval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1) := by
  intro I hI J hJ hne
  exact pairwise_disjoint_base hn F (hs hI) (hs hJ) hne

private lemma sum_left_endpointVariation_le {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ leftDistantIntervals F θ,
        ((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹) ≤
      (n : ℝ) / π := by
  classical
  let s := leftDistantIntervals F θ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hpiN : 0 < π / (n : ℝ) := div_pos pi_pos hnR
  by_cases hs : s.Nonempty
  · obtain ⟨I, hI⟩ := hs
    have hbase : ∀ J ∈ s, J ∈ F.base := by
      intro J hJ
      have hJ' : (J ∈ F.base ∧
          ¬Near n θ J) ∧ J.2 ≤ θ := by
        simpa only [s, leftDistantIntervals, distantIntervals,
          mem_filter] using hJ
      exact hJ'.1.1
    have hinside : ∀ J ∈ s,
        (0 : ℝ) ≤ J.1 ∧ J.2 ≤ θ - π / n := by
      intro J hJ
      exact ⟨(F.in_first_quadrant J (hbase J hJ)).1,
        leftDistant_upper hn F (by simpa [s] using hJ)⟩
    have hLU : (0 : ℝ) ≤ θ - π / n :=
      (hinside I hI).1.trans
        ((F.ordered I (hbase I hI)).trans (hinside I hI).2)
    have htel := endpoint_variation_le_of_antitone s
      (fun x : ℝ ↦ (x - θ)⁻¹) 0 (θ - π / n)
      (fun J hJ ↦ F.nondegenerate J (hbase J hJ)) hLU hinside
      (side_pairwise_disjoint hn F s hbase)
      (sub_inv_antitoneOn_Icc_left (by linarith))
    have hzeroEndpoint : (0 - θ)⁻¹ ≤ 0 :=
      inv_nonpos.mpr (sub_nonpos.mpr hθ.1)
    have hfarEndpoint :
        (θ - π / (n : ℝ) - θ)⁻¹ =
          -(n : ℝ) / π := by
      field_simp [hn0, pi_ne_zero]
      ring
    rw [hfarEndpoint] at htel
    dsimp [s] at htel
    calc
      ∑ I ∈ leftDistantIntervals F θ,
          ((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹) ≤
          (0 - θ)⁻¹ - (-(n : ℝ) / π) := htel
      _ ≤ 0 - (-(n : ℝ) / π) :=
        sub_le_sub_right hzeroEndpoint _
      _ = (n : ℝ) / π := by ring
  · have hs0 : leftDistantIntervals F θ = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      simpa [s] using hs
    rw [hs0]
    simp
    positivity

private lemma sum_right_endpointVariation_le {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ rightDistantIntervals F θ,
        ((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹) ≤
      (n : ℝ) / π := by
  classical
  let s := rightDistantIntervals F θ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hpiN : 0 < π / (n : ℝ) := div_pos pi_pos hnR
  by_cases hs : s.Nonempty
  · obtain ⟨I, hI⟩ := hs
    have hbase : ∀ J ∈ s, J ∈ F.base := by
      intro J hJ
      have hJ' : (J ∈ F.base ∧
          ¬Near n θ J) ∧ ¬J.2 ≤ θ := by
        simpa only [s, rightDistantIntervals, distantIntervals,
          mem_filter] using hJ
      exact hJ'.1.1
    have hinside : ∀ J ∈ s,
        θ + π / n ≤ J.1 ∧ J.2 ≤ π / 2 := by
      intro J hJ
      exact ⟨rightDistant_lower hn F (by simpa [s] using hJ),
        (F.in_first_quadrant J (hbase J hJ)).2⟩
    have hLU : θ + π / n ≤ π / 2 :=
      (hinside I hI).1.trans
        ((F.ordered I (hbase I hI)).trans (hinside I hI).2)
    have htel := endpoint_variation_le_of_antitone s
      (fun x : ℝ ↦ (x - θ)⁻¹)
      (θ + π / n) (π / 2)
      (fun J hJ ↦ F.nondegenerate J (hbase J hJ)) hLU hinside
      (side_pairwise_disjoint hn F s hbase)
      (sub_inv_antitoneOn_Icc_right (by linarith))
    have hlastEndpoint : 0 ≤ (π / 2 - θ)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr hθ.2)
    have hnearEndpoint :
        (θ + π / (n : ℝ) - θ)⁻¹ =
          (n : ℝ) / π := by
      field_simp [hn0, pi_ne_zero]
      ring
    rw [hnearEndpoint] at htel
    dsimp [s] at htel
    calc
      ∑ I ∈ rightDistantIntervals F θ,
          ((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹) ≤
          (n : ℝ) / π - (π / 2 - θ)⁻¹ := htel
      _ ≤ (n : ℝ) / π - 0 :=
        sub_le_sub_left hlastEndpoint _
      _ = (n : ℝ) / π := by ring
  · have hs0 : rightDistantIntervals F θ = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      simpa [s] using hs
    rw [hs0]
    simp
    positivity

private lemma sum_left_abs_principalIntegral_le {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ leftDistantIntervals F θ, |principalIntegral n I θ| ≤
      1 / π := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  calc
    ∑ I ∈ leftDistantIntervals F θ, |principalIntegral n I θ| ≤
        ∑ I ∈ leftDistantIntervals F θ,
          (((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹) / n) := by
      apply sum_le_sum
      intro I hI
      have hI' : (I ∈ F.base ∧
          ¬Near n θ I) ∧ I.2 ≤ θ := by
        simpa only [leftDistantIntervals, distantIntervals,
          mem_filter] using hI
      exact abs_principalIntegral_le_endpointVariation hn
        (F.ordered I hI'.1.1) (F.grid_endpoints I hI'.1.1)
        (Or.inl (leftDistant_upper hn F hI))
    _ = (∑ I ∈ leftDistantIntervals F θ,
          ((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹)) / n := by
      rw [sum_div]
    _ ≤ ((n : ℝ) / π) / n :=
      div_le_div_of_nonneg_right
        (sum_left_endpointVariation_le hn F hθ) hnR.le
    _ = 1 / π := by
      field_simp [hn0, pi_ne_zero]

private lemma sum_right_abs_principalIntegral_le {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ rightDistantIntervals F θ, |principalIntegral n I θ| ≤
      1 / π := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  calc
    ∑ I ∈ rightDistantIntervals F θ, |principalIntegral n I θ| ≤
        ∑ I ∈ rightDistantIntervals F θ,
          (((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹) / n) := by
      apply sum_le_sum
      intro I hI
      have hI' : (I ∈ F.base ∧
          ¬Near n θ I) ∧ ¬I.2 ≤ θ := by
        simpa only [rightDistantIntervals, distantIntervals,
          mem_filter] using hI
      exact abs_principalIntegral_le_endpointVariation hn
        (F.ordered I hI'.1.1) (F.grid_endpoints I hI'.1.1)
        (Or.inr (rightDistant_lower hn F hI))
    _ = (∑ I ∈ rightDistantIntervals F θ,
          ((I.1 - θ)⁻¹ - (I.2 - θ)⁻¹)) / n := by
      rw [sum_div]
    _ ≤ ((n : ℝ) / π) / n :=
      div_le_div_of_nonneg_right
        (sum_right_endpointVariation_le hn F hθ) hnR.le
    _ = 1 / π := by
      field_simp [hn0, pi_ne_zero]

theorem sum_abs_principalIntegral_distant_le_two_div_pi {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ distantBaseIntervals F θ,
        |principalIntegral n I.1 θ| ≤ 2 / π := by
  classical
  rw [sum_distantBaseIntervals_eq_sum_distantIntervals F θ
    (fun I ↦ |principalIntegral n I θ|)]
  have hsplit :
      (∑ I ∈ distantIntervals F θ, |principalIntegral n I θ|) =
        (∑ I ∈ leftDistantIntervals F θ,
          |principalIntegral n I θ|) +
        ∑ I ∈ rightDistantIntervals F θ,
          |principalIntegral n I θ| := by
    rw [leftDistantIntervals, rightDistantIntervals,
      Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  calc
    (∑ I ∈ leftDistantIntervals F θ, |principalIntegral n I θ|) +
        ∑ I ∈ rightDistantIntervals F θ,
          |principalIntegral n I θ| ≤
        1 / π + 1 / π :=
      add_le_add (sum_left_abs_principalIntegral_le hn F hθ)
        (sum_right_abs_principalIntegral_le hn F hθ)
    _ = 2 / π := by ring

end

end KernelDistantClaim

end

open KernelDistantClaim


section

namespace KernelMonotonicity

open Real Set

noncomputable section

def amplitude : ℝ → ℝ :=
  dslope (fun u : ℝ ↦ (sinc u)⁻¹) 0

@[simp] theorem amplitude_zero : amplitude 0 = 0 := by
  rw [amplitude, dslope_same]
  have hsinc : AnalyticAt ℝ sinc 0 := by
    rw [sinc_eq_dslope]
    exact analyticAt_sin.hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt
  have hinv : DifferentiableAt ℝ (fun u : ℝ ↦ (sinc u)⁻¹) 0 :=
    (hsinc.inv (by simp)).differentiableAt
  let d := deriv (fun u : ℝ ↦ (sinc u)⁻¹) 0
  have hd : HasDerivAt (fun u : ℝ ↦ (sinc u)⁻¹) d 0 := hinv.hasDerivAt
  have hdneg : HasDerivAt (fun u : ℝ ↦ (sinc (-u))⁻¹) (-d) 0 := by
    have hcomp := HasDerivAt.comp_of_eq (x := (0 : ℝ)) hd
      (hasDerivAt_neg 0) (by simp)
    simpa [d, Function.comp_def] using hcomp
  have hdneg' : HasDerivAt (fun u : ℝ ↦ (sinc u)⁻¹) (-d) 0 := by
    simpa only [sinc_neg] using hdneg
  have := hd.unique hdneg'
  dsimp [d] at this ⊢
  linarith

theorem amplitude_eq {u : ℝ} (hu : u ≠ 0)
    (hsu : sin u ≠ 0) :
    amplitude u = 1 / sin u - 1 / u := by
  have hmul : u * amplitude u = (sinc u)⁻¹ - 1 := by
    simpa [amplitude] using
      (sub_smul_dslope (fun x : ℝ ↦ (sinc x)⁻¹) 0 u)
  apply (mul_left_cancel₀ hu)
  rw [hmul, sinc_of_ne_zero hu]
  field_simp [hu, hsu]

private lemma analyticAt_sinc_zero : AnalyticAt ℝ sinc 0 := by
  rw [sinc_eq_dslope]
  exact analyticAt_sin.hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt

theorem analyticAt_amplitude_zero :
    AnalyticAt ℝ amplitude 0 := by
  have hinv : AnalyticAt ℝ (fun u : ℝ ↦ (sinc u)⁻¹) 0 :=
    analyticAt_sinc_zero.inv (by simp)
  exact hinv.hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt

theorem sin_ne_zero_of_mem_half {u : ℝ}
    (hu : u ∈ Icc (-(π / 2)) (π / 2))
    (hu0 : u ≠ 0) : sin u ≠ 0 := by
  intro hsu
  apply hu0
  exact (sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hu.1, pi_pos])
    (by linarith [hu.2, pi_pos])).mp hsu

theorem analyticAt_amplitude {u : ℝ}
    (hu : u ∈ Icc (-(π / 2)) (π / 2)) :
    AnalyticAt ℝ amplitude u := by
  by_cases hu0 : u = 0
  · simpa [hu0] using analyticAt_amplitude_zero
  have hsu := sin_ne_zero_of_mem_half hu hu0
  have hrhs : AnalyticAt ℝ (fun x : ℝ ↦ 1 / sin x - 1 / x) u := by
    fun_prop
  apply hrhs.congr
  filter_upwards [eventually_ne_nhds hu0,
      (continuous_sin.tendsto u) (isOpen_ne.mem_nhds hsu)] with x hx0 hsx
  exact (amplitude_eq hx0 hsx).symm

theorem differentiableAt_amplitude {u : ℝ}
    (hu : u ∈ Icc (-(π / 2)) (π / 2)) :
    DifferentiableAt ℝ amplitude u :=
  (analyticAt_amplitude hu).differentiableAt

theorem hasDerivAt_amplitude {u : ℝ}
    (hu : u ∈ Icc (-(π / 2)) (π / 2)) :
    HasDerivAt amplitude (deriv amplitude u) u :=
  (differentiableAt_amplitude hu).hasDerivAt

theorem amplitude_mul_self_nonneg {u : ℝ}
    (hu : u ∈ Icc (-(π / 2)) (π / 2)) :
    0 ≤ amplitude u * u := by
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hsu : sin u < 0 := by
      rw [← neg_pos, ← sin_neg]
      exact sin_pos_of_pos_of_lt_pi (neg_pos.mpr hu0)
        (by linarith [hu.1, pi_pos])
    rw [amplitude_eq hu0.ne (ne_of_lt hsu)]
    have hsle : u ≤ sin u := by
      have := sin_le (show 0 ≤ -u by linarith)
      rw [sin_neg] at this
      linarith
    rw [show (1 / sin u - 1 / u) * u =
        (u - sin u) / sin u by
      field_simp [hu0.ne, ne_of_lt hsu]
      ]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hsle) hsu.le
  · simp
  · have hsu : 0 < sin u :=
      sin_pos_of_pos_of_lt_pi hu0 (by linarith [hu.2, pi_pos])
    rw [amplitude_eq hu0.ne' (ne_of_gt hsu)]
    have hsle := sin_le hu0.le
    rw [show (1 / sin u - 1 / u) * u =
        (u - sin u) / sin u by
      field_simp [hu0.ne', ne_of_gt hsu]
      ]
    exact div_nonneg (sub_nonneg.mpr hsle) hsu.le

theorem deriv_amplitude_nonneg {u : ℝ}
    (hu : u ∈ Icc (-(π / 2)) (π / 2)) :
    0 ≤ deriv amplitude u := by
  by_cases hu0 : u = 0
  · subst u
    have hd := analyticAt_amplitude_zero.differentiableAt.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at hd
    apply ge_of_tendsto hd
    have hIcc : Icc (-(π / 2)) (π / 2) ∈ nhds (0 : ℝ) :=
      Icc_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos])
    have hIcc' : Icc (-(π / 2)) (π / 2) ∈
        nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ :=
      mem_nhdsWithin_of_mem_nhds hIcc
    filter_upwards [self_mem_nhdsWithin, hIcc'] with x hx hxmem
    have hx0 : x ≠ 0 := by simpa using hx
    simp only [slope, amplitude_zero, sub_zero, vsub_eq_sub,
      smul_eq_mul]
    rw [show x⁻¹ * amplitude x =
        (amplitude x * x) / x ^ 2 by
      field_simp [hx0]
      ]
    exact div_nonneg (amplitude_mul_self_nonneg hxmem) (sq_nonneg x)
  · have hsu := sin_ne_zero_of_mem_half hu hu0
    have heq : amplitude =ᶠ[nhds u]
        (fun x : ℝ ↦ 1 / sin x - 1 / x) := by
      filter_upwards [eventually_ne_nhds hu0,
        (continuous_sin.tendsto u) (isOpen_ne.mem_nhds hsu)] with x hx0 hsx
      exact amplitude_eq hx0 hsx
    have hbase := ((hasDerivAt_sin u).inv hsu).sub
      ((hasDerivAt_id u).inv hu0)
    have hbase' : HasDerivAt (fun x : ℝ ↦ 1 / sin x - 1 / x)
        (1 / u ^ 2 - cos u / sin u ^ 2) u := by
      have hfun : (fun x : ℝ ↦ 1 / sin x - 1 / x) =
          sin⁻¹ - id⁻¹ := by
        funext x
        simp only [one_div, Pi.sub_apply, Pi.inv_apply, id_eq]
      have hcoef : 1 / u ^ 2 - cos u / sin u ^ 2 =
          -cos u / sin u ^ 2 - -1 / id u ^ 2 := by
        simp only [id_eq]
        ring
      rw [hfun, hcoef]
      exact hbase
    have hderiv : HasDerivAt amplitude
        (1 / u ^ 2 - cos u / sin u ^ 2) u := by
      exact heq.hasDerivAt_iff.mpr hbase'
    rw [hderiv.deriv]
    have habs : |u| ≤ π / 2 := (abs_le).2 hu
    have hcos0 : 0 ≤ cos u := cos_nonneg_of_mem_Icc hu
    have hsin_sq : u ^ 2 * cos u ≤ sin u ^ 2 := by
      have ht0 : 0 ≤ |u| := abs_nonneg u
      have ht2 : |u| < 2 := by
        exact lt_of_le_of_lt habs (by linarith [pi_lt_four])
      have htsq : |u| ^ 2 < (2 : ℝ) ^ 2 :=
        (sq_lt_sq₀ ht0 (by norm_num)).2 ht2
      have hsmall : |u| ^ 2 ≤ 12 := by norm_num at htsq ⊢; linarith
      have hslo := sin_ge_sub_cube (abs_nonneg u)
      have hcosup := cos_le_taylor_four (abs_nonneg u)
      rw [Real.cos_abs] at hcosup
      have hbase : 0 ≤ |u| - |u| ^ 3 / 6 := by
        rw [show |u| - |u| ^ 3 / 6 = |u| * (1 - |u| ^ 2 / 6) by ring]
        exact mul_nonneg ht0 (by nlinarith [htsq])
      have habspi : |u| ≤ π := by linarith [habs, pi_pos]
      have hsine0 : 0 ≤ sin |u| :=
        sin_nonneg_of_nonneg_of_le_pi ht0 habspi
      have hsloSq : (|u| - |u| ^ 3 / 6) ^ 2 ≤ sin |u| ^ 2 :=
        (sq_le_sq₀ hbase hsine0).2 hslo
      have habssin := Real.abs_sin_eq_sin_abs_of_abs_le_pi habspi
      have hsinSqEq : sin |u| ^ 2 = sin u ^ 2 := by
        rw [← habssin, sq_abs]
      have hcosmult : |u| ^ 2 * cos u ≤
          |u| ^ 2 * (1 - |u| ^ 2 / 2 + |u| ^ 4 / 24) :=
        mul_le_mul_of_nonneg_left hcosup (sq_nonneg |u|)
      have hprod : 0 ≤ |u| ^ 4 * (12 - |u| ^ 2) :=
        mul_nonneg (pow_nonneg ht0 4) (sub_nonneg.mpr hsmall)
      have hpoly : |u| ^ 2 * (1 - |u| ^ 2 / 2 + |u| ^ 4 / 24) ≤
          (|u| - |u| ^ 3 / 6) ^ 2 := by
        nlinarith
      rw [← sq_abs u, ← hsinSqEq]
      exact hcosmult.trans (hpoly.trans hsloSq)
    have hden : 0 < u ^ 2 * sin u ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hu0) (sq_pos_of_ne_zero hsu)
    rw [show 1 / u ^ 2 - cos u / sin u ^ 2 =
        (sin u ^ 2 - u ^ 2 * cos u) /
          (u ^ 2 * sin u ^ 2) by
      field_simp [hu0, hsu]
      ]
    exact div_nonneg (sub_nonneg.mpr hsin_sq) hden.le

theorem amplitude_derivative_data :
    (∀ u ∈ Icc (-(π / 2)) (π / 2),
      HasDerivAt amplitude (deriv amplitude u) u) ∧
    ContinuousOn (deriv amplitude)
      (Icc (-(π / 2)) (π / 2)) ∧
    (∀ u ∈ Icc (-(π / 2)) (π / 2),
      0 ≤ deriv amplitude u) := by
  refine ⟨fun u hu ↦ hasDerivAt_amplitude hu, ?_,
    fun u hu ↦ deriv_amplitude_nonneg hu⟩
  intro u hu
  exact (analyticAt_amplitude hu).deriv.continuousAt.continuousWithinAt

theorem monotoneOn_amplitude :
    MonotoneOn amplitude
      (Icc (-(π / 2)) (π / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun u hu ↦
      (analyticAt_amplitude hu).continuousAt.continuousWithinAt
  · exact fun u hu ↦
      (differentiableAt_amplitude (interior_subset hu)).differentiableWithinAt
  · intro u hu
    exact deriv_amplitude_nonneg (interior_subset hu)

@[simp] theorem amplitude_pi_div_two :
    amplitude (π / 2) = 1 - 2 / π := by
  rw [amplitude_eq (by positivity) (by simp), sin_pi_div_two]
  field_simp [pi_ne_zero]

@[simp] theorem amplitude_neg_pi_div_two :
    amplitude (-(π / 2)) = -(1 - 2 / π) := by
  rw [amplitude_eq
      (neg_ne_zero.mpr (div_ne_zero pi_ne_zero (by norm_num))) (by simp), sin_neg,
    sin_pi_div_two]
  field_simp [pi_ne_zero]
  ring

theorem amplitude_endpoint_variation :
    amplitude (π / 2) -
      amplitude (-(π / 2)) = 2 - 4 / π := by
  rw [amplitude_pi_div_two, amplitude_neg_pi_div_two]
  ring

end

end KernelMonotonicity

end

open KernelMonotonicity


section

namespace KernelReflectedClaim

open scoped Interval
open Real Set MeasureTheory intervalIntegral

noncomputable section

open OddSine

def reflectedIntegral (n : ℕ) (I : RealInterval) (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2,
    sin (((2 * n : ℕ) : ℝ) * (x + θ)) / sin (x + θ)

private def eta (n : ℕ) : ℝ := 100 * π / n

private def amplitude (θ x : ℝ) : ℝ := (sin (x + θ))⁻¹

private def turningPoint (θ : ℝ) : ℝ := π / 2 - θ

private noncomputable def leftIntervals {n : ℕ}
    (F : IntervalFamily n) (θ : ℝ) : Finset RealInterval :=
  F.base.filter fun I ↦ I.2 ≤ turningPoint θ

private noncomputable def rightIntervals {n : ℕ}
    (F : IntervalFamily n) (θ : ℝ) : Finset RealInterval :=
  F.base.filter fun I ↦ turningPoint θ ≤ I.1

private noncomputable def crossingIntervals {n : ℕ}
    (F : IntervalFamily n) (θ : ℝ) : Finset RealInterval :=
  F.base.filter fun I ↦ I.1 < turningPoint θ ∧ turningPoint θ < I.2

private lemma eta_pos {n : ℕ} (hn : 0 < n) : 0 < eta n :=
  div_pos (mul_pos (by norm_num) pi_pos) (by exact_mod_cast hn)

private lemma eta_le_pi_div_two {n : ℕ} (hn : 4096 ≤ n) :
    eta n ≤ π / 2 := by
  have hnR : (4096 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hnR
  dsimp [eta]
  apply (div_le_iff₀ hnpos).2
  nlinarith [pi_pos]

private lemma shifted_mem_band {n : ℕ} (F : IntervalFamily n)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2))
    {I : RealInterval} (hI : I ∈ F.base) {x : ℝ}
    (hx : x ∈ Icc I.1 I.2) :
    eta n ≤ x + θ ∧ x + θ ≤ π - eta n := by
  have haway := F.away_from_axes I hI
  constructor
  · exact (show eta n ≤ I.1 from haway.1) |>.trans hx.1 |>.trans
      (le_add_of_nonneg_right hθ.1)
  · exact (add_le_add hx.2 hθ.2).trans
      (show I.2 + π / 2 ≤ π - eta n by
        dsimp [eta]
        linarith [haway.2])

private lemma sin_shifted_pos {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    {I : RealInterval} (hI : I ∈ F.base) {x : ℝ}
    (hx : x ∈ Icc I.1 I.2) : 0 < sin (x + θ) := by
  have hband := shifted_mem_band F hθ hI hx
  have heta := eta_pos hn
  exact sin_pos_of_pos_of_lt_pi (heta.trans_le hband.1)
    (by linarith [hband.2, heta])

private lemma sin_pos_of_mem_shifted_interval {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    {I : RealInterval} (hI : I ∈ F.base) {u : ℝ}
    (hu : u ∈ Icc (I.1 + θ) (I.2 + θ)) :
    0 < sin u := by
  have hx : u - θ ∈ Icc I.1 I.2 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simpa only [sub_add_cancel] using
    sin_shifted_pos hn F hθ hI hx

private lemma endpointSeparated {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) :
    Set.Pairwise (↑F.base : Set RealInterval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1) := by
  intro I hI J hJ hne
  have hgrid : 0 < π / (n : ℝ) := by
    exact div_pos pi_pos (by exact_mod_cast hn)
  by_cases hfirst : I.1 ≤ J.1
  · left
    by_contra hnot
    have hJinI : J.1 ∈ Icc I.1 I.2 := ⟨hfirst, (lt_of_not_ge hnot).le⟩
    have hsep := F.separated hI hJ hne J.1 hJinI J.1
      ⟨le_rfl, F.ordered J hJ⟩
    have : π / (n : ℝ) ≤ 0 := by simpa using hsep
    exact (not_le_of_gt hgrid) this
  · right
    have hsecond : J.1 ≤ I.1 := (lt_of_not_ge hfirst).le
    by_contra hnot
    have hIinJ : I.1 ∈ Icc J.1 J.2 := ⟨hsecond, (lt_of_not_ge hnot).le⟩
    have hsep := F.separated hI hJ hne I.1
      ⟨le_rfl, F.ordered I hI⟩ I.1 hIinJ
    have : π / (n : ℝ) ≤ 0 := by simpa using hsep
    exact (not_le_of_gt hgrid) this

abbrev Interval := ℝ × ℝ

private lemma endpoint_variation_le_of_monotone
    (s : Finset Interval) (f : ℝ → ℝ) (L U : ℝ)
    (hord : ∀ I ∈ s, I.1 < I.2)
    (hLU : L ≤ U)
    (hinside : ∀ I ∈ s, L ≤ I.1 ∧ I.2 ≤ U)
    (hsep : Set.Pairwise (↑s : Set Interval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1))
    (hmono : MonotoneOn f (Icc L U)) :
    ∑ I ∈ s, (f I.2 - f I.1) ≤ f U - f L := by
  classical
  let t : Finset (Lex Interval) := s.image toLex
  let m := t.card
  let e : Fin m ≃o ↥t := orderIsoOfFin t rfl
  have emem (k : Fin m) : ofLex ((e k : ↥t) : Lex Interval) ∈ s := by
    have hk := (e k).property
    change ((e k : ↥t) : Lex Interval) ∈ s.image toLex at hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨I, hI, hEq⟩
    simpa [← hEq] using hI
  let A : ℕ → ℝ := fun k ↦
    if hk : k < m then f (ofLex ((e ⟨k, hk⟩ : ↥t) : Lex Interval)).1 else f U
  let B : ℕ → ℝ := fun k ↦
    if hk : k < m then f (ofLex ((e ⟨k, hk⟩ : ↥t) : Lex Interval)).2 else f U
  let E : ℕ → ℝ := fun k ↦ B k - A k
  have hchain : ∀ k < m, B k ≤ A (k + 1) := by
    intro k hk
    simp only [B, A, dite_eq_left hk]
    by_cases hks : k + 1 < m
    · rw [dite_eq_left hks]
      apply hmono
      · exact ⟨(hinside _ (emem ⟨k, hk⟩)).1.trans
            (hord _ (emem ⟨k, hk⟩)).le,
          (hinside _ (emem ⟨k, hk⟩)).2⟩
      · exact ⟨(hinside _ (emem ⟨k + 1, hks⟩)).1,
          (hord _ (emem ⟨k + 1, hks⟩)).le.trans
            (hinside _ (emem ⟨k + 1, hks⟩)).2⟩
      have horder : e ⟨k, hk⟩ ≤ e ⟨k + 1, hks⟩ :=
        e.le_iff_le.mpr (by simp)
      have hleft : (ofLex ((e ⟨k, hk⟩ : ↥t) : Lex Interval)).1 ≤
          (ofLex ((e ⟨k + 1, hks⟩ : ↥t) : Lex Interval)).1 := by
        exact (Prod.Lex.le_iff.mp horder).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
      have hne : ofLex ((e ⟨k, hk⟩ : ↥t) : Lex Interval) ≠
          ofLex ((e ⟨k + 1, hks⟩ : ↥t) : Lex Interval) := by
        intro heq
        have heq' : e ⟨k, hk⟩ = e ⟨k + 1, hks⟩ := by
          apply Subtype.ext
          exact ofLex.injective heq
        have : (⟨k, hk⟩ : Fin m) = ⟨k + 1, hks⟩ := e.injective heq'
        simp at this
      rcases hsep (emem ⟨k, hk⟩) (emem ⟨k + 1, hks⟩) hne with hgood | hbad
      · exact hgood
      · have hstrict := hord _ (emem ⟨k + 1, hks⟩)
        linarith
    · rw [dite_eq_right hks]
      exact hmono
        ⟨(hinside _ (emem ⟨k, hk⟩)).1.trans (hord _ (emem ⟨k, hk⟩)).le,
          (hinside _ (emem ⟨k, hk⟩)).2⟩
        ⟨hLU, le_rfl⟩ (hinside _ (emem ⟨k, hk⟩)).2
  have htelescope :=
    sum_interval_error_le_of_monotone_endpoints
      (n := 1) (m := m) (A := A) (B := B) (E := E) (by norm_num)
      (fun k hk ↦ by simp [E]) hchain
  have hsum : (∑ I ∈ s, (f I.2 - f I.1)) =
      ∑ k ∈ Finset.range m, E k := by
    calc
      (∑ I ∈ s, (f I.2 - f I.1)) =
          ∑ J ∈ t, (f (ofLex J).2 - f (ofLex J).1) := by
            symm
            simpa [t] using (sum_image (s := s)
              (f := fun J : Lex Interval ↦ f (ofLex J).2 - f (ofLex J).1)
              toLex.injective.injOn)
      _ = ∑ J : ↥t, (f (ofLex (J.1 : Lex Interval)).2 -
          f (ofLex (J.1 : Lex Interval)).1) := by
            symm
            exact (sum_subtype (M := ℝ) (s := t) (p := fun J ↦ J ∈ t)
              (by simp) (fun J : Lex Interval ↦
                f (ofLex J).2 - f (ofLex J).1)).symm
      _ = ∑ i : Fin m, (f (ofLex ((e i : ↥t) : Lex Interval)).2 -
          f (ofLex ((e i : ↥t) : Lex Interval)).1) := by
            exact (e.toEquiv.sum_comp (fun J : ↥t ↦
              f (ofLex (J.1 : Lex Interval)).2 -
                f (ofLex (J.1 : Lex Interval)).1)).symm
      _ = ∑ i : Fin m, E i := by
            apply sum_congr rfl
            intro i _
            simp [E, A, B, i.isLt]
      _ = ∑ k ∈ Finset.range m, E k := Fin.sum_univ_eq_sum_range E m
  rw [hsum]
  by_cases hm : m = 0
  · simpa [hm] using sub_nonneg.mpr (hmono ⟨le_rfl, hLU⟩ ⟨hLU, le_rfl⟩ hLU)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hA0 : A 0 = f (ofLex ((e ⟨0, hmpos⟩ : ↥t) : Lex Interval)).1 := by
      simp [A, hmpos]
    have hAm : A m = f U := by simp [A]
    rw [hA0, hAm] at htelescope
    simp only [Nat.cast_one, div_one] at htelescope
    exact htelescope.trans (sub_le_sub_left
      (hmono ⟨le_rfl, hLU⟩
        ⟨(hinside _ (emem ⟨0, hmpos⟩)).1,
          (hord _ (emem ⟨0, hmpos⟩)).le.trans
            (hinside _ (emem ⟨0, hmpos⟩)).2⟩
        (hinside _ (emem ⟨0, hmpos⟩)).1) _)

private lemma endpoint_variation_le_of_antitone
    (s : Finset Interval) (f : ℝ → ℝ) (L U : ℝ)
    (hord : ∀ I ∈ s, I.1 < I.2)
    (hLU : L ≤ U)
    (hinside : ∀ I ∈ s, L ≤ I.1 ∧ I.2 ≤ U)
    (hsep : Set.Pairwise (↑s : Set Interval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1))
    (hanti : AntitoneOn f (Icc L U)) :
    ∑ I ∈ s, (f I.1 - f I.2) ≤ f L - f U := by
  have h := endpoint_variation_le_of_monotone s (-f) L U hord hLU hinside hsep
    (fun _ hx _ hy hxy ↦ neg_le_neg (hanti hx hy hxy))
  simpa only [Pi.neg_apply, neg_sub_neg] using h

private lemma endpoint_cos_eq {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ} {I : RealInterval}
    (hI : I ∈ F.base) :
    cos ((2 * (n : ℝ)) * (I.2 + θ)) =
      cos ((2 * (n : ℝ)) * (I.1 + θ)) := by
  obtain ⟨a, b, ha, hb⟩ := F.grid_endpoints I hI
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [ha, hb]
  have hphase (k : ℤ) :
      (2 * (n : ℝ)) * ((k : ℝ) * π / n + θ) =
        (2 * (n : ℝ)) * θ + (k : ℝ) * (2 * π) := by
    field_simp [hnR]
    ring
  rw [hphase a, hphase b, cos_add_int_mul_two_pi,
    cos_add_int_mul_two_pi]

private lemma shifted_integral_eq {n : ℕ} (I : RealInterval) (θ : ℝ) :
    reflectedIntegral n I θ =
      ∫ u in I.1 + θ..I.2 + θ,
        (sin u)⁻¹ * sin ((2 * (n : ℝ)) * u) := by
  have hshift := integral_comp_add_right
    (fun u : ℝ ↦ (sin u)⁻¹ * sin ((2 * (n : ℝ)) * u))
    θ (a := I.1) (b := I.2)
  rw [← hshift]
  unfold reflectedIntegral
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [div_eq_mul_inv]
  ring

private lemma local_left_bound {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    {I : RealInterval} (hI : I ∈ leftIntervals F θ) :
    |reflectedIntegral n I θ| ≤
      (amplitude θ I.1 - amplitude θ I.2) / n := by
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hbase : I ∈ F.base := (mem_filter.mp hI).1
  have hside : I.2 ≤ turningPoint θ := (mem_filter.mp hI).2
  have hab : I.1 + θ ≤ I.2 + θ := by
    linarith [F.ordered I hbase]
  have hderiv : ∀ u ∈ Icc (I.1 + θ) (I.2 + θ),
      HasDerivAt sin⁻¹ (-cos u / sin u ^ 2) u := by
    intro u hu
    exact (hasDerivAt_sin u).inv
      (ne_of_gt (sin_pos_of_mem_shifted_interval hn0 F hθ hbase hu))
  have hcont : ContinuousOn (fun u : ℝ ↦ -cos u / sin u ^ 2)
      (Icc (I.1 + θ) (I.2 + θ)) := by
    intro u hu
    have hsin : sin u ≠ 0 := ne_of_gt
      (sin_pos_of_mem_shifted_interval hn0 F hθ hbase hu)
    exact ((continuous_cos.continuousAt.neg).div
      (continuous_sin.continuousAt.pow 2) (pow_ne_zero 2 hsin)).continuousWithinAt
  have hnonpos : ∀ u ∈ Icc (I.1 + θ) (I.2 + θ),
      -cos u / sin u ^ 2 ≤ 0 := by
    intro u hu
    have huHalf : u ≤ π / 2 := by
      dsimp [turningPoint] at hside
      linarith [hu.2]
    have huNonneg : -(π / 2) ≤ u := by
      have hx : u - θ ∈ Icc I.1 I.2 :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hband := shifted_mem_band F hθ hbase hx
      linarith [hband.1, eta_pos hn0, pi_pos]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (cos_nonneg_of_mem_Icc ⟨huNonneg, huHalf⟩))
      (sq_nonneg _)
  have hosc := abs_integral_mul_sin_le_of_deriv_nonpos
    (h := sin⁻¹) (h' := fun u : ℝ ↦ -cos u / sin u ^ 2)
    hn0 hab hderiv hcont hnonpos (endpoint_cos_eq hn0 F hbase)
  rw [shifted_integral_eq]
  have hamp : amplitude θ I.2 ≤ amplitude θ I.1 := by
    have hsinA : 0 < sin (I.1 + θ) :=
      sin_shifted_pos hn0 F hθ hbase ⟨le_rfl, F.ordered I hbase⟩
    have hbandA := shifted_mem_band F hθ hbase
      ⟨le_rfl, F.ordered I hbase⟩
    have hsinmono : sin (I.1 + θ) ≤ sin (I.2 + θ) :=
      sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hbandA.1, eta_pos hn0, pi_pos])
        (by dsimp [turningPoint] at hside; linarith)
        (by linarith [F.ordered I hbase])
    simpa only [amplitude, one_div] using
      one_div_le_one_div_of_le hsinA hsinmono
  change |∫ u in I.1 + θ..I.2 + θ,
      (sin u)⁻¹ * sin ((2 * (n : ℝ)) * u)| ≤
    |(sin (I.2 + θ))⁻¹ - (sin (I.1 + θ))⁻¹| / n at hosc
  have hamp' : (sin (I.2 + θ))⁻¹ ≤
      (sin (I.1 + θ))⁻¹ := by simpa only [amplitude] using hamp
  rw [abs_of_nonpos (sub_nonpos.mpr hamp')] at hosc
  simpa only [amplitude, neg_sub] using hosc

private lemma local_right_bound {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    {I : RealInterval} (hI : I ∈ rightIntervals F θ) :
    |reflectedIntegral n I θ| ≤
      (amplitude θ I.2 - amplitude θ I.1) / n := by
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hbase : I ∈ F.base := (mem_filter.mp hI).1
  have hside : turningPoint θ ≤ I.1 := (mem_filter.mp hI).2
  have hab : I.1 + θ ≤ I.2 + θ := by
    linarith [F.ordered I hbase]
  have hderiv : ∀ u ∈ Icc (I.1 + θ) (I.2 + θ),
      HasDerivAt sin⁻¹ (-cos u / sin u ^ 2) u := by
    intro u hu
    exact (hasDerivAt_sin u).inv
      (ne_of_gt (sin_pos_of_mem_shifted_interval hn0 F hθ hbase hu))
  have hcont : ContinuousOn (fun u : ℝ ↦ -cos u / sin u ^ 2)
      (Icc (I.1 + θ) (I.2 + θ)) := by
    intro u hu
    have hsin : sin u ≠ 0 := ne_of_gt
      (sin_pos_of_mem_shifted_interval hn0 F hθ hbase hu)
    exact ((continuous_cos.continuousAt.neg).div
      (continuous_sin.continuousAt.pow 2) (pow_ne_zero 2 hsin)).continuousWithinAt
  have hnonneg : ∀ u ∈ Icc (I.1 + θ) (I.2 + θ),
      0 ≤ -cos u / sin u ^ 2 := by
    intro u hu
    have huHalf : π / 2 ≤ u := by
      dsimp [turningPoint] at hside
      linarith [hu.1]
    have huTop : u ≤ π + π / 2 := by
      have hx : u - θ ∈ Icc I.1 I.2 :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hband := shifted_mem_band F hθ hbase hx
      linarith [hband.2, eta_pos hn0, pi_pos]
    exact div_nonneg (neg_nonneg.mpr
      (Real.cos_nonpos_of_pi_div_two_le_of_le huHalf huTop)) (sq_nonneg _)
  have hosc := abs_integral_mul_sin_le_of_deriv_nonneg
    (h := sin⁻¹) (h' := fun u : ℝ ↦ -cos u / sin u ^ 2)
    hn0 hab hderiv hcont hnonneg (endpoint_cos_eq hn0 F hbase)
  rw [shifted_integral_eq]
  have hamp : amplitude θ I.1 ≤ amplitude θ I.2 := by
    have hsinB : 0 < sin (I.2 + θ) :=
      sin_shifted_pos hn0 F hθ hbase ⟨F.ordered I hbase, le_rfl⟩
    have hcompOrder : π - (I.2 + θ) ≤
        π - (I.1 + θ) := by linarith [F.ordered I hbase]
    have hcompTop : π - (I.1 + θ) ≤ π / 2 := by
      dsimp [turningPoint] at hside
      linarith
    have hcompLow : -(π / 2) ≤ π - (I.2 + θ) := by
      have hband := shifted_mem_band F hθ hbase
        ⟨F.ordered I hbase, le_rfl⟩
      linarith [hband.2, eta_pos hn0, pi_pos]
    have hsinmono := sin_le_sin_of_le_of_le_pi_div_two
      hcompLow hcompTop hcompOrder
    rw [sin_pi_sub, sin_pi_sub] at hsinmono
    simpa only [amplitude, one_div] using
      one_div_le_one_div_of_le hsinB hsinmono
  change |∫ u in I.1 + θ..I.2 + θ,
      (sin u)⁻¹ * sin ((2 * (n : ℝ)) * u)| ≤
    |(sin (I.2 + θ))⁻¹ - (sin (I.1 + θ))⁻¹| / n at hosc
  have hamp' : (sin (I.1 + θ))⁻¹ ≤
      (sin (I.2 + θ))⁻¹ := by simpa only [amplitude] using hamp
  rw [abs_of_nonneg (sub_nonneg.mpr hamp')] at hosc
  simpa only [amplitude] using hosc

private lemma amplitude_antitone_left {n : ℕ} (hn : 4096 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2))
    (hbranch : eta n ≤ turningPoint θ) :
    AntitoneOn (amplitude θ) (Icc (eta n) (turningPoint θ)) := by
  intro x hx y hy hxy
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hsinX : 0 < sin (x + θ) := by
    apply sin_pos_of_pos_of_lt_pi
    · linarith [hx.1, eta_pos hn0, hθ.1]
    · dsimp [turningPoint] at hy
      linarith [hy.2, pi_pos]
  have hsinmono : sin (x + θ) ≤ sin (y + θ) :=
    sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hx.1, eta_pos hn0, hθ.1, pi_pos])
      (by dsimp [turningPoint] at hy; linarith [hy.2])
      (by linarith)
  simpa only [amplitude, one_div] using
    one_div_le_one_div_of_le hsinX hsinmono

private lemma amplitude_monotone_right {n : ℕ} (hn : 4096 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2))
    (hbranch : turningPoint θ ≤ π / 2 - eta n) :
    MonotoneOn (amplitude θ)
      (Icc (turningPoint θ) (π / 2 - eta n)) := by
  intro x hx y hy hxy
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hsinY : 0 < sin (y + θ) := by
    apply sin_pos_of_pos_of_lt_pi
    · dsimp [turningPoint] at hx
      linarith [hx.1, pi_pos]
    · linarith [hy.2, eta_pos hn0, hθ.2]
  have hcompOrder : π - (y + θ) ≤ π - (x + θ) := by
    linarith
  have hcompTop : π - (x + θ) ≤ π / 2 := by
    dsimp [turningPoint] at hx
    linarith [hx.1]
  have hcompLow : -(π / 2) ≤ π - (y + θ) := by
    linarith [hy.2, eta_pos hn0, hθ.2, pi_pos]
  have hsinmono := sin_le_sin_of_le_of_le_pi_div_two
    hcompLow hcompTop hcompOrder
  rw [sin_pi_sub, sin_pi_sub] at hsinmono
  simpa only [amplitude, one_div] using
    one_div_le_one_div_of_le hsinY hsinmono

private lemma sum_left_le {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ leftIntervals F θ, |reflectedIntegral n I θ| ≤
      1 / ((n : ℝ) * sin (eta n)) := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  by_cases hbranch : eta n ≤ turningPoint θ
  · have hvar := endpoint_variation_le_of_antitone
      (leftIntervals F θ) (amplitude θ) (eta n) (turningPoint θ)
      (fun I hI ↦ F.nondegenerate I (mem_filter.mp hI).1)
      hbranch
      (fun I hI ↦ ⟨(F.away_from_axes I (mem_filter.mp hI).1).1,
        (mem_filter.mp hI).2⟩)
      (fun I hI J hJ hne ↦ endpointSeparated hn0 F
        (mem_filter.mp hI).1 (mem_filter.mp hJ).1 hne)
      (amplitude_antitone_left hn hθ hbranch)
    have hturn : amplitude θ (turningPoint θ) = 1 := by
      simp [amplitude, turningPoint]
    have hampEta : amplitude θ (eta n) ≤ 1 / sin (eta n) := by
      have hsineta : 0 < sin (eta n) :=
        sin_pos_of_pos_of_lt_pi (eta_pos hn0)
          ((eta_le_pi_div_two hn).trans_lt (by linarith [pi_pos]))
      have hsinmono : sin (eta n) ≤ sin (eta n + θ) :=
        sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [eta_pos hn0, pi_pos])
          (by dsimp [turningPoint] at hbranch; linarith)
          (by linarith [hθ.1])
      simpa only [amplitude, one_div] using
        one_div_le_one_div_of_le hsineta hsinmono
    calc
      ∑ I ∈ leftIntervals F θ, |reflectedIntegral n I θ| ≤
          ∑ I ∈ leftIntervals F θ,
            (amplitude θ I.1 - amplitude θ I.2) / n :=
        sum_le_sum fun I hI ↦ local_left_bound hn F hθ hI
      _ = (∑ I ∈ leftIntervals F θ,
            (amplitude θ I.1 - amplitude θ I.2)) / n := by
        rw [sum_div]
      _ ≤ (1 / sin (eta n)) / n := by
        apply (div_le_div_iff_of_pos_right (by exact_mod_cast hn0)).2
        rw [hturn] at hvar
        linarith
      _ = 1 / ((n : ℝ) * sin (eta n)) := by
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn0]
  · have hempty : leftIntervals F θ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hmem
      have hI := (mem_filter.mp hmem).1
      have hside := (mem_filter.mp hmem).2
      have haway := (F.away_from_axes I hI).1
      have hstrict := F.nondegenerate I hI
      dsimp [eta, turningPoint] at hbranch hside
      linarith
    rw [hempty]
    simp
    have hsineta : 0 < sin (eta n) :=
      sin_pos_of_pos_of_lt_pi (eta_pos hn0)
        ((eta_le_pi_div_two hn).trans_lt (by linarith [pi_pos]))
    exact mul_nonneg (inv_nonneg.mpr hsineta.le)
      (inv_nonneg.mpr (show (0 : ℝ) ≤ n by positivity))

private lemma sum_right_le {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ rightIntervals F θ, |reflectedIntegral n I θ| ≤
      1 / ((n : ℝ) * sin (eta n)) := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  by_cases hbranch : turningPoint θ ≤ π / 2 - eta n
  · have hvar := endpoint_variation_le_of_monotone
      (rightIntervals F θ) (amplitude θ) (turningPoint θ)
        (π / 2 - eta n)
      (fun I hI ↦ F.nondegenerate I (mem_filter.mp hI).1)
      hbranch
      (fun I hI ↦ ⟨(mem_filter.mp hI).2,
        (F.away_from_axes I (mem_filter.mp hI).1).2⟩)
      (fun I hI J hJ hne ↦ endpointSeparated hn0 F
        (mem_filter.mp hI).1 (mem_filter.mp hJ).1 hne)
      (amplitude_monotone_right hn hθ hbranch)
    have hturn : amplitude θ (turningPoint θ) = 1 := by
      simp [amplitude, turningPoint]
    have hampU : amplitude θ (π / 2 - eta n) ≤
        1 / sin (eta n) := by
      have hsineta : 0 < sin (eta n) :=
        sin_pos_of_pos_of_lt_pi (eta_pos hn0)
          ((eta_le_pi_div_two hn).trans_lt (by linarith [pi_pos]))
      have hcompOrder : eta n ≤
          π - ((π / 2 - eta n) + θ) := by
        linarith [hθ.2]
      have hcompTop : π - ((π / 2 - eta n) + θ) ≤
          π / 2 := by
        dsimp [turningPoint] at hbranch
        linarith
      have hsinmono := sin_le_sin_of_le_of_le_pi_div_two
        (x := eta n)
        (y := π - ((π / 2 - eta n) + θ))
        (by linarith [eta_pos hn0, pi_pos]) hcompTop hcompOrder
      rw [sin_pi_sub] at hsinmono
      simpa only [amplitude, one_div] using
        one_div_le_one_div_of_le hsineta hsinmono
    calc
      ∑ I ∈ rightIntervals F θ, |reflectedIntegral n I θ| ≤
          ∑ I ∈ rightIntervals F θ,
            (amplitude θ I.2 - amplitude θ I.1) / n :=
        sum_le_sum fun I hI ↦ local_right_bound hn F hθ hI
      _ = (∑ I ∈ rightIntervals F θ,
            (amplitude θ I.2 - amplitude θ I.1)) / n := by
        rw [sum_div]
      _ ≤ (1 / sin (eta n)) / n := by
        apply (div_le_div_iff_of_pos_right (by exact_mod_cast hn0)).2
        rw [hturn] at hvar
        linarith
      _ = 1 / ((n : ℝ) * sin (eta n)) := by
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn0]
  · have hempty : rightIntervals F θ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hmem
      have hI := (mem_filter.mp hmem).1
      have hside := (mem_filter.mp hmem).2
      have haway := (F.away_from_axes I hI).2
      have hstrict := F.nondegenerate I hI
      dsimp [eta, turningPoint] at hbranch hside
      linarith
    rw [hempty]
    simp
    have hsineta : 0 < sin (eta n) :=
      sin_pos_of_pos_of_lt_pi (eta_pos hn0)
        ((eta_le_pi_div_two hn).trans_lt (by linarith [pi_pos]))
    exact mul_nonneg (inv_nonneg.mpr hsineta.le)
      (inv_nonneg.mpr (show (0 : ℝ) ≤ n by positivity))

private lemma crossing_pointwise_bound {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    {I : RealInterval} (hI : I ∈ crossingIntervals F θ) :
    |reflectedIntegral n I θ| ≤ 12 * π / n := by
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hnR : (4096 : ℝ) ≤ n := by exact_mod_cast hn
  have hnRpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hbase : I ∈ F.base := (mem_filter.mp hI).1
  have hcross := (mem_filter.mp hI).2
  have hnorm := norm_integral_le_of_norm_le_const
    (a := I.1) (b := I.2) (C := (2 : ℝ))
    (f := fun x : ℝ ↦
      sin (((2 * n : ℕ) : ℝ) * (x + θ)) / sin (x + θ))
    (fun x hx ↦ by
      rw [Set.uIoc_of_le (F.ordered I hbase)] at hx
      have hxI : x ∈ Icc I.1 I.2 := ⟨hx.1.le, hx.2⟩
      have hdist : |(x + θ) - π / 2| ≤ 6 * π / n := by
        have hwidth := F.short I hbase
        dsimp [turningPoint] at hcross
        rw [abs_le]
        constructor <;> linarith [hxI.1, hxI.2]
      have hsmall : |(x + θ) - π / 2| ≤ 1 := by
        have hpi4 : π < 4 := pi_lt_four
        have hfrac : 6 * π / (n : ℝ) < 1 := by
          apply (div_lt_iff₀ hnRpos).2
          nlinarith
        exact hdist.trans hfrac.le
      have hcos : (1 : ℝ) / 2 ≤ cos ((x + θ) - π / 2) := by
        have hlow := Real.one_sub_sq_div_two_le_cos
          (x := (x + θ) - π / 2)
        have hsq : ((x + θ) - π / 2) ^ 2 ≤ 1 := by
          have habs0 : 0 ≤ |(x + θ) - π / 2| := abs_nonneg _
          nlinarith [sq_abs ((x + θ) - π / 2)]
        linarith
      have hsin : (1 : ℝ) / 2 ≤ sin (x + θ) := by
        rw [← Real.cos_sub_pi_div_two]
        exact hcos
      rw [norm_eq_abs, abs_div, abs_of_nonneg (by linarith : 0 ≤ sin (x + θ))]
      apply (div_le_iff₀ (by linarith : 0 < sin (x + θ))).2
      nlinarith [abs_sin_le_one
        (((2 * n : ℕ) : ℝ) * (x + θ))])
  unfold reflectedIntegral
  rw [norm_eq_abs] at hnorm
  calc
    |∫ x in I.1..I.2,
        sin (((2 * n : ℕ) : ℝ) * (x + θ)) /
          sin (x + θ)| ≤ 2 * |I.2 - I.1| := hnorm
    _ = 2 * (I.2 - I.1) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (F.ordered I hbase))]
    _ ≤ 2 * (6 * π / n) := by
      gcongr
      exact F.short I hbase
    _ = 12 * π / n := by ring

private lemma card_crossing_le_one {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) (θ : ℝ) :
    (crossingIntervals F θ).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro I hI J hJ
  have hbaseI := (mem_filter.mp hI).1
  have hbaseJ := (mem_filter.mp hJ).1
  by_contra hne
  have hcrossI := (mem_filter.mp hI).2
  have hcrossJ := (mem_filter.mp hJ).2
  have hsep := F.separated hbaseI hbaseJ hne (turningPoint θ)
    ⟨hcrossI.1.le, hcrossI.2.le⟩ (turningPoint θ)
    ⟨hcrossJ.1.le, hcrossJ.2.le⟩
  have hpi : 0 < π / (n : ℝ) :=
    div_pos pi_pos (by exact_mod_cast hn)
  have : π / (n : ℝ) ≤ 0 := by simpa using hsep
  exact (not_le_of_gt hpi) this

private lemma sum_crossing_le {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ crossingIntervals F θ, |reflectedIntegral n I θ| ≤
      12 * π / n := by
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  calc
    ∑ I ∈ crossingIntervals F θ, |reflectedIntegral n I θ| ≤
        ∑ _I ∈ crossingIntervals F θ, 12 * π / n :=
      sum_le_sum fun I hI ↦ crossing_pointwise_bound hn F hθ hI
    _ = ((crossingIntervals F θ).card : ℝ) * (12 * π / n) := by simp
    _ ≤ 1 * (12 * π / n) := by
      gcongr
      exact_mod_cast card_crossing_le_one hn0 F θ
    _ = 12 * π / n := one_mul _

private lemma base_partition {n : ℕ} (F : IntervalFamily n) (θ : ℝ) :
    F.base = (leftIntervals F θ ∪ rightIntervals F θ) ∪
      crossingIntervals F θ := by
  classical
  ext I
  simp only [leftIntervals, rightIntervals, crossingIntervals, mem_filter,
    Finset.mem_union]
  constructor
  · intro hI
    by_cases hleft : I.2 ≤ turningPoint θ
    · exact Or.inl (Or.inl ⟨hI, hleft⟩)
    · by_cases hright : turningPoint θ ≤ I.1
      · exact Or.inl (Or.inr ⟨hI, hright⟩)
      · exact Or.inr ⟨hI, lt_of_not_ge hright, lt_of_not_ge hleft⟩
  · rintro ((⟨hI, _⟩ | ⟨hI, _⟩) | ⟨hI, _⟩) <;> exact hI

private lemma disjoint_left_right {n : ℕ} (F : IntervalFamily n)
    (θ : ℝ) : Disjoint (leftIntervals F θ) (rightIntervals F θ) := by
  classical
  rw [Finset.disjoint_left]
  intro I hleft hright
  have hbase := (mem_filter.mp hleft).1
  have hstrict := F.nondegenerate I hbase
  linarith [(mem_filter.mp hleft).2, (mem_filter.mp hright).2]

private lemma disjoint_sides_crossing {n : ℕ} (F : IntervalFamily n)
    (θ : ℝ) :
    Disjoint (leftIntervals F θ ∪ rightIntervals F θ)
      (crossingIntervals F θ) := by
  classical
  rw [Finset.disjoint_left]
  intro I hsides hcross
  simp only [Finset.mem_union] at hsides
  have hc := (mem_filter.mp hcross).2
  rcases hsides with hleft | hright
  · linarith [(mem_filter.mp hleft).2, hc.2]
  · linarith [(mem_filter.mp hright).2, hc.1]

theorem sum_abs_reflectedIntegral_le {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I : ↥F.base, |reflectedIntegral n I.1 θ| ≤
      2 / ((n : ℝ) * sin (100 * π / n)) + 12 * π / n := by
  classical
  rw [← sum_subtype F.base (by simp)
    (fun I ↦ |reflectedIntegral n I θ|)]
  rw [base_partition F θ,
    sum_union (disjoint_sides_crossing F θ),
    sum_union (disjoint_left_right F θ)]
  have hleft := sum_left_le hn F hθ
  have hright := sum_right_le hn F hθ
  have hcross := sum_crossing_le hn F hθ
  dsimp [eta] at hleft hright
  calc
    (∑ I ∈ leftIntervals F θ, |reflectedIntegral n I θ|) +
          (∑ I ∈ rightIntervals F θ, |reflectedIntegral n I θ|) +
        ∑ I ∈ crossingIntervals F θ, |reflectedIntegral n I θ| ≤
      1 / ((n : ℝ) * sin (100 * π / n)) +
        1 / ((n : ℝ) * sin (100 * π / n)) +
          12 * π / n := by linarith
    _ = 2 / ((n : ℝ) * sin (100 * π / n)) +
          12 * π / n := by ring

end

end KernelReflectedClaim

end

section

namespace ConcreteKernelClaims

open scoped Interval
open Real Set MeasureTheory intervalIntegral

noncomputable section

open OddSine

abbrev Interval := ℝ × ℝ

theorem endpoint_variation_le_of_monotone
    (s : Finset Interval) (f : ℝ → ℝ) (L U : ℝ)
    (hord : ∀ I ∈ s, I.1 < I.2)
    (hLU : L ≤ U)
    (hinside : ∀ I ∈ s, L ≤ I.1 ∧ I.2 ≤ U)
    (hsep : Set.Pairwise (↑s : Set Interval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1))
    (hmono : MonotoneOn f (Icc L U)) :
    ∑ I ∈ s, (f I.2 - f I.1) ≤ f U - f L := by
  classical
  let t : Finset (Lex Interval) := s.image toLex
  let m := t.card
  let e : Fin m ≃o ↥t := orderIsoOfFin t rfl
  have emem (k : Fin m) : ofLex ((e k : ↥t) : Lex Interval) ∈ s := by
    have hk := (e k).property
    change ((e k : ↥t) : Lex Interval) ∈ s.image toLex at hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨I, hI, hEq⟩
    simpa [← hEq] using hI
  let A : ℕ → ℝ := fun k ↦
    if hk : k < m then f (ofLex ((e ⟨k, hk⟩ : ↥t) : Lex Interval)).1 else f U
  let B : ℕ → ℝ := fun k ↦
    if hk : k < m then f (ofLex ((e ⟨k, hk⟩ : ↥t) : Lex Interval)).2 else f U
  let E : ℕ → ℝ := fun k ↦ B k - A k
  have hchain : ∀ k < m, B k ≤ A (k + 1) := by
    intro k hk
    simp only [B, A, dite_eq_left hk]
    by_cases hks : k + 1 < m
    · rw [dite_eq_left hks]
      apply hmono
      · exact ⟨(hinside _ (emem ⟨k, hk⟩)).1.trans
            (hord _ (emem ⟨k, hk⟩)).le,
          (hinside _ (emem ⟨k, hk⟩)).2⟩
      · exact ⟨(hinside _ (emem ⟨k + 1, hks⟩)).1,
          (hord _ (emem ⟨k + 1, hks⟩)).le.trans
            (hinside _ (emem ⟨k + 1, hks⟩)).2⟩
      have horder : e ⟨k, hk⟩ ≤ e ⟨k + 1, hks⟩ :=
        e.le_iff_le.mpr (by simp)
      have hleft : (ofLex ((e ⟨k, hk⟩ : ↥t) : Lex Interval)).1 ≤
          (ofLex ((e ⟨k + 1, hks⟩ : ↥t) : Lex Interval)).1 := by
        exact (Prod.Lex.le_iff.mp horder).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
      have hne : ofLex ((e ⟨k, hk⟩ : ↥t) : Lex Interval) ≠
          ofLex ((e ⟨k + 1, hks⟩ : ↥t) : Lex Interval) := by
        intro heq
        have heq' : e ⟨k, hk⟩ = e ⟨k + 1, hks⟩ := by
          apply Subtype.ext
          exact ofLex.injective heq
        have : (⟨k, hk⟩ : Fin m) = ⟨k + 1, hks⟩ := e.injective heq'
        simp at this
      rcases hsep (emem ⟨k, hk⟩) (emem ⟨k + 1, hks⟩) hne with hgood | hbad
      · exact hgood
      · have hstrict := hord _ (emem ⟨k + 1, hks⟩)
        linarith
    · rw [dite_eq_right hks]
      exact hmono
        ⟨(hinside _ (emem ⟨k, hk⟩)).1.trans (hord _ (emem ⟨k, hk⟩)).le,
          (hinside _ (emem ⟨k, hk⟩)).2⟩
        ⟨hLU, le_rfl⟩ (hinside _ (emem ⟨k, hk⟩)).2
  have htelescope :=
    sum_interval_error_le_of_monotone_endpoints
      (n := 1) (m := m) (A := A) (B := B) (E := E) (by norm_num)
      (fun k hk ↦ by simp [E]) hchain
  have hsum : (∑ I ∈ s, (f I.2 - f I.1)) = ∑ k ∈ Finset.range m, E k := by
    calc
      (∑ I ∈ s, (f I.2 - f I.1)) =
          ∑ J ∈ t, (f (ofLex J).2 - f (ofLex J).1) := by
            symm
            simpa [t] using (sum_image (s := s)
              (f := fun J : Lex Interval ↦ f (ofLex J).2 - f (ofLex J).1)
              toLex.injective.injOn)
      _ = ∑ J : ↥t, (f (ofLex (J.1 : Lex Interval)).2 -
          f (ofLex (J.1 : Lex Interval)).1) := by
            symm
            exact (sum_subtype (M := ℝ) (s := t) (p := fun J ↦ J ∈ t)
              (by simp) (fun J : Lex Interval ↦
                f (ofLex J).2 - f (ofLex J).1)).symm
      _ = ∑ i : Fin m, (f (ofLex ((e i : ↥t) : Lex Interval)).2 -
          f (ofLex ((e i : ↥t) : Lex Interval)).1) := by
            exact (e.toEquiv.sum_comp (fun J : ↥t ↦
              f (ofLex (J.1 : Lex Interval)).2 -
                f (ofLex (J.1 : Lex Interval)).1)).symm
      _ = ∑ i : Fin m, E i := by
            apply sum_congr rfl
            intro i _
            simp [E, A, B, i.isLt]
      _ = ∑ k ∈ Finset.range m, E k := Fin.sum_univ_eq_sum_range E m
  rw [hsum]
  by_cases hm : m = 0
  · simpa [hm] using sub_nonneg.mpr (hmono ⟨le_rfl, hLU⟩ ⟨hLU, le_rfl⟩ hLU)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hA0 : A 0 = f (ofLex ((e ⟨0, hmpos⟩ : ↥t) : Lex Interval)).1 := by
      simp [A, hmpos]
    have hAm : A m = f U := by simp [A]
    rw [hA0, hAm] at htelescope
    simp only [Nat.cast_one, div_one] at htelescope
    exact htelescope.trans (sub_le_sub_left
      (hmono ⟨le_rfl, hLU⟩
        ⟨(hinside _ (emem ⟨0, hmpos⟩)).1,
          (hord _ (emem ⟨0, hmpos⟩)).le.trans
            (hinside _ (emem ⟨0, hmpos⟩)).2⟩
        (hinside _ (emem ⟨0, hmpos⟩)).1) _)

theorem endpoint_variation_le_of_antitone
    (s : Finset Interval) (f : ℝ → ℝ) (L U : ℝ)
    (hord : ∀ I ∈ s, I.1 < I.2)
    (hLU : L ≤ U)
    (hinside : ∀ I ∈ s, L ≤ I.1 ∧ I.2 ≤ U)
    (hsep : Set.Pairwise (↑s : Set Interval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1))
    (hanti : AntitoneOn f (Icc L U)) :
    ∑ I ∈ s, (f I.1 - f I.2) ≤ f L - f U := by
  have h := endpoint_variation_le_of_monotone s (-f) L U hord hLU hinside hsep
    (fun _ hx _ hy hxy ↦ neg_le_neg (hanti hx hy hxy))
  simpa only [Pi.neg_apply, neg_sub_neg] using h

def replacementIntegral (n : ℕ) (I : RealInterval) (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2,
    amplitude (x - θ) *
      sin ((2 * (n : ℝ)) * (x - θ))

private lemma endpointSeparated {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) :
    Set.Pairwise (↑F.base : Set RealInterval)
      (fun I J ↦ I.2 ≤ J.1 ∨ J.2 ≤ I.1) := by
  intro I hI J hJ hne
  have hgrid : 0 < π / (n : ℝ) :=
    div_pos pi_pos (by exact_mod_cast hn)
  by_cases hfirst : I.1 ≤ J.1
  · left
    by_contra hnot
    have hJinI : J.1 ∈ Icc I.1 I.2 :=
      ⟨hfirst, (lt_of_not_ge hnot).le⟩
    have hsep := F.separated hI hJ hne J.1 hJinI J.1
      ⟨le_rfl, F.ordered J hJ⟩
    have : π / (n : ℝ) ≤ 0 := by simpa using hsep
    exact (not_le_of_gt hgrid) this
  · right
    have hsecond : J.1 ≤ I.1 := (lt_of_not_ge hfirst).le
    by_contra hnot
    have hIinJ : I.1 ∈ Icc J.1 J.2 :=
      ⟨hsecond, (lt_of_not_ge hnot).le⟩
    have hsep := F.separated hI hJ hne I.1
      ⟨le_rfl, F.ordered I hI⟩ I.1 hIinJ
    have : π / (n : ℝ) ≤ 0 := by simpa using hsep
    exact (not_le_of_gt hgrid) this

private lemma shifted_mem_half {n : ℕ} (F : IntervalFamily n)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2))
    {I : RealInterval} (hI : I ∈ F.base) {u : ℝ}
    (hu : u ∈ Icc (I.1 - θ) (I.2 - θ)) :
    u ∈ Icc (-(π / 2)) (π / 2) := by
  have hquadrant := F.in_first_quadrant I hI
  constructor
  · linarith [hu.1, hquadrant.1, hθ.2]
  · linarith [hu.2, hquadrant.2, hθ.1]

private lemma shifted_endpoint_cos_eq {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ} {I : RealInterval}
    (hI : I ∈ F.base) :
    cos ((2 * (n : ℝ)) * (I.2 - θ)) =
      cos ((2 * (n : ℝ)) * (I.1 - θ)) := by
  obtain ⟨a, b, ha, hb⟩ := F.grid_endpoints I hI
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [ha, hb]
  calc
    cos ((2 * (n : ℝ)) * ((b : ℝ) * π / n - θ)) =
        cos ((b : ℝ) * (2 * π) - (2 * (n : ℝ)) * θ) := by
          congr 1
          field_simp [hn0]
    _ = cos ((2 * (n : ℝ)) * θ) :=
      cos_int_mul_two_pi_sub _ b
    _ = cos ((a : ℝ) * (2 * π) - (2 * (n : ℝ)) * θ) :=
      (cos_int_mul_two_pi_sub _ a).symm
    _ = cos ((2 * (n : ℝ)) * ((a : ℝ) * π / n - θ)) := by
          congr 1
          field_simp [hn0]

private lemma replacementIntegral_shifted (n : ℕ) (I : RealInterval)
    (θ : ℝ) :
    replacementIntegral n I θ =
      ∫ u in I.1 - θ..I.2 - θ,
        amplitude u *
          sin ((2 * (n : ℝ)) * u) := by
  exact integral_comp_sub_right
    (fun u : ℝ ↦
      amplitude u *
        sin ((2 * (n : ℝ)) * u)) θ

private lemma abs_replacementIntegral_le {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2))
    {I : RealInterval} (hI : I ∈ F.base) :
    |replacementIntegral n I θ| ≤
      (amplitude (I.2 - θ) -
        amplitude (I.1 - θ)) / n := by
  rw [replacementIntegral_shifted]
  have hdata :=
    amplitude_derivative_data
  have hosc := abs_integral_mul_sin_le_of_deriv_nonneg
    (h := amplitude)
    (h' := deriv amplitude)
    hn (sub_le_sub_right (F.ordered I hI) θ)
    (fun u hu ↦ hdata.1 u (shifted_mem_half F hθ hI hu))
    (hdata.2.1.mono (fun u hu ↦ shifted_mem_half F hθ hI hu))
    (fun u hu ↦ hdata.2.2 u (shifted_mem_half F hθ hI hu))
    (shifted_endpoint_cos_eq hn F hI)
  have hmono := monotoneOn_amplitude
    (shifted_mem_half F hθ hI
      ⟨le_rfl, sub_le_sub_right (F.ordered I hI) θ⟩)
    (shifted_mem_half F hθ hI
      ⟨sub_le_sub_right (F.ordered I hI) θ, le_rfl⟩)
    (sub_le_sub_right (F.ordered I hI) θ)
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at hosc
  exact hosc

theorem sum_abs_replacementIntegral_le {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I ∈ F.base, |replacementIntegral n I θ| ≤
      (2 - 4 / π) / n := by
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  let f : ℝ → ℝ := fun x ↦
    amplitude (x - θ)
  have hfmono : MonotoneOn f (Icc 0 (π / 2)) := by
    intro x hx y hy hxy
    exact monotoneOn_amplitude
      ⟨by linarith [hx.1, hθ.2], by linarith [hx.2, hθ.1]⟩
      ⟨by linarith [hy.1, hθ.2], by linarith [hy.2, hθ.1]⟩
      (sub_le_sub_right hxy θ)
  have htel := endpoint_variation_le_of_monotone F.base f 0 (π / 2)
    F.nondegenerate (by positivity) F.in_first_quadrant
    (endpointSeparated hn0 F) hfmono
  have hglobal : f (π / 2) - f 0 ≤
      amplitude (π / 2) -
        amplitude (-(π / 2)) := by
    apply sub_le_sub
    · exact monotoneOn_amplitude
        ⟨by linarith [hθ.2, pi_pos], by linarith [hθ.1]⟩
        ⟨by linarith [pi_pos], le_rfl⟩ (by linarith [hθ.1])
    · exact monotoneOn_amplitude
        ⟨le_rfl, by linarith [pi_pos]⟩
        ⟨by linarith [hθ.2], by linarith [hθ.1, pi_pos]⟩
        (by linarith [hθ.2])
  calc
    ∑ I ∈ F.base, |replacementIntegral n I θ| ≤
        ∑ I ∈ F.base, (f I.2 - f I.1) / n := by
          apply sum_le_sum
          intro I hI
          exact abs_replacementIntegral_le hn0 F hθ hI
    _ = (∑ I ∈ F.base, (f I.2 - f I.1)) / n := by
          rw [sum_div]
    _ ≤ (f (π / 2) - f 0) / n := by
          exact div_le_div_of_nonneg_right htel (Nat.cast_nonneg n)
    _ ≤ (amplitude (π / 2) -
        amplitude (-(π / 2))) / n := by
          exact div_le_div_of_nonneg_right hglobal (Nat.cast_nonneg n)
    _ = (2 - 4 / π) / n := by
          rw [amplitude_endpoint_variation]

theorem sum_abs_replacementIntegral_subtype_le {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∑ I : ↥F.base, |replacementIntegral n I.1 θ| ≤
      (2 - 4 / π) / n := by
  rw [Finset.univ_eq_attach]
  calc
    ∑ I ∈ F.base.attach, |replacementIntegral n I.1 θ| =
        ∑ I ∈ F.base, |replacementIntegral n I θ| :=
      sum_attach F.base (fun I ↦ |replacementIntegral n I θ|)
    _ ≤ (2 - 4 / π) / n :=
      sum_abs_replacementIntegral_le hn F hθ

def quotientIntegral (n : ℕ) (I : RealInterval) (θ : ℝ) : ℝ :=
  ∫ x in I.1..I.2,
    (sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
      sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ))

private lemma quotientFirst_eq_principal_add_replacement {n : ℕ} (hn : 0 < n)
    {u : ℝ} (huHalf : u ∈ Icc (-(π / 2)) (π / 2))
    (hu : u ≠ 0) :
    sin ((2 * n : ℕ) * u) / sin u =
      2 * (n : ℝ) * sinc (2 * (n : ℝ) * u) +
        amplitude u *
          sin (2 * (n : ℝ) * u) := by
  have hsin := sin_ne_zero_of_mem_half
    huHalf hu
  have hscale : (2 * (n : ℝ)) ≠ 0 := by positivity
  have harg : 2 * (n : ℝ) * u ≠ 0 := mul_ne_zero hscale hu
  rw [sinc_of_ne_zero harg,
    amplitude_eq hu hsin]
  norm_cast
  field_simp [hu, hsin, hscale]
  ring

theorem quotientIntegral_eq_principal_add_replacement_sub_reflected
    {n : ℕ} (hn : 0 < n) (F : IntervalFamily n)
    {I : RealInterval} (hI : I ∈ F.base) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    quotientIntegral n I θ =
      principalIntegral n I θ +
        replacementIntegral n I θ -
          KernelReflectedClaim.reflectedIntegral n I θ := by
  let p : ℝ → ℝ := fun x ↦
    2 * (n : ℝ) * sinc (2 * (n : ℝ) * (x - θ))
  let r : ℝ → ℝ := fun x ↦
    amplitude (x - θ) *
      sin (2 * (n : ℝ) * (x - θ))
  let q : ℝ → ℝ := fun x ↦
    sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ)
  let s : ℝ → ℝ := fun x ↦
    sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)
  have hord := F.ordered I hI
  have hpint : IntervalIntegrable p volume I.1 I.2 := by
    apply Continuous.intervalIntegrable
    dsimp [p]
    fun_prop
  have hrcont : ContinuousOn r (uIcc I.1 I.2) := by
    intro x hx
    have hxI : x ∈ Icc I.1 I.2 := by
      simpa [uIcc_of_le hord] using hx
    have hxHalf : x - θ ∈ Icc (-(π / 2)) (π / 2) :=
      shifted_mem_half F hθ hI
        ⟨sub_le_sub_right hxI.1 θ, sub_le_sub_right hxI.2 θ⟩
    have hamp : ContinuousAt
        (fun y : ℝ ↦
          amplitude (y - θ)) x := by
      have hsub : ContinuousAt (fun y : ℝ ↦ y - θ) x :=
        continuousAt_id.sub continuousAt_const
      simpa only [Function.comp_def] using
        (analyticAt_amplitude
          hxHalf).continuousAt.comp_of_eq hsub rfl
    exact (hamp.mul (by fun_prop)).continuousWithinAt
  have hrint : IntervalIntegrable r volume I.1 I.2 := hrcont.intervalIntegrable
  have hscont : ContinuousOn s (uIcc I.1 I.2) := by
    intro x hx
    have hxI : x ∈ Icc I.1 I.2 := by
      simpa [uIcc_of_le hord] using hx
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hmesh : 0 < 100 * π / (n : ℝ) := by positivity
    have haxes := F.away_from_axes I hI
    have hsumPos : 0 < x + θ := by
      linarith [hxI.1, haxes.1, hθ.1]
    have hsumLt : x + θ < π := by
      linarith [hxI.2, haxes.2, hθ.2]
    have hsin : sin (x + θ) ≠ 0 :=
      ne_of_gt (sin_pos_of_pos_of_lt_pi hsumPos hsumLt)
    have hnum : ContinuousAt
        (fun y : ℝ ↦ sin ((2 * n : ℕ) * (y + θ))) x := by
      fun_prop
    have hden : ContinuousAt (fun y : ℝ ↦ sin (y + θ)) x := by
      fun_prop
    exact (hnum.div hden hsin).continuousWithinAt
  have hsint : IntervalIntegrable s volume I.1 I.2 := hscont.intervalIntegrable
  have hqr : ∀ᵐ x ∂volume, x ∈ uIoc I.1 I.2 → q x = p x + r x := by
    filter_upwards [Measure.ae_ne volume θ] with x hxt hx
    have hxIoc : x ∈ Ioc I.1 I.2 := by
      simpa [uIoc_of_le hord] using hx
    have hxI : x ∈ Icc I.1 I.2 := ⟨hxIoc.1.le, hxIoc.2⟩
    have hu : x - θ ≠ 0 := sub_ne_zero.mpr hxt
    have huHalf : x - θ ∈ Icc (-(π / 2)) (π / 2) :=
      shifted_mem_half F hθ hI
        ⟨sub_le_sub_right hxI.1 θ, sub_le_sub_right hxI.2 θ⟩
    exact quotientFirst_eq_principal_add_replacement hn huHalf hu
  have hqrRestrict : p + r =ᵐ[volume.restrict (uIoc I.1 I.2)] q := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume θ)] with x hx hxt
    have hxIoc : x ∈ Ioc I.1 I.2 := by
      simpa [uIoc_of_le hord] using hx
    have hxI : x ∈ Icc I.1 I.2 := ⟨hxIoc.1.le, hxIoc.2⟩
    have hu : x - θ ≠ 0 := sub_ne_zero.mpr hxt
    have huHalf : x - θ ∈ Icc (-(π / 2)) (π / 2) :=
      shifted_mem_half F hθ hI
        ⟨sub_le_sub_right hxI.1 θ, sub_le_sub_right hxI.2 θ⟩
    exact (quotientFirst_eq_principal_add_replacement hn huHalf hu).symm
  have hqint : IntervalIntegrable q volume I.1 I.2 :=
    (hpint.add hrint).congr_ae hqrRestrict
  have hfirst : (∫ x in I.1..I.2, q x) =
      (∫ x in I.1..I.2, p x) + ∫ x in I.1..I.2, r x := by
    rw [intervalIntegral.integral_congr_ae hqr,
      intervalIntegral.integral_add hpint hrint]
  rw [quotientIntegral, show (fun x : ℝ ↦
      sin ((2 * n : ℕ) * (x - θ)) / sin (x - θ) -
        sin ((2 * n : ℕ) * (x + θ)) / sin (x + θ)) =
      fun x ↦ q x - s x by rfl,
    intervalIntegral.integral_sub hqint hsint, hfirst]
  rfl

theorem total_kernel_error_le_two_thirds {n : ℕ} (hn : 4096 ≤ n) :
    2 / π + 2 / (n * sin (100 * π / n)) +
        12 * π / n + (2 - 4 / π) / n ≤ 2 / 3 := by
  have hnR : (4096 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hnR
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  let x : ℝ := 100 * π / n
  have hxpos : 0 < x := by positivity
  have hxle : x ≤ 1 / 10 := by
    rw [show x = 100 * π / n by rfl, div_le_iff₀ hnpos]
    nlinarith [pi_lt_four]
  have hxsq : x ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg x]
  have hsin0 := sin_ge_sub_cube hxpos.le
  have hsin : (99 / 100) * x ≤ sin x := by
    nlinarith [mul_nonneg hxpos.le (sub_nonneg.mpr hxsq)]
  have hden : 300 ≤ (n : ℝ) * sin x := by
    calc
      (300 : ℝ) ≤ 99 * π := by
        nlinarith [pi_gt_d2]
      _ = (n : ℝ) * ((99 / 100) * x) := by
        dsimp [x]
        field_simp [hn0]
      _ ≤ (n : ℝ) * sin x := mul_le_mul_of_nonneg_left hsin hnpos.le
  have hdenpos : 0 < (n : ℝ) * sin x := lt_of_lt_of_le (by norm_num) hden
  have hreflectedPole : 2 / ((n : ℝ) * sin x) ≤ 1 / 150 := by
    apply (div_le_iff₀ hdenpos).2
    nlinarith
  have hprincipal : 2 / π ≤ 100 / 157 := by
    apply (div_le_iff₀ pi_pos).2
    nlinarith [pi_gt_d2]
  have hcrossing : 12 * π / (n : ℝ) ≤ 189 / 20480 := by
    apply (div_le_iff₀ hnpos).2
    nlinarith [pi_lt_d2]
  have hreplacement : (2 - 4 / π) / (n : ℝ) ≤ 1 / 2048 := by
    apply (div_le_iff₀ hnpos).2
    have : 0 ≤ 4 / π := div_nonneg (by norm_num) pi_pos.le
    nlinarith
  change 2 / π + 2 / ((n : ℝ) * sin x) +
      12 * π / n + (2 - 4 / π) / n ≤ 2 / 3
  calc
    2 / π + 2 / ((n : ℝ) * sin x) +
          12 * π / n + (2 - 4 / π) / n ≤
        100 / 157 + 1 / 150 + 189 / 20480 + 1 / 2048 := by linarith
    _ ≤ 2 / 3 := by norm_num

theorem signed_kernel_residual_le_two_thirds {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n) (α : ↥F.base → ℝ)
    (hα : Discrepancy.IsSign α) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    |(∑ I : ↥F.base, α I * quotientIntegral n I.1 θ) -
        (∑ I ∈ nearBaseIntervals F θ,
          α I * principalIntegral n I.1 θ)| ≤
      2 / 3 := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  let principal : ↥F.base → ℝ := fun I ↦
    principalIntegral n I.1 θ
  let replacement : ↥F.base → ℝ := fun I ↦
    replacementIntegral n I.1 θ
  let reflected : ↥F.base → ℝ := fun I ↦
    KernelReflectedClaim.reflectedIntegral n I.1 θ
  have hαAbs (I : ↥F.base) : |α I| = 1 := by
    rcases hα I with hI | hI <;> simp [hI]
  have hquotient :
      (∑ I : ↥F.base, α I * quotientIntegral n I.1 θ) =
        (∑ I : ↥F.base, α I * principal I) +
          (∑ I : ↥F.base, α I * replacement I) -
            ∑ I : ↥F.base, α I * reflected I := by
    simp_rw [quotientIntegral_eq_principal_add_replacement_sub_reflected
      hn0 F (hI := Subtype.property _) hθ]
    simp_rw [mul_sub, mul_add, sum_sub_distrib,
      sum_add_distrib]
    rfl
  have hpartition :
      (∑ I : ↥F.base, α I * principal I) =
        (∑ I ∈ nearBaseIntervals F θ,
          α I * principal I) +
        ∑ I ∈ distantBaseIntervals F θ,
          α I * principal I := by
    rw [distantBaseIntervals_eq_sdiff]
    calc
      (∑ I : ↥F.base, α I * principal I) =
          (∑ I ∈ Finset.univ \
              nearBaseIntervals F θ,
            α I * principal I) +
          ∑ I ∈ nearBaseIntervals F θ,
            α I * principal I :=
        (Finset.sum_sdiff
          (Finset.subset_univ
            (nearBaseIntervals F θ))).symm
      _ = (∑ I ∈ nearBaseIntervals F θ,
            α I * principal I) +
          ∑ I ∈ Finset.univ \
              nearBaseIntervals F θ,
            α I * principal I := add_comm _ _
  have hresidual :
      (∑ I : ↥F.base, α I * quotientIntegral n I.1 θ) -
          (∑ I ∈ nearBaseIntervals F θ,
            α I * principalIntegral n I.1 θ) =
        (∑ I ∈ distantBaseIntervals F θ,
          α I * principal I) +
        (∑ I : ↥F.base, α I * replacement I) -
          ∑ I : ↥F.base, α I * reflected I := by
    rw [hquotient, hpartition]
    dsimp only [principal]
    ring
  have hprincipal :
      |∑ I ∈ distantBaseIntervals F θ,
          α I * principal I| ≤ 2 / π := by
    calc
      |∑ I ∈ distantBaseIntervals F θ,
          α I * principal I| ≤
          ∑ I ∈ distantBaseIntervals F θ,
            |α I * principal I| := abs_sum_le_sum_abs _ _
      _ = ∑ I ∈ distantBaseIntervals F θ,
            |principal I| := by
          apply sum_congr rfl
          intro I hI
          rw [abs_mul, hαAbs, one_mul]
      _ ≤ 2 / π :=
        sum_abs_principalIntegral_distant_le_two_div_pi
          hn0 F hθ
  have hreplacement :
      |∑ I : ↥F.base, α I * replacement I| ≤
        (2 - 4 / π) / n := by
    calc
      |∑ I : ↥F.base, α I * replacement I| ≤
          ∑ I : ↥F.base, |α I * replacement I| :=
        abs_sum_le_sum_abs _ _
      _ = ∑ I : ↥F.base, |replacement I| := by
          apply sum_congr rfl
          intro I hI
          rw [abs_mul, hαAbs, one_mul]
      _ ≤ (2 - 4 / π) / n :=
        sum_abs_replacementIntegral_subtype_le hn F hθ
  have hreflected :
      |∑ I : ↥F.base, α I * reflected I| ≤
        2 / ((n : ℝ) * sin (100 * π / n)) +
          12 * π / n := by
    calc
      |∑ I : ↥F.base, α I * reflected I| ≤
          ∑ I : ↥F.base, |α I * reflected I| :=
        abs_sum_le_sum_abs _ _
      _ = ∑ I : ↥F.base, |reflected I| := by
          apply sum_congr rfl
          intro I hI
          rw [abs_mul, hαAbs, one_mul]
      _ ≤ 2 / ((n : ℝ) * sin (100 * π / n)) +
          12 * π / n :=
        KernelReflectedClaim.sum_abs_reflectedIntegral_le hn F hθ
  rw [hresidual]
  calc
    |(∑ I ∈ distantBaseIntervals F θ,
          α I * principal I) +
        (∑ I : ↥F.base, α I * replacement I) -
          ∑ I : ↥F.base, α I * reflected I| ≤
        |∑ I ∈ distantBaseIntervals F θ,
          α I * principal I| +
        |∑ I : ↥F.base, α I * replacement I| +
        |∑ I : ↥F.base, α I * reflected I| := by
          linarith [abs_add_le
            (∑ I ∈ distantBaseIntervals F θ,
              α I * principal I)
            (∑ I : ↥F.base, α I * replacement I),
            abs_sub
              ((∑ I ∈ distantBaseIntervals F θ,
                α I * principal I) +
                ∑ I : ↥F.base, α I * replacement I)
              (∑ I : ↥F.base, α I * reflected I)]
    _ ≤ 2 / π + (2 - 4 / π) / n +
        (2 / ((n : ℝ) * sin (100 * π / n)) +
          12 * π / n) := by linarith
    _ ≤ 2 / 3 := by
      linarith [total_kernel_error_le_two_thirds hn]

end

end ConcreteKernelClaims

end


end Erdos228
