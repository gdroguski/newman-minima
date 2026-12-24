module

-- Locally adapted from open-math-agents PR 3834 (commit 22725d2606ffd73f0208ed4d1039dbb8217b7358).
-- Changes for the Newman proof: use a local sign sum instead of FormalConjectures,
-- expose Bounds, and give the final theorem an explicit type and a new name.
-- Split into four modules for bounded memory, with Mathlib 4.35 compatibility edits.
public import FlatCore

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

namespace CosineConstruction

open Set

noncomputable section

def parameterNumerator (t : ℕ) : ℕ := 2 ^ (t + 11) + 2 ^ t - 1

def cosineDelta (γ : ℝ) : ℝ :=
  (1 / 2 ^ 8 : ℝ) * γ ^ 3 * sqrt γ

def threshold (n : ℕ) (γ : ℝ) : ℝ :=
  cosineDelta γ * sqrt n

structure Parameters (n t : ℕ) (γ : ℝ) : Prop where
  n_pos : 0 < n
  t_odd : Odd t
  equation : γ * n = parameterNumerator t
  gamma_lower : (1 / 2 ^ 43 : ℝ) < γ
  gamma_upper : γ ≤ (1 / 2 ^ 40 : ℝ)

theorem Parameters.gamma_pos {n t : ℕ} {γ : ℝ}
    (h : Parameters n t γ) : 0 < γ :=
  lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / 2 ^ 43) h.gamma_lower.le

theorem cosineDelta_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < cosineDelta γ := by
  simp only [cosineDelta]
  positivity

theorem threshold_pos {n : ℕ} {γ : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) : 0 < threshold n γ := by
  simp only [threshold]
  exact mul_pos (cosineDelta_pos hγ) (sqrt_pos.2 (by exact_mod_cast hn))

theorem Parameters.toEvenParameters {n t : ℕ} {γ : ℝ}
    (h : Parameters n t γ) : EvenParameters n t γ where
  t_odd := h.t_odd
  gamma_pos := h.gamma_pos
  gamma_le := h.gamma_upper
  equation := by simpa [parameterNumerator, gammaNumerator] using h.equation

theorem Parameters.eta_pos {n t : ℕ} {γ : ℝ}
    (h : Parameters n t γ) :
    0 < 2 * (evenT t : ℝ) * π / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  have hTR : (0 : ℝ) < evenT t := by
    exact_mod_cast (show 0 < evenT t by simp [evenT])
  exact div_pos (mul_pos (mul_pos (by norm_num) hTR) pi_pos) hnR

theorem Parameters.eta_lt {n t : ℕ} {γ : ℝ}
    (h : Parameters n t γ) :
    2 * (evenT t : ℝ) * π / n < 1 / 2048 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  have hTle : (2 * evenT t : ℝ) ≤ γ * n := by
    rw [h.equation]
    exact_mod_cast (show 2 * evenT t ≤ parameterNumerator t by
      rw [parameterNumerator, two_mul_evenT]
      have hp : 0 < 2 ^ t := by positivity
      omega)
  have hpi : π < 4 := pi_lt_four
  have hgam : γ ≤ 1 / 2 ^ 40 := h.gamma_upper
  have hγ : 0 < γ := h.gamma_pos
  calc
    2 * (evenT t : ℝ) * π / n ≤
        (γ * n) * π / n := by
      gcongr
    _ = γ * π := by field_simp
    _ < γ * 4 := by gcongr
    _ ≤ (1 / 2 ^ 40 : ℝ) * 4 := by gcongr
    _ < 1 / 2048 := by norm_num

theorem Parameters.ratio_lower {n t : ℕ} {γ : ℝ}
    (h : Parameters n t γ) :
    (15 / 16 : ℝ) * (γ * n) < 2 * evenT t := by
  rw [h.equation]
  have hnat : 15 * parameterNumerator t < 16 * (2 * evenT t) := by
    rw [parameterNumerator, evenT]
    have hp : 0 < 2 ^ t := by positivity
    rw [show 2 ^ (t + 11) = 2 ^ t * 2 ^ 11 by rw [pow_add],
      show 2 ^ (t + 10) = 2 ^ t * 2 ^ 10 by rw [pow_add]]
    norm_num
    omega
  have hreal : (15 : ℝ) * parameterNumerator t < 16 * (2 * evenT t) := by
    exact_mod_cast hnat
  norm_num at hreal ⊢
  nlinarith

private theorem sqrt_two_mul_evenT (t : ℕ) :
    sqrt (2 * (evenT t : ℝ)) =
      32 * sqrt (2 ^ (t + 1) : ℝ) := by
  have hpow : (2 * (evenT t : ℝ)) = (2 ^ (t + 1) : ℝ) * 32 ^ 2 := by
    norm_num [evenT, pow_add]
    ring
  rw [hpow, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ (t + 1)),
    sqrt_sq_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
  ring

theorem Parameters.threshold_le_normalized_good {n t : ℕ} {γ : ℝ}
    (h : Parameters n t γ) :
    threshold n γ ≤
      sqrt (2 ^ (t + 1) : ℝ) *
        (2 * (evenT t : ℝ) * π / n) ^ 3 / 128 := by
  let A : ℝ := γ * n
  let B : ℝ := 2 * evenT t
  have hnR : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  have hγ : 0 < γ := h.gamma_pos
  have hA : 0 < A := mul_pos hγ hnR
  have hB : 0 < B := by
    dsimp [B]
    have hT : (0 : ℝ) < evenT t := by
      exact_mod_cast (show 0 < evenT t by simp [evenT])
    positivity
  have hratio : (15 / 16 : ℝ) * A < B := by
    simpa [A, B] using h.ratio_lower
  have hratioSq : (15 / 16 : ℝ) ^ 2 * A < B := by
    have : (15 / 16 : ℝ) ^ 2 < 15 / 16 := by norm_num
    nlinarith
  have hsqrtRatio : (15 / 16 : ℝ) * sqrt A < sqrt B := by
    have hsA : 0 ≤ sqrt A := sqrt_nonneg _
    have hsB : 0 ≤ sqrt B := sqrt_nonneg _
    have hsA2 : (sqrt A) ^ 2 = A := sq_sqrt hA.le
    have hsB2 : (sqrt B) ^ 2 = B := sq_sqrt hB.le
    nlinarith
  have hcubes : (15 / 16 : ℝ) ^ 3 * A ^ 3 < B ^ 3 := by
    have hp := pow_lt_pow_left₀ hratio
      (mul_nonneg (by norm_num) hA.le) (by norm_num : (3 : ℕ) ≠ 0)
    simpa only [mul_pow] using hp
  have hprod : (15 / 16 : ℝ) ^ 4 * (A ^ 3 * sqrt A) <
      B ^ 3 * sqrt B := by
    have hsApos : 0 < sqrt A := sqrt_pos.2 hA
    have hrpos : (0 : ℝ) < 15 / 16 := by norm_num
    have hm := mul_lt_mul hcubes hsqrtRatio.le
      (mul_pos hrpos hsApos) (pow_nonneg hB.le 3)
    calc
      (15 / 16 : ℝ) ^ 4 * (A ^ 3 * sqrt A) =
          ((15 / 16 : ℝ) ^ 3 * A ^ 3) *
            ((15 / 16 : ℝ) * sqrt A) := by ring
      _ < B ^ 3 * sqrt B := hm
  have hnumeric : (16 : ℝ) < 3 ^ 3 * (15 / 16 : ℝ) ^ 4 := by norm_num
  have hpiCube : (3 : ℝ) ^ 3 < π ^ 3 := by
    nlinarith [Real.pi_gt_three, sq_nonneg (π - 3)]
  have hmain : 16 * (A ^ 3 * sqrt A) <
      π ^ 3 * (B ^ 3 * sqrt B) := by
    have hAprodpos : 0 < A ^ 3 * sqrt A :=
      mul_pos (pow_pos hA 3) (sqrt_pos.2 hA)
    have hrprodpos : 0 < (15 / 16 : ℝ) ^ 4 * (A ^ 3 * sqrt A) := by
      positivity
    have hpiCubePos : 0 < π ^ 3 := pow_pos pi_pos 3
    calc
      16 * (A ^ 3 * sqrt A) <
          (3 ^ 3 * (15 / 16 : ℝ) ^ 4) * (A ^ 3 * sqrt A) := by
        exact mul_lt_mul_of_pos_right hnumeric hAprodpos
      _ = 3 ^ 3 * ((15 / 16 : ℝ) ^ 4 * (A ^ 3 * sqrt A)) := by ring
      _ < π ^ 3 * ((15 / 16 : ℝ) ^ 4 * (A ^ 3 * sqrt A)) :=
        mul_lt_mul_of_pos_right hpiCube hrprodpos
      _ < π ^ 3 * (B ^ 3 * sqrt B) :=
        mul_lt_mul_of_pos_left hprod hpiCubePos
  have hsqrtA : sqrt A = sqrt γ * sqrt n := by
    dsimp [A]
    rw [sqrt_mul (le_of_lt hγ)]
  have hsqrtB : sqrt B = 32 * sqrt (2 ^ (t + 1) : ℝ) := by
    simpa [B] using sqrt_two_mul_evenT t
  have hscaled :
      (1 / 256 : ℝ) * γ ^ 3 * sqrt γ * sqrt n <
        sqrt (2 ^ (t + 1) : ℝ) *
          (B * π / n) ^ 3 / 128 := by
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    have hlhs :
        (1 / 256 : ℝ) * γ ^ 3 * sqrt γ * sqrt n =
          (16 * (A ^ 3 * sqrt A)) / (4096 * n ^ 3) := by
      calc
        (1 / 256 : ℝ) * γ ^ 3 * sqrt γ * sqrt n =
            (1 / 256 : ℝ) * γ ^ 3 *
              (sqrt γ * sqrt n) := by ring
        _ = (1 / 256 : ℝ) * γ ^ 3 * sqrt A := by rw [← hsqrtA]
        _ = (16 * (A ^ 3 * sqrt A)) / (4096 * n ^ 3) := by
          dsimp [A]
          field_simp [hn0]
          ring
    have hs : sqrt (2 ^ (t + 1) : ℝ) = sqrt B / 32 := by
      rw [hsqrtB]
      ring
    have hrhs :
        sqrt (2 ^ (t + 1) : ℝ) * (B * π / n) ^ 3 / 128 =
          (π ^ 3 * (B ^ 3 * sqrt B)) / (4096 * n ^ 3) := by
      rw [hs]
      field_simp [hn0]
      ring
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right hmain (by positivity)
  norm_num [threshold, cosineDelta, B] at hscaled ⊢
  exact hscaled.le

def rsNormalization (t : ℕ) : ℝ := (sqrt (2 ^ (t + 1) : ℝ))⁻¹

def scaledDerivP (r t : ℕ) (x : ℝ) : ℂ :=
  (rsNormalization t : ℂ) *
    (Complex.I / (evenT t : ℝ)) ^ r *
      ((eulerDerivative^[r]) (rudinShapiroP t)).eval
        (unitPoint (x / evenT t))

def scaledDerivQ (r t : ℕ) (x : ℝ) : ℂ :=
  (rsNormalization t : ℂ) *
    (Complex.I / (evenT t : ℝ)) ^ r *
      ((eulerDerivative^[r]) (rudinShapiroQ t)).eval
        (unitPoint (x / evenT t))

def normalizedH (t : ℕ) (x : ℝ) : ℂ :=
  unitPoint x * scaledDerivP 0 t x +
    unitPoint (2 * x) * scaledDerivQ 0 t x

theorem rsNormalization_pos (t : ℕ) : 0 < rsNormalization t := by
  simp only [rsNormalization]
  positivity

theorem normalized_energy (t : ℕ) (x : ℝ) :
    ‖scaledDerivP 0 t x‖ ^ 2 +
      ‖scaledDerivQ 0 t x‖ ^ 2 = 1 := by
  have henergy := rudinShapiro_energy t (norm_unitPoint (x / evenT t))
  have hEpos : (0 : ℝ) < (2 ^ (t + 1) : ℝ) := by positivity
  have hspos : 0 < sqrt (2 ^ (t + 1) : ℝ) := sqrt_pos.2 hEpos
  have hsquare := sq_sqrt hEpos.le
  simp only [scaledDerivP, scaledDerivQ, pow_zero, one_mul,
    Function.iterate_zero_apply, norm_one, norm_mul, Complex.norm_real, norm_eq_abs,
    abs_of_pos (rsNormalization_pos t)]
  rw [show
    (rsNormalization t * 1 * ‖(rudinShapiroP t).eval (unitPoint (x / evenT t))‖) ^ 2 +
      (rsNormalization t * 1 * ‖(rudinShapiroQ t).eval (unitPoint (x / evenT t))‖) ^ 2 =
      rsNormalization t ^ 2 *
        (‖(rudinShapiroP t).eval (unitPoint (x / evenT t))‖ ^ 2 +
          ‖(rudinShapiroQ t).eval (unitPoint (x / evenT t))‖ ^ 2) by ring,
    henergy]
  simp only [rsNormalization]
  field_simp
  exact hsquare.symm

private theorem normalizedDerivative_bound
    (p : Polynomial ℂ) (t r : ℕ) (x : ℝ)
    (hdeg : p.natDegree ≤ 2 ^ t)
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 →
      ‖p.eval z‖ ≤ sqrt (2 ^ (t + 1) : ℝ)) :
    ‖(rsNormalization t : ℂ) *
        (Complex.I / (evenT t : ℝ)) ^ r *
        ((eulerDerivative^[r]) p).eval
          (unitPoint (x / evenT t))‖ ≤ (1 / 2 ^ 10 : ℝ) ^ r := by
  have heuler :=
    norm_iterate_eulerDerivative_eval_le_pow_mul_circleSup
      hdeg hcircle r (norm_unitPoint (x / evenT t))
  have hTnat : 0 < evenT t := by simp [evenT]
  have hTpos : (0 : ℝ) < evenT t := by exact_mod_cast hTnat
  have hspos : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  have hpowcast : ((2 ^ t : ℕ) : ℝ) / evenT t = 1 / 2 ^ 10 := by
    rw [evenT_eq_pow_mul]
    push_cast
    field_simp
    norm_num
  have hnonneg : 0 ≤ (1 / (evenT t : ℝ)) ^ r := by positivity
  calc
    ‖(rsNormalization t : ℂ) *
        (Complex.I / (evenT t : ℝ)) ^ r *
        ((eulerDerivative^[r]) p).eval
          (unitPoint (x / evenT t))‖ =
      rsNormalization t * (1 / (evenT t : ℝ)) ^ r *
        ‖((eulerDerivative^[r]) p).eval
          (unitPoint (x / evenT t))‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_div, norm_I]
      simp only [Complex.norm_real, norm_eq_abs,
        abs_of_pos (rsNormalization_pos t), abs_of_pos hTpos, one_div]
    _ ≤ rsNormalization t * (1 / (evenT t : ℝ)) ^ r *
        (((2 ^ t : ℕ) : ℝ) ^ r * sqrt (2 ^ (t + 1) : ℝ)) := by
      exact mul_le_mul_of_nonneg_left heuler
        (mul_nonneg (rsNormalization_pos t).le hnonneg)
    _ = (((2 ^ t : ℕ) : ℝ) / evenT t) ^ r := by
      rw [rsNormalization]
      field_simp
      ring
    _ = (1 / 2 ^ 10 : ℝ) ^ r := by rw [hpowcast]

theorem norm_scaledDerivP_le (r t : ℕ) (x : ℝ) :
    ‖scaledDerivP r t x‖ ≤ (1 / 2 ^ 10 : ℝ) ^ r := by
  apply normalizedDerivative_bound (rudinShapiroP t) t r x
  · rw [natDegree_rudinShapiroP]
    exact Nat.sub_le _ _
  · intro z hz
    exact norm_eval_rudinShapiroP_le t hz

theorem norm_scaledDerivQ_le (r t : ℕ) (x : ℝ) :
    ‖scaledDerivQ r t x‖ ≤ (1 / 2 ^ 10 : ℝ) ^ r := by
  apply normalizedDerivative_bound (rudinShapiroQ t) t r x
  · rw [natDegree_rudinShapiroQ]
    exact Nat.sub_le _ _
  · intro z hz
    exact norm_eval_rudinShapiroQ_le t hz

theorem evenCosine_eq_normalizedH (t : ℕ) (θ : ℝ) :
    evenCosine t θ =
      sqrt (2 ^ (t + 1) : ℝ) * (normalizedH t (2 * evenT t * θ)).re := by
  have hTnat : 0 < evenT t := by simp [evenT]
  have hT : (evenT t : ℝ) ≠ 0 := by exact_mod_cast hTnat.ne'
  have hs : sqrt (2 ^ (t + 1) : ℝ) ≠ 0 := by positivity
  have hdiv : (2 * (evenT t : ℝ) * θ) / evenT t = 2 * θ := by
    field_simp [hT]
  have hphase₁ : unitPoint (2 * (evenT t : ℝ) * θ) =
      unitPoint (2 * θ) ^ evenT t := by
    simp only [unitPoint, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hphase₂ : unitPoint (2 * (2 * (evenT t : ℝ) * θ)) =
      unitPoint (2 * θ) ^ (2 * evenT t) := by
    simp only [unitPoint, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [evenCosine_eq]
  simp only [normalizedH, scaledDerivP, scaledDerivQ, pow_zero,
    one_mul, mul_one, Function.iterate_zero_apply, hdiv, hphase₁, hphase₂, rsNormalization]
  rw [show
    unitPoint (2 * θ) ^ evenT t *
          ((((sqrt (2 ^ (t + 1) : ℝ))⁻¹ : ℝ) : ℂ) *
            (rudinShapiroP t).eval (unitPoint (2 * θ))) +
      unitPoint (2 * θ) ^ (2 * evenT t) *
          ((((sqrt (2 ^ (t + 1) : ℝ))⁻¹ : ℝ) : ℂ) *
            (rudinShapiroQ t).eval (unitPoint (2 * θ))) =
      (((sqrt (2 ^ (t + 1) : ℝ))⁻¹ : ℝ) : ℂ) *
        (unitPoint (2 * θ) ^ evenT t *
            (rudinShapiroP t).eval (unitPoint (2 * θ)) +
          unitPoint (2 * θ) ^ (2 * evenT t) *
            (rudinShapiroQ t).eval (unitPoint (2 * θ))) by ring]
  simp only [mul_re, Complex.inv_re, ofReal_re, ofReal_im,
    Complex.normSq_ofReal, zero_mul, sub_zero]
  field_simp

theorem cosineBlock_coeff_im_eq_zero {t k : ℕ}
    (hk : k ∈ (cosineBlock t).support) :
    ((cosineBlock t).coeff k).im = 0 := by
  rw [support_cosineBlock] at hk
  rw [mem_evenCPrime] at hk
  rcases hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [coeff_cosineBlock_first t j hj]
    rcases coeff_rudinShapiroP_eq_one_or_neg_one hj with h | h <;> simp [h]
  · rw [coeff_cosineBlock_second t j hj]
    rcases coeff_rudinShapiroQ_eq_one_or_neg_one hj with h | h <;> simp [h]

theorem evenCosine_eq_sum_cos (t : ℕ) (θ : ℝ) :
    evenCosine t θ =
      ∑ k ∈ (cosineBlock t).support,
        ((cosineBlock t).coeff k).re * cos (k * (2 * θ)) := by
  classical
  rw [evenCosine, eval_eq_sum, sum_def]
  change reLm
      (∑ k ∈ (cosineBlock t).support,
        (cosineBlock t).coeff k * unitPoint (2 * θ) ^ k) = _
  rw [map_sum]
  apply sum_congr rfl
  intro k hk
  have hre : (unitPoint (2 * θ) ^ k).re = cos (k * (2 * θ)) := by
    have h := congrArg re (unitPoint_pow (2 * θ) k)
    simpa only [add_re, ofReal_re, mul_re,
      ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, mul_one, add_zero] using h
  change ((cosineBlock t).coeff k * unitPoint (2 * θ) ^ k).re = _
  rw [mul_re, cosineBlock_coeff_im_eq_zero hk, zero_mul, sub_zero, hre]

@[simp] theorem evenCosine_neg (t : ℕ) (θ : ℝ) :
    evenCosine t (-θ) = evenCosine t θ := by
  classical
  rw [evenCosine_eq_sum_cos, evenCosine_eq_sum_cos]
  apply sum_congr rfl
  intro k hk
  congr 1
  rw [show (k : ℝ) * (2 * -θ) = -((k : ℝ) * (2 * θ)) by ring,
    cos_neg]

@[simp] theorem evenCosine_pi_sub (t : ℕ) (θ : ℝ) :
    evenCosine t (π - θ) = evenCosine t θ := by
  classical
  rw [evenCosine_eq_sum_cos, evenCosine_eq_sum_cos]
  apply sum_congr rfl
  intro k hk
  congr 1
  rw [show (k : ℝ) * (2 * (π - θ)) =
      (k : ℝ) * (2 * π) - (k : ℝ) * (2 * θ) by ring,
    Real.cos_nat_mul_two_pi_sub]

@[simp] theorem evenCosine_sub_pi (t : ℕ) (θ : ℝ) :
    evenCosine t (θ - π) = evenCosine t θ := by
  rw [show θ - π = -(π - θ) by ring, evenCosine_neg,
    evenCosine_pi_sub]

def HasGoodCellInEverySeven (f : ℝ → ℝ) (eta : ℝ) : Prop :=
  ∀ a : ℝ, ∃ j : ℕ, j < 7 ∧
    ∀ x ∈ Icc (a + (j : ℝ) * eta) (a + ((j : ℝ) + 1) * eta),
    eta ^ 3 / 128 ≤ |f x|

theorem hasGoodCellInEverySeven_of_derivative_bounds
    (f : ℝ → ℝ) (eta : ℝ)
    (heta : 0 < eta) (hetaSmall : eta < (1 : ℝ) / 2048)
    (hf : ContDiff ℝ 4 f)
    (hlarge : ∀ x, ∃ k : Fin 4, 1 / 4 ≤ |iteratedDeriv k f x|)
    (hderiv : ∀ r ≤ 4, ∀ x, |iteratedDeriv r f x| ≤ 18) :
    HasGoodCellInEverySeven f eta := by
  intro a
  by_contra hnone
  push Not at hnone
  have hsample (j : Fin 7) :
      ∃ x ∈ Icc (a + (j : ℕ) * eta) (a + ((j : ℕ) + 1) * eta),
        |f x| < eta ^ 3 / 128 := by
    exact hnone (j : ℕ) j.isLt
  let sample : Fin 7 → ℝ := fun j ↦ Classical.choose (hsample j)
  have sample_mem (j : Fin 7) :
      sample j ∈ Icc (a + (j : ℕ) * eta) (a + ((j : ℕ) + 1) * eta) :=
    (Classical.choose_spec (hsample j)).1
  have sample_small (j : Fin 7) : |f (sample j)| < eta ^ 3 / 128 :=
    (Classical.choose_spec (hsample j)).2
  obtain ⟨k, hklarge⟩ := hlarge (sample 0)
  by_cases hk0 : (k : ℕ) = 0
  · have hsmall := sample_small (0 : Fin 7)
    simp only [hk0, iteratedDeriv_zero] at hklarge
    have hetaOne : eta < 1 := lt_trans hetaSmall (by norm_num)
    have hetaCube : eta ^ 3 < 1 := pow_lt_one₀ heta.le hetaOne (by norm_num)
    norm_num at hsmall hklarge
    nlinarith
  · have hk₁ : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.mpr hk0
    have hk₃ : (k : ℕ) ≤ 3 := by omega
    let node : Fin ((k : ℕ) + 1) → ℝ := fun i ↦
      sample ⟨2 * (i : ℕ), by omega⟩
    have hnode_mem (i : Fin ((k : ℕ) + 1)) :
        node i ∈ Icc (a + (2 * (i : ℕ)) * eta)
          (a + (2 * (i : ℕ) + 1) * eta) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (sample_mem ⟨2 * (i : ℕ), by omega⟩)
    have hnode_mono : StrictMono node := by
      intro i j hij
      have hi := hnode_mem i
      have hj := hnode_mem j
      have hijNat : (i : ℕ) < (j : ℕ) := by exact_mod_cast hij
      dsimp only [node]
      have hgap : a + (2 * (i : ℕ) + 1) * eta <
          a + (2 * (j : ℕ)) * eta := by
        have : (2 * (i : ℕ) + 1 : ℝ) < 2 * (j : ℕ) := by exact_mod_cast (by omega)
        nlinarith
      exact hi.2.trans_lt (hgap.trans_le hj.1)
    have hnode_sep : ∀ i j, i ≠ j → eta ≤ |node i - node j| := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hijlt | hjilt
      · have hi := hnode_mem i
        have hj := hnode_mem j
        have hijNat : (i : ℕ) < (j : ℕ) := by exact_mod_cast hijlt
        rw [abs_of_nonpos (sub_nonpos.mpr (hnode_mono hijlt).le)]
        dsimp only [node] at hi hj ⊢
        have hgap : a + (2 * (i : ℕ) + 1) * eta + eta ≤
            a + (2 * (j : ℕ)) * eta := by
          have : (2 * (i : ℕ) + 2 : ℝ) ≤ 2 * (j : ℕ) := by exact_mod_cast (by omega)
          nlinarith
        linarith [hi.2, hj.1]
      · have hi := hnode_mem i
        have hj := hnode_mem j
        have hjiNat : (j : ℕ) < (i : ℕ) := by exact_mod_cast hjilt
        rw [abs_of_nonneg (sub_nonneg.mpr (hnode_mono hjilt).le)]
        dsimp only [node] at hi hj ⊢
        have hgap : a + (2 * (j : ℕ) + 1) * eta + eta ≤
            a + (2 * (i : ℕ)) * eta := by
          have : (2 * (j : ℕ) + 2 : ℝ) ≤ 2 * (i : ℕ) := by exact_mod_cast (by omega)
          nlinarith
        linarith [hj.2, hi.1]
    have hnode_dist (i : Fin ((k : ℕ) + 1)) :
        |node i - sample 0| ≤ 7 * eta := by
      have hi := hnode_mem i
      have h0 := sample_mem (0 : Fin 7)
      have hleft : sample 0 ≤ node i := by
        by_cases hi0 : (i : ℕ) = 0
        · apply le_of_eq
          have hieq : i = 0 := Fin.ext hi0
          subst i
          apply congrArg sample
          exact Fin.ext rfl
        · have hiPos : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr hi0
          have hgap : a + eta ≤ a + (2 * (i : ℕ)) * eta := by
            have : (1 : ℝ) ≤ 2 * (i : ℕ) := by exact_mod_cast (by omega)
            nlinarith
          norm_num at h0
          exact h0.2.trans (hgap.trans hi.1)
      rw [abs_of_nonneg (sub_nonneg.mpr hleft)]
      have hik : (i : ℕ) ≤ (k : ℕ) := Nat.le_of_lt_succ i.isLt
      have hupper : node i ≤ a + 7 * eta := by
        calc
          node i ≤ a + (2 * (i : ℕ) + 1) * eta := hi.2
          _ ≤ a + 7 * eta := by
            have : (2 * (i : ℕ) + 1 : ℝ) ≤ 7 := by exact_mod_cast (by omega)
            nlinarith
      norm_num at h0
      linarith [h0.1]
    have hnode_value (i : Fin ((k : ℕ) + 1)) :
        |f (node i)| ≤ eta ^ 3 / 128 := by
      have hiLe : (i : ℕ) ≤ (k : ℕ) := Nat.le_of_lt_succ i.isLt
      have hkLt : (k : ℕ) < 4 := k.isLt
      have hidx : 2 * (i : ℕ) < 7 := by omega
      exact (sample_small ⟨2 * (i : ℕ), hidx⟩).le
    have hk4 : (k : ℕ) + 1 ≤ 4 := by omega
    have hquarter := Interpolation.howell_lt_quarter_of_nodes
      (k : ℕ) hk₁ hk₃ f node (sample 0) eta
      (hf.of_le (by exact_mod_cast hk4)) hnode_mono heta hetaSmall hnode_sep hnode_dist
      hnode_value
      (fun x ↦ hderiv ((k : ℕ) + 1) hk4 x)
    linarith

def BadCell (n t : ℕ) (γ : ℝ) (i : ℕ) : Prop :=
  ∃ θ ∈ gridCell n i,
    |evenCosine t θ| < threshold n γ

noncomputable instance instDecidablePredBadCell (n t : ℕ) (γ : ℝ) :
    DecidablePred (BadCell n t γ) := Classical.decPred _

noncomputable def dangerousRuns (n t : ℕ) (γ : ℝ) : Finset (ℕ × ℕ) :=
  @maximalBadRuns (2 * n) (BadCell n t γ)
    (Classical.decPred _)

@[simp] theorem mem_dangerousRuns {n t : ℕ} {γ : ℝ} {a b : ℕ} :
    (a, b) ∈ dangerousRuns n t γ ↔
      IsMaximalBadRun (2 * n) (BadCell n t γ) a b := by
  classical
  exact mem_maximalBadRuns

def runEndpoints (n : ℕ) (I : ℕ × ℕ) : RealInterval :=
  (gridPoint n I.1,
    gridPoint n (I.2 + 1))

noncomputable def firstQuadrantRuns (n t : ℕ) (γ : ℝ) : Finset (ℕ × ℕ) :=
  (dangerousRuns n t γ).filter fun I ↦ 2 * (I.2 + 1) ≤ n

noncomputable def firstQuadrantIntervals (n t : ℕ) (γ : ℝ) :
    Finset RealInterval :=
  (firstQuadrantRuns n t γ).image (runEndpoints n)

@[simp] theorem mem_firstQuadrantRuns {n t : ℕ} {γ : ℝ} {I : ℕ × ℕ} :
    I ∈ firstQuadrantRuns n t γ ↔
      I ∈ dangerousRuns n t γ ∧ 2 * (I.2 + 1) ≤ n := by
  classical
  simp [firstQuadrantRuns]

theorem runEndpoints_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (runEndpoints n) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [runEndpoints, Prod.mk.injEq] at h
  have hstrict := gridPoint_strictMono hn
  have hac : a = c := hstrict.injective h.1
  have hbd : b + 1 = d + 1 := hstrict.injective h.2
  simp only [Prod.mk.injEq]
  exact ⟨hac, Nat.succ.inj hbd⟩

theorem card_firstQuadrantIntervals {n t : ℕ} {γ : ℝ} (hn : 0 < n) :
    (firstQuadrantIntervals n t γ).card =
      (firstQuadrantRuns n t γ).card := by
  classical
  exact Finset.card_image_of_injective _ (runEndpoints_injective hn)

def SevenCellProperty (n t : ℕ) (γ : ℝ) : Prop :=
  ∀ a, a + 7 ≤ 2 * n →
    ∃ j < 7, ¬BadCell n t γ (a + j)

theorem sevenCellProperty_of_normalized_good
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ)
    (hgood : HasGoodCellInEverySeven (fun x ↦ (normalizedH t x).re)
      (2 * (evenT t : ℝ) * π / n)) :
    SevenCellProperty n t γ := by
  intro a ha
  let eta : ℝ := 2 * (evenT t : ℝ) * π / n
  obtain ⟨j, hj, hcell⟩ := hgood (a * eta)
  refine ⟨j, hj, ?_⟩
  rintro ⟨θ, hθ, hsmall⟩
  let x : ℝ := 2 * evenT t * θ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hparam.n_pos
  have hT : (0 : ℝ) < evenT t := by
    exact_mod_cast (show 0 < evenT t by simp [evenT])
  have hx : x ∈ Icc (a * eta + (j : ℝ) * eta)
      (a * eta + ((j : ℝ) + 1) * eta) := by
    rcases hθ with ⟨hθL, hθR⟩
    simp only [gridCell, gridPoint] at hθL hθR
    dsimp [x, eta]
    constructor <;> push_cast at * <;>
      (field_simp [ne_of_gt hnR] at hθL hθR ⊢ <;> nlinarith [pi_pos])
  have hnorm : eta ^ 3 / 128 ≤ |(normalizedH t x).re| := by
    simpa [eta] using hcell x hx
  have hsqrt : 0 ≤ sqrt (2 ^ (t + 1) : ℝ) := sqrt_nonneg _
  have hlower : threshold n γ ≤
      sqrt (2 ^ (t + 1) : ℝ) * |(normalizedH t x).re| := by
    calc
      threshold n γ ≤
          sqrt (2 ^ (t + 1) : ℝ) * eta ^ 3 / 128 := by
        simpa [eta] using hparam.threshold_le_normalized_good
      _ ≤ sqrt (2 ^ (t + 1) : ℝ) * |(normalizedH t x).re| := by
        have := mul_le_mul_of_nonneg_left hnorm hsqrt
        nlinarith
  have heq : |evenCosine t θ| =
      sqrt (2 ^ (t + 1) : ℝ) * |(normalizedH t x).re| := by
    rw [evenCosine_eq_normalizedH]
    dsimp [x]
    rw [abs_mul, abs_of_nonneg hsqrt]
  rw [← heq] at hlower
  exact (not_lt_of_ge hlower) hsmall

theorem dangerousRun_length_le_six {n t : ℕ} {γ : ℝ}
    (hseven : SevenCellProperty n t γ) {a b : ℕ}
    (hab : (a, b) ∈ dangerousRuns n t γ) :
    b + 1 - a ≤ 6 := by
  classical
  rw [mem_dangerousRuns] at hab
  by_contra hlong
  have hab7 : a + 7 ≤ b + 1 := by omega
  have hbN : b < 2 * n := hab.2.1
  have ha7N : a + 7 ≤ 2 * n := by omega
  obtain ⟨j, hj, hgood⟩ := hseven a ha7N
  apply hgood
  exact hab.2.2.1 (a + j) (Finset.mem_range.mpr (by omega)) (by omega) (by omega)

theorem dangerousRun_width_le {n t : ℕ} {γ : ℝ}
    (hn : 0 < n) (hseven : SevenCellProperty n t γ) {I : ℕ × ℕ}
    (hI : I ∈ dangerousRuns n t γ) :
    gridPoint n (I.2 + 1) -
        gridPoint n I.1 ≤ 6 * π / n := by
  rcases I with ⟨a, b⟩
  have hlen := dangerousRun_length_le_six hseven hI
  simp only [gridPoint]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hba : a ≤ b + 1 := by
    rw [mem_dangerousRuns] at hI
    exact hI.1.trans (Nat.le_succ b)
  have hcast : ((b + 1 - a : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hlen
  rw [Nat.cast_sub hba] at hcast
  rw [← sub_div]
  apply (div_le_div_iff_of_pos_right hnR).2
  nlinarith [pi_pos]

theorem dangerousRuns_separated {n t : ℕ} {γ : ℝ} {a b c d : ℕ}
    (h₁ : (a, b) ∈ dangerousRuns n t γ)
    (h₂ : (c, d) ∈ dangerousRuns n t γ)
    (hbc : b < c) : b + 2 ≤ c := by
  classical
  rw [mem_dangerousRuns] at h₁ h₂
  by_contra h
  have hc : c = b + 1 := by omega
  have hcN : c < 2 * n := h₂.1.trans_lt h₂.2.1
  have hbadc := h₂.2.2.1 c (Finset.mem_range.mpr hcN) le_rfl h₂.1
  rcases h₁.2.2.2.2 with hright | hgood
  · rw [hc, hright] at hcN
    omega
  · exact hgood (by simpa [hc] using hbadc)

structure GeometricCertificate (n t : ℕ) (γ : ℝ) : Prop where
  separated : Set.Pairwise
    (↑(firstQuadrantIntervals n t γ) :
      Set RealInterval)
    (fun I J ↦ ∀ x ∈ Icc I.1 I.2, ∀ y ∈ Icc J.1 J.2,
      π / n ≤ |x - y|)
  away_from_axes : ∀ I ∈ firstQuadrantIntervals n t γ,
    100 * π / n ≤ I.1 ∧
      I.2 ≤ π / 2 - 100 * π / n

def suitableIntervalFamilyOfDangerousRuns
    {n t : ℕ} {γ : ℝ} (hn : 0 < n)
    (hseven : SevenCellProperty n t γ)
    (hgeom : GeometricCertificate n t γ) :
    IntervalFamily n where
  base := firstQuadrantIntervals n t γ
  ordered := by
    intro I hI
    classical
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hI
    rw [mem_firstQuadrantRuns] at hJ
    rcases J with ⟨a, b⟩
    simp only [runEndpoints]
    apply gridPoint_mono hn
    rw [mem_dangerousRuns] at hJ
    exact Nat.le_succ_of_le hJ.1.1
  nondegenerate := by
    intro I hI
    classical
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hI
    rw [mem_firstQuadrantRuns] at hJ
    rcases J with ⟨a, b⟩
    simp only [runEndpoints]
    apply gridPoint_strictMono hn
    rw [mem_dangerousRuns] at hJ
    exact Nat.lt_succ_of_le hJ.1.1
  in_first_quadrant := by
    intro I hI
    classical
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hI
    rw [mem_firstQuadrantRuns] at hJ
    rcases J with ⟨a, b⟩
    simp only [runEndpoints]
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) pi_pos.le)
        (Nat.cast_nonneg _)
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hidx : (2 * (b + 1) : ℝ) ≤ n := by exact_mod_cast hJ.2
      simp only [gridPoint]
      norm_num [Nat.cast_add]
      apply (div_le_iff₀ hnR).2
      have hmul := mul_le_mul_of_nonneg_right hidx pi_pos.le
      norm_num [Nat.cast_add] at hmul
      nlinarith
  grid_endpoints := by
    intro I hI
    classical
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hI
    rcases J with ⟨a, b⟩
    exact ⟨a, b + 1, by simp [runEndpoints, gridPoint],
      by simp [runEndpoints, gridPoint]⟩
  short := by
    intro I hI
    classical
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hI
    rw [mem_firstQuadrantRuns] at hJ
    simpa only [runEndpoints] using dangerousRun_width_le hn hseven hJ.1
  separated := hgeom.separated
  away_from_axes := hgeom.away_from_axes

def InBaseFamily {n : ℕ} (F : IntervalFamily n)
    (θ : ℝ) : Prop :=
  ∃ I ∈ F.base, InInterval I θ

theorem lower_on_fundamental_of_lower_off_base
    {n t : ℕ} {γ : ℝ} (F : IntervalFamily n)
    (hfirst : ∀ θ ∈ Icc 0 (π / 2),
      ¬InBaseFamily F θ →
        threshold n γ ≤ |evenCosine t θ|) :
    ∀ θ ∈ Icc (-π / 2) (3 * π / 2),
      ¬IsDangerous F θ →
        threshold n γ ≤ |evenCosine t θ| := by
  intro θ hθ hout
  rcases hθ with ⟨hθLower, hθUpper⟩
  by_cases h0 : θ ≤ 0
  · have hphi : -θ ∈ Icc 0 (π / 2) := by
      constructor <;> linarith
    have hbase : ¬InBaseFamily F (-θ) := by
      rintro ⟨I, hI, hmem⟩
      exact hout ⟨I, hI, Or.inr (Or.inl hmem)⟩
    simpa using hfirst (-θ) hphi hbase
  · have hθ0 : 0 ≤ θ := le_of_not_ge h0
    by_cases hhalf : θ ≤ π / 2
    · exact hfirst θ ⟨hθ0, hhalf⟩ fun hbase ↦ by
        rcases hbase with ⟨I, hI, hmem⟩
        exact hout ⟨I, hI, Or.inl hmem⟩
    · have hhalf' : π / 2 ≤ θ := le_of_not_ge hhalf
      by_cases hpi : θ ≤ π
      · have hphi : π - θ ∈ Icc 0 (π / 2) := by
          constructor <;> linarith
        have hbase : ¬InBaseFamily F (π - θ) := by
          rintro ⟨I, hI, hmem⟩
          exact hout ⟨I, hI, Or.inr (Or.inr (Or.inl hmem))⟩
        simpa using hfirst (π - θ) hphi hbase
      · have hpi' : π ≤ θ := le_of_not_ge hpi
        have hphi : θ - π ∈ Icc 0 (π / 2) := by
          constructor <;> linarith
        have hbase : ¬InBaseFamily F (θ - π) := by
          rintro ⟨I, hI, hmem⟩
          exact hout ⟨I, hI, Or.inr (Or.inr (Or.inr hmem))⟩
        simpa using hfirst (θ - π) hphi hbase

theorem suitableFamily_base_card
    {n t : ℕ} {γ : ℝ} (hn : 0 < n)
    (hseven : SevenCellProperty n t γ)
    (hgeom : GeometricCertificate n t γ) :
    (suitableIntervalFamilyOfDangerousRuns hn hseven hgeom).base.card =
      (firstQuadrantRuns n t γ).card :=
  card_firstQuadrantIntervals hn

end

end CosineConstruction

end

section

namespace CosineConstruction


noncomputable section

private theorem hasDerivAt_unitPoint (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ unitPoint (c * y))
      ((c : ℂ) * Complex.I * unitPoint (c * x)) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ ((c : ℂ) * Complex.I) * (y : ℂ))
      ((c : ℂ) * Complex.I) x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).const_mul
      ((c : ℂ) * Complex.I)
  simpa only [unitPoint, Complex.ofReal_mul, mul_assoc, mul_comm, mul_left_comm] using
    hinner.cexp

private theorem hasDerivAt_scaledDerivP (r t : ℕ) (x : ℝ) :
    HasDerivAt (scaledDerivP r t)
      (scaledDerivP (r + 1) t x) x := by
  have hTnat : 0 < evenT t := by simp [evenT]
  have hT : (evenT t : ℝ) ≠ 0 := by exact_mod_cast hTnat.ne'
  let p : Polynomial ℂ :=
    (eulerDerivative^[r]) (rudinShapiroP t)
  have hunit : HasDerivAt (fun y : ℝ ↦ unitPoint (y / evenT t))
      ((Complex.I / (evenT t : ℝ)) * unitPoint (x / evenT t)) x := by
    convert hasDerivAt_unitPoint (1 / evenT t) x using 1
    · funext y
      congr 1
      field_simp
    · push_cast
      field_simp
  have hpoly := (p.hasDerivAt (unitPoint (x / evenT t))).comp x hunit
  let C : ℂ := (rsNormalization t : ℂ) * (Complex.I / (evenT t : ℝ)) ^ r
  have hfun : scaledDerivP r t =
      fun y ↦ C * p.eval (unitPoint (y / evenT t)) := by
    funext y
    rfl
  rw [hfun]
  have hnext : scaledDerivP (r + 1) t x =
      C * (p.derivative.eval (unitPoint (x / evenT t)) *
        ((Complex.I / (evenT t : ℝ)) * unitPoint (x / evenT t))) := by
    unfold scaledDerivP
    rw [Function.iterate_succ_apply', eval_eulerDerivative,
      pow_succ]
    dsimp only [C, p]
    ring
  rw [hnext]
  exact hpoly.const_mul C

private theorem hasDerivAt_scaledDerivQ (r t : ℕ) (x : ℝ) :
    HasDerivAt (scaledDerivQ r t)
      (scaledDerivQ (r + 1) t x) x := by
  have hTnat : 0 < evenT t := by simp [evenT]
  have hT : (evenT t : ℝ) ≠ 0 := by exact_mod_cast hTnat.ne'
  let p : Polynomial ℂ :=
    (eulerDerivative^[r]) (rudinShapiroQ t)
  have hunit : HasDerivAt (fun y : ℝ ↦ unitPoint (y / evenT t))
      ((Complex.I / (evenT t : ℝ)) * unitPoint (x / evenT t)) x := by
    convert hasDerivAt_unitPoint (1 / evenT t) x using 1
    · funext y
      congr 1
      field_simp
    · push_cast
      field_simp
  have hpoly := (p.hasDerivAt (unitPoint (x / evenT t))).comp x hunit
  let C : ℂ := (rsNormalization t : ℂ) * (Complex.I / (evenT t : ℝ)) ^ r
  have hfun : scaledDerivQ r t =
      fun y ↦ C * p.eval (unitPoint (y / evenT t)) := by
    funext y
    rfl
  rw [hfun]
  have hnext : scaledDerivQ (r + 1) t x =
      C * (p.derivative.eval (unitPoint (x / evenT t)) *
        ((Complex.I / (evenT t : ℝ)) * unitPoint (x / evenT t))) := by
    unfold scaledDerivQ
    rw [Function.iterate_succ_apply', eval_eulerDerivative,
      pow_succ]
    dsimp only [C, p]
    ring
  rw [hnext]
  exact hpoly.const_mul C

private theorem contDiff_unitPoint_mul (c : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ unitPoint (c * x)) := by
  have hr : ContDiff ℝ ⊤ (fun x : ℝ ↦ c * x) := contDiff_const.mul contDiff_id
  have hc : ContDiff ℝ ⊤ (fun x : ℝ ↦ ((c * x : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp hr
  unfold unitPoint
  exact (hc.mul contDiff_const).cexp

theorem contDiff_scaledDerivP (r t : ℕ) :
    ContDiff ℝ ⊤ (scaledDerivP r t) := by
  let p := (eulerDerivative^[r]) (rudinShapiroP t)
  have hp : ContDiff ℝ ⊤ (fun z : ℂ ↦ p.eval z) :=
    p.differentiable.contDiff.restrict_scalars ℝ
  have hu : ContDiff ℝ ⊤ (fun x : ℝ ↦ unitPoint (x / evenT t)) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      contDiff_unitPoint_mul ((evenT t : ℝ)⁻¹)
  unfold scaledDerivP
  exact contDiff_const.mul (hp.comp hu)

theorem contDiff_scaledDerivQ (r t : ℕ) :
    ContDiff ℝ ⊤ (scaledDerivQ r t) := by
  let p := (eulerDerivative^[r]) (rudinShapiroQ t)
  have hp : ContDiff ℝ ⊤ (fun z : ℂ ↦ p.eval z) :=
    p.differentiable.contDiff.restrict_scalars ℝ
  have hu : ContDiff ℝ ⊤ (fun x : ℝ ↦ unitPoint (x / evenT t)) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      contDiff_unitPoint_mul ((evenT t : ℝ)⁻¹)
  unfold scaledDerivQ
  exact contDiff_const.mul (hp.comp hu)

theorem iteratedDeriv_scaledDerivP (q r t : ℕ) :
    iteratedDeriv q (scaledDerivP r t) =
      scaledDerivP (r + q) t := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      simpa [Nat.add_assoc] using (hasDerivAt_scaledDerivP (r + q) t x).deriv

theorem iteratedDeriv_scaledDerivQ (q r t : ℕ) :
    iteratedDeriv q (scaledDerivQ r t) =
      scaledDerivQ (r + q) t := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      simpa [Nat.add_assoc] using (hasDerivAt_scaledDerivQ (r + q) t x).deriv

private theorem iteratedDeriv_unitPoint_mul (q : ℕ) (c : ℝ) :
    iteratedDeriv q (fun x : ℝ ↦ unitPoint (c * x)) =
      fun x ↦ ((c : ℂ) * Complex.I) ^ q * unitPoint (c * x) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      simpa only [pow_succ, mul_assoc] using
        (hasDerivAt_unitPoint c x).const_mul (((c : ℂ) * Complex.I) ^ q) |>.deriv

def normalizedHDerivative (r t : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℂ) *
        (Complex.I ^ i * unitPoint x) * scaledDerivP (r - i) t x +
    ∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℂ) *
        (((2 : ℂ) * Complex.I) ^ i * unitPoint (2 * x)) *
          scaledDerivQ (r - i) t x

theorem contDiff_normalizedH (t : ℕ) :
    ContDiff ℝ ⊤ (normalizedH t) := by
  unfold normalizedH
  simpa only [one_mul] using
    (((contDiff_unitPoint_mul 1).mul (contDiff_scaledDerivP 0 t)).add
      ((contDiff_unitPoint_mul 2).mul (contDiff_scaledDerivQ 0 t)))

theorem iteratedDeriv_normalizedH (r t : ℕ) (x : ℝ) :
    iteratedDeriv r (normalizedH t) x = normalizedHDerivative r t x := by
  have hu1 : ContDiff ℝ ⊤ (fun y : ℝ ↦ unitPoint y) := by
    simpa only [one_mul] using contDiff_unitPoint_mul 1
  have hu2 : ContDiff ℝ ⊤ (fun y : ℝ ↦ unitPoint (2 * y)) :=
    contDiff_unitPoint_mul 2
  have hp := contDiff_scaledDerivP 0 t
  have hq := contDiff_scaledDerivQ 0 t
  have hdu1 (i : ℕ) : iteratedDeriv i (fun y : ℝ ↦ unitPoint y) x =
      Complex.I ^ i * unitPoint x := by
    have h := congrFun (iteratedDeriv_unitPoint_mul i 1) x
    norm_num at h
    exact h
  unfold normalizedH normalizedHDerivative
  change iteratedDeriv r
      ((fun y ↦ unitPoint y * scaledDerivP 0 t y) +
        fun y ↦ unitPoint (2 * y) * scaledDerivQ 0 t y) x = _
  rw [iteratedDeriv_add
    ((hu1.mul hp).contDiffAt.of_le (by simp))
    ((hu2.mul hq).contDiffAt.of_le (by simp))]
  congr 1
  · change iteratedDeriv r
        ((fun y ↦ unitPoint y) * scaledDerivP 0 t) x = _
    rw [iteratedDeriv_mul
      (hu1.contDiffAt.of_le (by simp))
      (hp.contDiffAt.of_le (by simp))]
    simp_rw [hdu1,
      congrFun (iteratedDeriv_scaledDerivP _ _ _) x]
    simp only [Nat.zero_add]
  · change iteratedDeriv r
        ((fun y ↦ unitPoint (2 * y)) * scaledDerivQ 0 t) x = _
    rw [iteratedDeriv_mul
      (hu2.contDiffAt.of_le (by simp))
      (hq.contDiffAt.of_le (by simp))]
    simp_rw [congrFun (iteratedDeriv_unitPoint_mul _ 2) x,
      congrFun (iteratedDeriv_scaledDerivQ _ _ _) x]
    norm_num

theorem contDiff_normalizedH_re (t : ℕ) :
    ContDiff ℝ ⊤ (fun x ↦ (normalizedH t x).re) :=
  reCLM.contDiff.comp (contDiff_normalizedH t)

private theorem hasDerivAt_re_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y).re) f'.re x := by
  have hc : HasDerivAt (fun _ : ℝ ↦ reCLM) 0 x := hasDerivAt_const x _
  simpa using hc.clm_apply hf

theorem iteratedDeriv_normalizedH_re (r t : ℕ) :
    iteratedDeriv r (fun x ↦ (normalizedH t x).re) =
      fun x ↦ (iteratedDeriv r (normalizedH t) x).re := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      funext x
      have hd : DifferentiableAt ℝ (iteratedDeriv r (normalizedH t)) x :=
        ((contDiff_normalizedH t).differentiable_iteratedDeriv r (by simp)) x
      exact (hasDerivAt_re_of_hasDerivAt hd.hasDerivAt).deriv

theorem iteratedDeriv_normalizedH_re_eq (r t : ℕ) (x : ℝ) :
    iteratedDeriv r (fun y ↦ (normalizedH t y).re) x =
      (normalizedHDerivative r t x).re := by
  rw [congrFun (iteratedDeriv_normalizedH_re r t) x,
    iteratedDeriv_normalizedH]

private theorem norm_normalizedHDerivative_le_sum (r t : ℕ) (x : ℝ) :
    ‖normalizedHDerivative r t x‖ ≤
      ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * (1 / 2 ^ 10 : ℝ) ^ (r - i) +
        ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * 2 ^ i * (1 / 2 ^ 10 : ℝ) ^ (r - i) := by
  unfold normalizedHDerivative
  calc
    ‖∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℂ) * (Complex.I ^ i * unitPoint x) *
              scaledDerivP (r - i) t x +
        ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℂ) * (((2 : ℂ) * Complex.I) ^ i * unitPoint (2 * x)) *
              scaledDerivQ (r - i) t x‖ ≤
        ‖∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℂ) * (Complex.I ^ i * unitPoint x) *
              scaledDerivP (r - i) t x‖ +
        ‖∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℂ) * (((2 : ℂ) * Complex.I) ^ i * unitPoint (2 * x)) *
              scaledDerivQ (r - i) t x‖ := norm_add_le _ _
    _ ≤
        ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * (1 / 2 ^ 10 : ℝ) ^ (r - i) +
        ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * 2 ^ i * (1 / 2 ^ 10 : ℝ) ^ (r - i) := by
      apply add_le_add
      · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        simp only [norm_mul, norm_pow, norm_I, one_pow,
          norm_unitPoint, mul_one, norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (norm_scaledDerivP_le (r - i) t x) (by positivity)
      · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        simp only [norm_mul, norm_pow, norm_I, norm_unitPoint, mul_one,
          norm_natCast]
        rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left
          (norm_scaledDerivQ_le (r - i) t x)
          (mul_nonneg (by positivity) (by positivity))

theorem norm_normalizedHDerivative_le_eighteen {r : ℕ} (hr : r ≤ 4)
    (t : ℕ) (x : ℝ) :
    ‖normalizedHDerivative r t x‖ ≤ 18 := by
  refine (norm_normalizedHDerivative_le_sum r t x).trans ?_
  interval_cases r <;> norm_num [sum_range_succ, Nat.choose]

theorem abs_iteratedDeriv_normalizedH_re_le_eighteen (r : ℕ) (hr : r ≤ 4)
    (t : ℕ) (x : ℝ) :
    |iteratedDeriv r (fun y ↦ (normalizedH t y).re) x| ≤ 18 := by
  rw [iteratedDeriv_normalizedH_re_eq]
  exact (abs_re_le_norm _).trans
    (norm_normalizedHDerivative_le_eighteen hr t x)

private def normalizedHDerivativeError (r t : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ Finset.range r,
      (r.choose i : ℂ) *
        (Complex.I ^ i * unitPoint x) * scaledDerivP (r - i) t x +
    ∑ i ∈ Finset.range r,
      (r.choose i : ℂ) *
        (((2 : ℂ) * Complex.I) ^ i * unitPoint (2 * x)) *
          scaledDerivQ (r - i) t x

private theorem normalizedHDerivative_sub_leading (r t : ℕ) (x : ℝ) :
    normalizedHDerivative r t x -
        CosineAlgebra.leadingDerivative r
          (unitPoint x * scaledDerivP 0 t x)
          (unitPoint (2 * x) * scaledDerivQ 0 t x) =
      normalizedHDerivativeError r t x := by
  unfold normalizedHDerivative normalizedHDerivativeError
    CosineAlgebra.leadingDerivative
  rw [sum_range_succ, sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
  ring

private theorem norm_normalizedHDerivativeError_le_sum (r t : ℕ) (x : ℝ) :
    ‖normalizedHDerivativeError r t x‖ ≤
      ∑ i ∈ Finset.range r,
          (r.choose i : ℝ) * (1 / 2 ^ 10 : ℝ) ^ (r - i) +
        ∑ i ∈ Finset.range r,
          (r.choose i : ℝ) * 2 ^ i * (1 / 2 ^ 10 : ℝ) ^ (r - i) := by
  unfold normalizedHDerivativeError
  calc
    ‖∑ i ∈ Finset.range r,
          (r.choose i : ℂ) * (Complex.I ^ i * unitPoint x) *
              scaledDerivP (r - i) t x +
        ∑ i ∈ Finset.range r,
          (r.choose i : ℂ) * (((2 : ℂ) * Complex.I) ^ i * unitPoint (2 * x)) *
              scaledDerivQ (r - i) t x‖ ≤
        ‖∑ i ∈ Finset.range r,
          (r.choose i : ℂ) * (Complex.I ^ i * unitPoint x) *
              scaledDerivP (r - i) t x‖ +
        ‖∑ i ∈ Finset.range r,
          (r.choose i : ℂ) * (((2 : ℂ) * Complex.I) ^ i * unitPoint (2 * x)) *
              scaledDerivQ (r - i) t x‖ := norm_add_le _ _
    _ ≤
        ∑ i ∈ Finset.range r,
          (r.choose i : ℝ) * (1 / 2 ^ 10 : ℝ) ^ (r - i) +
        ∑ i ∈ Finset.range r,
          (r.choose i : ℝ) * 2 ^ i * (1 / 2 ^ 10 : ℝ) ^ (r - i) := by
      apply add_le_add
      · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        simp only [norm_mul, norm_pow, norm_I, one_pow,
          norm_unitPoint, mul_one, norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (norm_scaledDerivP_le (r - i) t x) (by positivity)
      · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        simp only [norm_mul, norm_pow, norm_I, norm_unitPoint, mul_one,
          norm_natCast]
        rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left
          (norm_scaledDerivQ_le (r - i) t x)
          (mul_nonneg (by positivity) (by positivity))

private theorem norm_normalizedHDerivative_sub_leading_le_eighth {r : ℕ}
    (hr : r < 4) (t : ℕ) (x : ℝ) :
    ‖normalizedHDerivative r t x -
        CosineAlgebra.leadingDerivative r
          (unitPoint x * scaledDerivP 0 t x)
          (unitPoint (2 * x) * scaledDerivQ 0 t x)‖ ≤ 1 / 8 := by
  rw [normalizedHDerivative_sub_leading]
  refine (norm_normalizedHDerivativeError_le_sum r t x).trans ?_
  interval_cases r <;> norm_num [sum_range_succ, Nat.choose]

theorem exists_large_iteratedDeriv_normalizedH_re (t : ℕ) (x : ℝ) :
    ∃ k : Fin 4,
      1 / 4 ≤ |iteratedDeriv k (fun y ↦ (normalizedH t y).re) x| := by
  have hlarge := CosineAlgebra.exists_large_re_of_normalized_modes
    (u := unitPoint x) (v := unitPoint (2 * x))
    (α := scaledDerivP 0 t x) (beta := scaledDerivQ 0 t x)
    (norm_unitPoint x) (norm_unitPoint (2 * x)) (normalized_energy t x)
    (fun k : Fin 4 ↦ normalizedHDerivative k t x)
    (fun k ↦ norm_normalizedHDerivative_sub_leading_le_eighth k.isLt t x)
  simpa only [iteratedDeriv_normalizedH_re_eq] using hlarge

theorem normalizedH_re_hasGoodCellInEverySeven (t : ℕ) {eta : ℝ}
    (heta : 0 < eta) (hetaSmall : eta < (1 : ℝ) / 2048) :
    HasGoodCellInEverySeven (fun x ↦ (normalizedH t x).re) eta := by
  exact hasGoodCellInEverySeven_of_derivative_bounds
    (fun x ↦ (normalizedH t x).re) eta heta hetaSmall
    ((contDiff_normalizedH_re t).of_le (by simp))
    (exists_large_iteratedDeriv_normalizedH_re t)
    (fun r hr x ↦ abs_iteratedDeriv_normalizedH_re_le_eighteen r hr t x)

end

end CosineConstruction

end

section
namespace CosineConstruction

open Set

noncomputable section

private theorem maximalBadRuns_oriented {N a b c d : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad]
    (h₁ : IsMaximalBadRun N bad a b)
    (h₂ : IsMaximalBadRun N bad c d)
    (hne : (a, b) ≠ (c, d)) :
    b < c ∨ d < a := by
  rcases lt_trichotomy a c with hac | hac | hca
  · left
    by_contra hbc
    have hcb : c ≤ b := Nat.le_of_not_gt hbc
    have hcpos : 0 < c := by omega
    have hcPredN : c - 1 < N :=
      lt_of_le_of_lt (Nat.sub_le c 1) (hcb.trans_lt h₁.2.1)
    have hbadPred : bad (c - 1) :=
      h₁.2.2.1 (c - 1) (Finset.mem_range.mpr hcPredN) (by omega) (by omega)
    rcases h₂.2.2.2.1 with hc0 | hgoodPred
    · omega
    · exact hgoodPred hbadPred
  · exact False.elim (hne (h₁.eq_of_start_eq h₂ hac))
  · right
    by_contra hda
    have had : a ≤ d := Nat.le_of_not_gt hda
    have hapos : 0 < a := by omega
    have haPredN : a - 1 < N :=
      lt_of_le_of_lt (Nat.sub_le a 1) (had.trans_lt h₂.2.1)
    have hbadPred : bad (a - 1) :=
      h₂.2.2.1 (a - 1) (Finset.mem_range.mpr haPredN) (by omega) (by omega)
    rcases h₁.2.2.2.1 with ha0 | hgoodPred
    · omega
    · exact hgoodPred hbadPred

theorem firstQuadrantIntervals_pairwise_separated
    {n t : ℕ} {γ : ℝ} (hn : 0 < n) :
    Set.Pairwise
      (↑(firstQuadrantIntervals n t γ) :
        Set RealInterval)
      (fun I J ↦ ∀ x ∈ Icc I.1 I.2, ∀ y ∈ Icc J.1 J.2,
        π / n ≤ |x - y|) := by
  classical
  intro I hI J hJ hne x hx y hy
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.mp hJ
  have hrunsNe : (a, b) ≠ (c, d) := by
    intro heq
    apply hne
    exact congrArg (runEndpoints n) heq
  rw [mem_firstQuadrantRuns] at hab hcd
  have horient := maximalBadRuns_oriented
    (show IsMaximalBadRun (2 * n) (BadCell n t γ) a b by
      simpa only [mem_dangerousRuns] using hab.1)
    (show IsMaximalBadRun (2 * n) (BadCell n t γ) c d by
      simpa only [mem_dangerousRuns] using hcd.1)
    hrunsNe
  simp only [runEndpoints, mem_Icc] at hx hy ⊢
  have hmono := gridPoint_mono hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmesh : 0 < π / (n : ℝ) := div_pos pi_pos hnR
  rcases horient with hbc | hda
  · have hgap : b + 2 ≤ c := dangerousRuns_separated hab.1 hcd.1 hbc
    have hgrid :
        gridPoint n (b + 1) + π / n ≤
          gridPoint n c := by
      rw [← gridPoint_succ]
      exact hmono hgap
    rw [abs_of_nonpos (by linarith [hx.2, hy.1])]
    linarith [hx.2, hy.1]
  · have hgap : d + 2 ≤ a := dangerousRuns_separated hcd.1 hab.1 hda
    have hgrid :
        gridPoint n (d + 1) + π / n ≤
          gridPoint n a := by
      rw [← gridPoint_succ]
      exact hmono hgap
    rw [abs_of_nonneg (by linarith [hx.1, hy.2])]
    linarith [hx.1, hy.2]

private theorem rudinShapiro_odd_axis_values (k : ℕ) :
    (rudinShapiroP (2 * k + 1)).eval 1 = (2 ^ (k + 1) : ℕ) ∧
    (rudinShapiroQ (2 * k + 1)).eval 1 = 0 ∧
    (rudinShapiroP (2 * k + 1)).eval (-1) = 0 ∧
    (rudinShapiroQ (2 * k + 1)).eval (-1) = (2 ^ (k + 1) : ℕ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases ih with ⟨hP1, hQ1, hPm1, hQm1⟩
      have hs : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hs, show (2 * k + 1) + 2 = ((2 * k + 1) + 1) + 1 by omega]
      rw [eval_rudinShapiroP_succ ((2 * k + 1) + 1) 1,
        eval_rudinShapiroQ_succ ((2 * k + 1) + 1) 1,
        eval_rudinShapiroP_succ ((2 * k + 1) + 1) (-1),
        eval_rudinShapiroQ_succ ((2 * k + 1) + 1) (-1)]
      rw [eval_rudinShapiroP_succ (2 * k + 1) 1,
        eval_rudinShapiroQ_succ (2 * k + 1) 1,
        eval_rudinShapiroP_succ (2 * k + 1) (-1),
        eval_rudinShapiroQ_succ (2 * k + 1) (-1)]
      rw [hP1, hQ1, hPm1, hQm1]
      norm_num [pow_succ]
      ring

private theorem sqrt_two_pow_odd_succ (k : ℕ) :
    sqrt (2 ^ ((2 * k + 1) + 1) : ℝ) = (2 ^ (k + 1) : ℕ) := by
  rw [show (2 * k + 1) + 1 = (k + 1) * 2 by omega, pow_mul]
  rw [sqrt_sq_eq_abs, abs_of_nonneg]
  · norm_num
  · positivity

theorem normalizedH_re_zero_of_odd {t : ℕ} (ht : Odd t) :
    (normalizedH t 0).re = 1 := by
  obtain ⟨k, rfl⟩ := ht
  rcases rudinShapiro_odd_axis_values k with ⟨hP1, hQ1, _hPm1, _hQm1⟩
  have hunit0 : unitPoint 0 = 1 := by simp [unitPoint]
  simp only [normalizedH, scaledDerivP, scaledDerivQ, pow_zero,
    one_mul, Function.iterate_zero_apply, hunit0, zero_div, rsNormalization]
  rw [hP1, hQ1, sqrt_two_pow_odd_succ]
  norm_num

private theorem unitPoint_evenT_mul_pi (t : ℕ) :
    unitPoint ((evenT t : ℝ) * π) = 1 := by
  rw [show unitPoint ((evenT t : ℝ) * π) = unitPoint π ^ evenT t by
    simp only [unitPoint, ← exp_nat_mul]
    congr 1
    push_cast
    ring]
  have hpi : unitPoint π = -1 := by simp [unitPoint]
  rw [hpi]
  rw [show evenT t = 2 * 2 ^ (t + 9) by simp [evenT, pow_succ']]
  rw [pow_mul]
  norm_num

theorem normalizedH_re_evenT_mul_pi_of_odd {t : ℕ} (ht : Odd t) :
    (normalizedH t ((evenT t : ℝ) * π)).re = 1 := by
  obtain ⟨k, rfl⟩ := ht
  rcases rudinShapiro_odd_axis_values k with ⟨_hP1, _hQ1, hPm1, hQm1⟩
  have hTpos : (0 : ℝ) < evenT (2 * k + 1) := by
    exact_mod_cast (pow_pos (by norm_num : 0 < (2 : ℕ)) ((2 * k + 1) + 10))
  have hdiv :
      ((evenT (2 * k + 1) : ℝ) * π) / evenT (2 * k + 1) =
        π := by
    field_simp
  have hphase₁ := unitPoint_evenT_mul_pi (2 * k + 1)
  have hphase₂ :
      unitPoint (2 * ((evenT (2 * k + 1) : ℝ) * π)) = 1 := by
    rw [show 2 * ((evenT (2 * k + 1) : ℝ) * π) =
      (evenT (2 * k + 1) : ℝ) * π +
        (evenT (2 * k + 1) : ℝ) * π by ring]
    rw [show unitPoint
        ((evenT (2 * k + 1) : ℝ) * π +
          (evenT (2 * k + 1) : ℝ) * π) =
        unitPoint ((evenT (2 * k + 1) : ℝ) * π) *
          unitPoint ((evenT (2 * k + 1) : ℝ) * π) by
      simp [unitPoint, Complex.exp_add, add_mul]]
    rw [hphase₁]
    norm_num
  simp only [normalizedH, scaledDerivP, scaledDerivQ, pow_zero,
    one_mul, Function.iterate_zero_apply, hphase₁, hphase₂, hdiv,
    show unitPoint π = -1 by simp [unitPoint], rsNormalization]
  rw [hPm1, hQm1, sqrt_two_pow_odd_succ]
  norm_num

theorem threshold_lt_half_normalization
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ) :
    threshold n γ < sqrt (2 ^ (t + 1) : ℝ) / 2 := by
  have hγ0 : 0 ≤ γ := (hparam.gamma_pos).le
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hthreshold0 : 0 ≤ threshold n γ := by
    exact (threshold_pos hparam.n_pos hparam.gamma_pos).le
  have hscale0 : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  have hscaleSq : (sqrt (2 ^ (t + 1) : ℝ)) ^ 2 = 2 ^ (t + 1) :=
    sq_sqrt (by positivity)
  have hthresholdSq :
      (threshold n γ) ^ 2 =
        (1 / 2 ^ 16 : ℝ) * (γ ^ 7 * n) := by
    simp only [threshold, cosineDelta, mul_pow]
    rw [sq_sqrt hγ0, sq_sqrt hn0]
    ring
  have hγOne : γ ≤ 1 :=
    hparam.gamma_upper.trans (by norm_num)
  have hγPow : γ ^ 6 ≤ 1 := by
    exact pow_le_one₀ hγ0 hγOne
  have hnum : parameterNumerator t < 2 ^ (t + 12) := by
    have hpowpos : 0 < 2 ^ t := by positivity
    simp only [parameterNumerator, pow_add]
    norm_num
    omega
  have hnumR : (parameterNumerator t : ℝ) < (2 : ℝ) ^ (t + 12) := by
    exact_mod_cast hnum
  have hγNum : γ ^ 7 * (n : ℝ) < (2 : ℝ) ^ (t + 12) := by
    calc
      γ ^ 7 * (n : ℝ) = γ ^ 6 * (γ * n) := by ring
      _ = γ ^ 6 * parameterNumerator t := by rw [hparam.equation]
      _ ≤ 1 * parameterNumerator t := by
        exact mul_le_mul_of_nonneg_right hγPow (by positivity)
      _ < (2 : ℝ) ^ (t + 12) := by simpa using hnumR
  have hsqLt :
      (threshold n γ) ^ 2 <
        (sqrt (2 ^ (t + 1) : ℝ) / 2) ^ 2 := by
    rw [hthresholdSq, div_pow, hscaleSq]
    calc
      (1 / 2 ^ 16 : ℝ) * (γ ^ 7 * n) <
          (1 / 2 ^ 16 : ℝ) * 2 ^ (t + 12) := by gcongr
      _ < (2 ^ (t + 1) : ℝ) / 2 ^ 2 := by
        norm_num [pow_add]
        have hpow : (0 : ℝ) < 2 ^ t := by positivity
        nlinarith
  nlinarith

private theorem normalizedH_re_gt_half_of_close
    {t : ℕ} {axis x : ℝ}
    (haxis : (normalizedH t axis).re = 1)
    (hdiff : Differentiable ℝ (fun y ↦ (normalizedH t y).re))
    (hderiv : ∀ y,
      |iteratedDeriv 1 (fun z ↦ (normalizedH t z).re) y| ≤ 18)
    (hclose : 18 * |x - axis| < 1 / 2) :
    1 / 2 < (normalizedH t x).re := by
  have hmean :
      |(normalizedH t x).re - (normalizedH t axis).re| ≤
        18 * |x - axis| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := fun y ↦ (normalizedH t y).re)
      (x := axis) (y := x)
      (fun y _ ↦ hdiff.differentiableAt)
      (fun y _ ↦ by
        simpa only [norm_eq_abs, iteratedDeriv_succ', iteratedDeriv_zero]
          using hderiv y)
      convex_univ (Set.mem_univ axis) (Set.mem_univ x)
    simpa only [norm_eq_abs, abs_sub_comm] using h
  rw [haxis] at hmean
  have := (abs_le.mp hmean).1
  linarith

private theorem two_mul_evenT_div_n_lt_gamma
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ) :
    (2 * evenT t : ℝ) / n < γ := by
  obtain ⟨k, ht⟩ := hparam.t_odd
  have htpos : 0 < t := by omega
  have hpow : 1 < 2 ^ t := by
    exact one_lt_pow₀ (by norm_num) htpos.ne'
  have hnat : 2 * evenT t < parameterNumerator t := by
    rw [parameterNumerator, two_mul_evenT]
    omega
  have hreal : (2 * evenT t : ℝ) < γ * n := by
    rw [hparam.equation]
    exact_mod_cast hnat
  have hnR : (0 : ℝ) < n := by exact_mod_cast hparam.n_pos
  exact (div_lt_iff₀ hnR).2 hreal

private theorem axis_close_numeric
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 101) :
    18 * C * π * ((2 * evenT t : ℝ) / n) < 1 / 2 := by
  have hratio := two_mul_evenT_div_n_lt_gamma hparam
  have hγ0 := hparam.gamma_pos.le
  calc
    18 * C * π * ((2 * evenT t : ℝ) / n) ≤
        18 * C * π * γ := by
      apply mul_le_mul_of_nonneg_left hratio.le
      positivity
    _ ≤ 18 * 101 * 4 * (1 / 2 ^ 40 : ℝ) := by
      gcongr
      · exact Real.pi_le_four
      · exact hparam.gamma_upper
    _ < 1 / 2 := by norm_num

theorem not_badCell_of_left_axis
    {n t i : ℕ} {γ : ℝ} (hparam : Parameters n t γ)
    (hdiff : Differentiable ℝ (fun y ↦ (normalizedH t y).re))
    (hderiv : ∀ y,
      |iteratedDeriv 1 (fun z ↦ (normalizedH t z).re) y| ≤ 18)
    (hi : i < 100) :
    ¬BadCell n t γ i := by
  rintro ⟨θ, hθ, hsmall⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hparam.n_pos
  have hmono := gridPoint_mono hparam.n_pos
  have hθ0 : 0 ≤ θ := by
    have hgp : 0 ≤ gridPoint n i := by
      rw [← gridPoint_zero n]
      exact hmono (Nat.zero_le i)
    exact hgp.trans hθ.1
  have hθ100 : θ ≤ 100 * π / n := by
    calc
      θ ≤ gridPoint n (i + 1) := hθ.2
      _ ≤ gridPoint n 100 := hmono (by omega)
      _ = 100 * π / n := by simp [gridPoint]
  let x : ℝ := 2 * evenT t * θ
  have hxclose : 18 * |x - 0| < 1 / 2 := by
    have hT0 : (0 : ℝ) ≤ 2 * evenT t := by positivity
    rw [sub_zero, abs_of_nonneg (mul_nonneg hT0 hθ0)]
    calc
      18 * (2 * (evenT t : ℝ) * θ) ≤
          18 * (2 * (evenT t : ℝ) * (100 * π / n)) := by gcongr
      _ = 18 * 100 * π * ((2 * evenT t : ℝ) / n) := by ring
      _ < 1 / 2 := axis_close_numeric hparam (by norm_num) (by norm_num)
  have hxhalf : 1 / 2 < (normalizedH t x).re :=
    normalizedH_re_gt_half_of_close
      (normalizedH_re_zero_of_odd hparam.t_odd) hdiff hderiv hxclose
  have hscale : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  have hthreshold := threshold_lt_half_normalization hparam
  have hcos : threshold n γ < evenCosine t θ := by
    rw [evenCosine_eq_normalizedH]
    change threshold n γ <
      sqrt (2 ^ (t + 1) : ℝ) * (normalizedH t x).re
    nlinarith
  have habs : evenCosine t θ ≤ |evenCosine t θ| := le_abs_self _
  linarith

theorem not_badCell_of_right_axis
    {n t i : ℕ} {γ : ℝ} (hparam : Parameters n t γ)
    (hdiff : Differentiable ℝ (fun y ↦ (normalizedH t y).re))
    (hderiv : ∀ y,
      |iteratedDeriv 1 (fun z ↦ (normalizedH t z).re) y| ≤ 18)
    (hiFirst : 2 * (i + 1) ≤ n)
    (hiNear : ¬2 * (i + 1 + 100) ≤ n) :
    ¬BadCell n t γ i := by
  rintro ⟨θ, hθ, hsmall⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hparam.n_pos
  have hiFirstR : (2 : ℝ) * (i + 1) ≤ n := by exact_mod_cast hiFirst
  have hiNearNat : n < 2 * (i + 101) := by omega
  have hiNearR : (n : ℝ) < 2 * (i + 101) := by exact_mod_cast hiNearNat
  have hrightEndpoint :
      gridPoint n (i + 1) ≤ π / 2 := by
    simp only [gridPoint, Nat.cast_add, Nat.cast_one]
    apply (div_le_iff₀ hnR).2
    field_simp [hnR.ne']
    nlinarith [pi_pos]
  have hθAxis : θ ≤ π / 2 :=
    hθ.2.trans hrightEndpoint
  have hgridDist :
      π / 2 - gridPoint n i <
        101 * π / n := by
    simp only [gridPoint]
    apply (sub_lt_iff_lt_add).2
    rw [← add_div]
    apply (lt_div_iff₀ hnR).2
    nlinarith [pi_pos]
  have hθDist : π / 2 - θ < 101 * π / n := by
    linarith [hθ.1, hgridDist]
  have hθDist0 : 0 ≤ π / 2 - θ := sub_nonneg.mpr hθAxis
  let x : ℝ := 2 * evenT t * θ
  let axis : ℝ := evenT t * π
  have hxclose : 18 * |x - axis| < 1 / 2 := by
    have hT0 : (0 : ℝ) ≤ 2 * evenT t := by positivity
    rw [show x - axis =
        -(2 * (evenT t : ℝ)) * (π / 2 - θ) by
      dsimp only [x, axis]
      ring]
    rw [abs_mul, abs_neg, abs_of_nonneg hT0, abs_of_nonneg hθDist0]
    calc
      18 * (2 * (evenT t : ℝ) * (π / 2 - θ)) ≤
          18 * (2 * (evenT t : ℝ) * (101 * π / n)) := by
            gcongr
      _ = 18 * 101 * π * ((2 * evenT t : ℝ) / n) := by ring
      _ < 1 / 2 := axis_close_numeric hparam (by norm_num) (by norm_num)
  have hxhalf : 1 / 2 < (normalizedH t x).re :=
    normalizedH_re_gt_half_of_close
      (show (normalizedH t axis).re = 1 by
        dsimp only [axis]
        exact normalizedH_re_evenT_mul_pi_of_odd hparam.t_odd)
      hdiff hderiv hxclose
  have hscale : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  have hthreshold := threshold_lt_half_normalization hparam
  have hcos : threshold n γ < evenCosine t θ := by
    rw [evenCosine_eq_normalizedH]
    change threshold n γ <
      sqrt (2 ^ (t + 1) : ℝ) * (normalizedH t x).re
    nlinarith
  have habs : evenCosine t θ ≤ |evenCosine t θ| := le_abs_self _
  linarith

theorem not_badCell_middle_axis
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ)
    (hdiff : Differentiable ℝ (fun y ↦ (normalizedH t y).re))
    (hderiv : ∀ y,
      |iteratedDeriv 1 (fun z ↦ (normalizedH t z).re) y| ≤ 18) :
    ¬BadCell n t γ (n / 2) := by
  rintro ⟨θ, hθ, hsmall⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hparam.n_pos
  have hqLower : 2 * (n / 2) ≤ n := by omega
  have hqUpper : n < 2 * (n / 2 + 1) := by omega
  have hqLowerR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast hqLower
  have hqUpperR : (n : ℝ) < 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast hqUpper
  have hgridLower :
      π / 2 - π / n ≤
        gridPoint n (n / 2) := by
    simp only [gridPoint]
    field_simp [hnR.ne']
    nlinarith [pi_pos]
  have hgridUpper :
      gridPoint n (n / 2 + 1) ≤
        π / 2 + π / n := by
    simp only [gridPoint, Nat.cast_add, Nat.cast_one]
    field_simp [hnR.ne']
    nlinarith [pi_pos]
  have hθDist : |θ - π / 2| ≤ π / n := by
    rw [abs_le]
    constructor <;> linarith [hθ.1, hθ.2, hgridLower, hgridUpper]
  let x : ℝ := 2 * evenT t * θ
  let axis : ℝ := evenT t * π
  have hxclose : 18 * |x - axis| < 1 / 2 := by
    have hT0 : (0 : ℝ) ≤ 2 * evenT t := by positivity
    rw [show x - axis =
        (2 * (evenT t : ℝ)) * (θ - π / 2) by
      dsimp only [x, axis]
      ring]
    rw [abs_mul, abs_of_nonneg hT0]
    calc
      18 * (2 * (evenT t : ℝ) * |θ - π / 2|) ≤
          18 * (2 * (evenT t : ℝ) * (π / n)) := by gcongr
      _ = 18 * 1 * π * ((2 * evenT t : ℝ) / n) := by ring
      _ < 1 / 2 := axis_close_numeric hparam (by norm_num) (by norm_num)
  have hxhalf : 1 / 2 < (normalizedH t x).re :=
    normalizedH_re_gt_half_of_close
      (show (normalizedH t axis).re = 1 by
        dsimp only [axis]
        exact normalizedH_re_evenT_mul_pi_of_odd hparam.t_odd)
      hdiff hderiv hxclose
  have hscale : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  have hthreshold := threshold_lt_half_normalization hparam
  have hcos : threshold n γ < evenCosine t θ := by
    rw [evenCosine_eq_normalizedH]
    change threshold n γ <
      sqrt (2 ^ (t + 1) : ℝ) * (normalizedH t x).re
    nlinarith
  have habs : evenCosine t θ ≤ |evenCosine t θ| := le_abs_self _
  linarith

theorem firstQuadrantIntervals_away_from_axes_of_badCell_exclusion
    {n t : ℕ} {γ : ℝ} (hn : 0 < n)
    (hleft : ∀ i, i < 100 → ¬BadCell n t γ i)
    (hright : ∀ i, 2 * (i + 1) ≤ n → ¬2 * (i + 1 + 100) ≤ n →
      ¬BadCell n t γ i) :
    ∀ I ∈ firstQuadrantIntervals n t γ,
      100 * π / n ≤ I.1 ∧
        I.2 ≤ π / 2 - 100 * π / n := by
  classical
  intro I hI
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hI
  rw [mem_firstQuadrantRuns] at hab
  have hrun :
      IsMaximalBadRun (2 * n) (BadCell n t γ) a b := by
    simpa only [mem_dangerousRuns] using hab.1
  have hbada : BadCell n t γ a :=
    hrun.2.2.1 a (Finset.mem_range.mpr (hrun.1.trans_lt hrun.2.1)) le_rfl hrun.1
  have hbadb : BadCell n t γ b :=
    hrun.2.2.1 b (Finset.mem_range.mpr hrun.2.1) hrun.1 le_rfl
  have ha100 : 100 ≤ a := by
    by_contra ha
    exact hleft a (by omega) hbada
  have hb100 : 2 * (b + 1 + 100) ≤ n := by
    by_contra hb
    exact hright b hab.2 hb hbadb
  simp only [runEndpoints]
  constructor
  · rw [show 100 * π / (n : ℝ) =
        gridPoint n 100 by
      simp [gridPoint]]
    exact gridPoint_mono hn ha100
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hb100R : (2 : ℝ) * (b + 1 + 100) ≤ n := by exact_mod_cast hb100
    simp only [gridPoint, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    apply (div_le_iff₀ hnR).2
    field_simp [hnR.ne']
    nlinarith [pi_pos]

theorem geometricCertificateOfBadCellExclusion
    {n t : ℕ} {γ : ℝ} (hn : 0 < n)
    (hleft : ∀ i, i < 100 → ¬BadCell n t γ i)
    (hright : ∀ i, 2 * (i + 1) ≤ n → ¬2 * (i + 1 + 100) ≤ n →
      ¬BadCell n t γ i) :
    GeometricCertificate n t γ where
  separated := firstQuadrantIntervals_pairwise_separated hn
  away_from_axes :=
    firstQuadrantIntervals_away_from_axes_of_badCell_exclusion hn hleft hright

theorem geometricCertificate_of_parameters
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ) :
    GeometricCertificate n t γ := by
  have hdiff : Differentiable ℝ (fun y ↦ (normalizedH t y).re) :=
    (contDiff_normalizedH_re t).differentiable (by norm_num)
  have hderiv : ∀ y,
      |iteratedDeriv 1 (fun z ↦ (normalizedH t z).re) y| ≤ 18 := by
    intro y
    exact abs_iteratedDeriv_normalizedH_re_le_eighteen 1 (by omega) t y
  apply geometricCertificateOfBadCellExclusion hparam.n_pos
  · intro i hi
    exact not_badCell_of_left_axis hparam hdiff hderiv hi
  · intro i hiFirst hiNear
    exact not_badCell_of_right_axis hparam hdiff hderiv hiFirst hiNear

theorem low_point_covered_by_firstQuadrantIntervals
    {n t : ℕ} {γ θ : ℝ} (hparam : Parameters n t γ)
    (hθ : θ ∈ Icc 0 (π / 2))
    (hsmall : |evenCosine t θ| < threshold n γ) :
    ∃ I ∈ firstQuadrantIntervals n t γ,
      InInterval I θ := by
  classical
  have hdiff : Differentiable ℝ (fun y ↦ (normalizedH t y).re) :=
    (contDiff_normalizedH_re t).differentiable (by norm_num)
  have hderiv : ∀ y,
      |iteratedDeriv 1 (fun z ↦ (normalizedH t z).re) y| ≤ 18 := by
    intro y
    exact abs_iteratedDeriv_normalizedH_re_le_eighteen 1 (by omega) t y
  have hnR : (0 : ℝ) < n := by exact_mod_cast hparam.n_pos
  let P : ℕ → Prop := fun k ↦
    θ ≤ gridPoint n (k + 1)
  have hqUpper : n < 2 * (n / 2 + 1) := by omega
  have hqUpperR : (n : ℝ) < 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast hqUpper
  have haxisGrid :
      π / 2 ≤ gridPoint n (n / 2 + 1) := by
    simp only [gridPoint, Nat.cast_add, Nat.cast_one]
    field_simp [hnR.ne']
    nlinarith [pi_pos]
  have hPex : ∃ k, P k :=
    ⟨n / 2, hθ.2.trans haxisGrid⟩
  let i : ℕ := Nat.find hPex
  have hiright : θ ≤ gridPoint n (i + 1) := by
    simpa only [i, P] using Nat.find_spec hPex
  have hileft : gridPoint n i ≤ θ := by
    by_cases hi0 : i = 0
    · rw [hi0, gridPoint_zero]
      exact hθ.1
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      have hnot := Nat.find_min hPex (show i - 1 < Nat.find hPex by
        simpa only [i] using Nat.sub_lt hipos Nat.one_pos)
      have hpred : i - 1 + 1 = i := by omega
      change ¬θ ≤ gridPoint n (i - 1 + 1) at hnot
      rw [hpred] at hnot
      exact (lt_of_not_ge hnot).le
  have hiq : i ≤ n / 2 := by
    exact Nat.find_min' hPex (hθ.2.trans haxisGrid)
  have hiN : i < 2 * n := by
    have hnpos : 0 < n := hparam.n_pos
    have hn2 : n < 2 * n := by omega
    exact hiq.trans_lt ((Nat.div_le_self n 2).trans_lt hn2)
  have hbad : BadCell n t γ i :=
    ⟨θ, ⟨hileft, hiright⟩, hsmall⟩
  obtain ⟨⟨a, b⟩, hab, hai, hib⟩ :=
    exists_mem_maximalBadRuns_containing hiN hbad
  have hrun : (a, b) ∈ dangerousRuns n t γ := by
    simpa only [dangerousRuns] using hab
  have hfirst : 2 * (b + 1) ≤ n := by
    by_contra hcross
    have hqLower : 2 * (n / 2) ≤ n := by omega
    have haq : a ≤ n / 2 := hai.trans hiq
    have hqb : n / 2 ≤ b := by omega
    have hmax :
        IsMaximalBadRun
          (2 * n) (BadCell n t γ) a b :=
      mem_dangerousRuns.mp hrun
    have hbadMiddle : BadCell n t γ (n / 2) :=
      hmax.2.2.1 (n / 2)
        (Finset.mem_range.mpr (by omega)) haq hqb
    exact not_badCell_middle_axis hparam hdiff hderiv hbadMiddle
  have hfirstRun : (a, b) ∈ firstQuadrantRuns n t γ :=
    mem_firstQuadrantRuns.mpr ⟨hrun, hfirst⟩
  refine ⟨runEndpoints n (a, b), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨(a, b), hfirstRun, rfl⟩
  · simp only [InInterval, runEndpoints, mem_Icc]
    have hmono := gridPoint_mono hparam.n_pos
    exact ⟨(hmono hai).trans hileft,
      hiright.trans (hmono (by omega))⟩

end

end CosineConstruction

end

section

namespace CosineConstruction

open Filter

noncomputable section

private lemma parameterNumerator_two_mul_add_one_add_one (k : ℕ) :
    parameterNumerator (2 * k + 1) + 1 = 4098 * 4 ^ k := by
  have hpow : 0 < 2 ^ ((2 * k + 1) + 11) := by positivity
  have hone : 1 ≤ 2 ^ ((2 * k + 1) + 11) + 2 ^ (2 * k + 1) :=
    hpow.trans_le (Nat.le_add_right _ _)
  rw [parameterNumerator, Nat.sub_add_cancel hone]
  simp [pow_add, pow_mul]
  ring

theorem eventually_exists_parameters :
    ∀ᶠ n : ℕ in atTop, ∃ t γ, Parameters n t γ := by
  filter_upwards [eventually_ge_atTop (2 ^ 40 * 4098)] with n hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hx : (1 : ℝ) ≤ (n : ℝ) / (2 ^ 40 * 4098) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 40 * 4098)]
    exact_mod_cast hn
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 4)
  let t := 2 * k + 1
  let γ := (parameterNumerator t : ℝ) / n
  refine ⟨t, γ, ?_⟩
  constructor
  · exact hnpos
  · exact ⟨k, by simp [t]⟩
  · dsimp only [γ]
    field_simp
  · dsimp only [γ, t]
    have hnum : ((parameterNumerator (2 * k + 1) : ℕ) : ℝ) + 1 =
        4098 * 4 ^ k := by
      exact_mod_cast parameterNumerator_two_mul_add_one_add_one k
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    have hkpow : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have hnupper : (n : ℝ) < (2 ^ 40 * 4098) * 4 ^ (k + 1) := by
      simpa [mul_comm] using (div_lt_iff₀
        (by positivity : (0 : ℝ) < 2 ^ 40 * 4098)).mp hkhi
    rw [show (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 by rw [pow_succ]] at hnupper
    norm_num at hnupper ⊢
    nlinarith
  · dsimp only [γ, t]
    have hnum : ((parameterNumerator (2 * k + 1) : ℕ) : ℝ) + 1 =
        4098 * 4 ^ k := by
      exact_mod_cast parameterNumerator_two_mul_add_one_add_one k
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
    have hnlower : (2 ^ 40 * 4098 : ℝ) * 4 ^ k ≤ n := by
      simpa [mul_comm] using (le_div_iff₀
        (by positivity : (0 : ℝ) < 2 ^ 40 * 4098)).mp hklo
    norm_num at hnlower ⊢
    nlinarith

end

end CosineConstruction

end

section
namespace CosineConstruction

open Set

noncomputable section

def realChebyshev (p : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ p.support,
    Polynomial.C (p.coeff k).re * Polynomial.Chebyshev.T ℝ (k : ℤ)

theorem eval_realChebyshev_cos
    (p : Polynomial ℂ)
    (hreal : ∀ k ∈ p.support, (p.coeff k).im = 0)
    (x : ℝ) :
    (realChebyshev p).eval (cos x) =
      (p.eval (unitPoint x)).re := by
  classical
  rw [realChebyshev, eval_finsetSum,
    eval_eq_sum, sum_def]
  change (∑ k ∈ p.support,
      (Polynomial.C (p.coeff k).re * Polynomial.Chebyshev.T ℝ (k : ℤ)).eval
        (cos x)) =
    reLm (∑ k ∈ p.support, p.coeff k * unitPoint x ^ k)
  rw [map_sum]
  apply sum_congr rfl
  intro k hk
  rw [eval_mul, Polynomial.eval_C,
    Polynomial.Chebyshev.T_real_cos]
  have hpow := congrArg re (unitPoint_pow x k)
  have hre : (unitPoint x ^ k).re = cos (k * x) := by
    simpa only [add_re, ofReal_re, mul_re,
      ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, mul_one, add_zero] using hpow
  change (p.coeff k).re * cos ((k : ℤ) * x) =
    (p.coeff k * unitPoint x ^ k).re
  rw [mul_re, hreal k hk, zero_mul, sub_zero, hre]
  norm_cast

theorem cosineBlock_coeff_im (t k : ℕ) :
    ((cosineBlock t).coeff k).im = 0 := by
  classical
  by_cases hk : k ∈ (cosineBlock t).support
  · rw [support_cosineBlock, mem_evenCPrime] at hk
    rcases hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [coeff_cosineBlock_first t j hj]
      rcases coeff_rudinShapiroP_eq_one_or_neg_one hj with h | h <;> simp [h]
    · rw [coeff_cosineBlock_second t j hj]
      rcases coeff_rudinShapiroQ_eq_one_or_neg_one hj with h | h <;> simp [h]
  · have hcoeff : (cosineBlock t).coeff k = 0 := by
      simpa [mem_support_iff] using hk
    simp [hcoeff]

def evenChebyshev (t : ℕ) : Polynomial ℝ :=
  realChebyshev (cosineBlock t)

theorem eval_evenChebyshev (t : ℕ) (x : ℝ) :
    (evenChebyshev t).eval (cos (2 * x)) =
      evenCosine t x := by
  simpa only [evenChebyshev, evenCosine] using
    eval_realChebyshev_cos (cosineBlock t)
      (fun k _ ↦ cosineBlock_coeff_im t k) (2 * x)

theorem natDegree_evenChebyshev_le (t : ℕ) :
    (evenChebyshev t).natDegree ≤ parameterNumerator t := by
  classical
  rw [evenChebyshev, realChebyshev]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ∈ (cosineBlock t).support := by simpa using hk
  have hkBound : k ≤ parameterNumerator t := by
    rw [support_cosineBlock, mem_evenCPrime] at hk'
    rcases hk' with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [parameterNumerator, ← two_mul_evenT,
        Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.mpr (by positivity))]
      have hjle : j ≤ 2 ^ t - 1 := Nat.le_sub_one_of_lt hj
      omega
    · rw [parameterNumerator, ← two_mul_evenT,
        Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.mpr (by positivity))]
      exact Nat.add_le_add_left (Nat.le_sub_one_of_lt hj) _
  calc
    (Polynomial.C ((cosineBlock t).coeff k).re *
        Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree ≤
        (Polynomial.C ((cosineBlock t).coeff k).re).natDegree +
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree :=
      natDegree_mul_le
    _ ≤ 0 + k := by simp
    _ = k := by omega
    _ ≤ parameterNumerator t := hkBound

private theorem parameterNumerator_eq_topIndex (t : ℕ) :
    parameterNumerator t = 2 * evenT t + (2 ^ t - 1) := by
  rw [parameterNumerator, ← two_mul_evenT,
    Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.mpr (by positivity))]

private theorem topIndex_mem_cosineBlock_support (t : ℕ) :
    parameterNumerator t ∈ (cosineBlock t).support := by
  rw [parameterNumerator_eq_topIndex, support_cosineBlock,
    mem_evenCPrime]
  right
  exact ⟨2 ^ t - 1, Nat.sub_lt (by positivity) (by norm_num), rfl⟩

theorem natDegree_evenChebyshev (t : ℕ) :
    (evenChebyshev t).natDegree = parameterNumerator t := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_evenChebyshev_le t)
  let m := parameterNumerator t
  have hm : m ∈ (cosineBlock t).support :=
    topIndex_mem_cosineBlock_support t
  have hj : 2 ^ t - 1 < 2 ^ t := by
    have : 0 < 2 ^ t := by positivity
    omega
  have htop : ((cosineBlock t).coeff m).re ≠ 0 := by
    rw [show m = 2 * evenT t + (2 ^ t - 1) from parameterNumerator_eq_topIndex t]
    rw [coeff_cosineBlock_second t (2 ^ t - 1) hj]
    rcases coeff_rudinShapiroQ_eq_one_or_neg_one hj with h | h <;> simp [h]
  have hTtop : (Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff m ≠ 0 := by
    have hdeg : (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree = m := by simp
    have hc := Polynomial.coeff_natDegree
      (p := Polynomial.Chebyshev.T ℝ (m : ℤ))
    rw [hdeg] at hc
    rw [hc, Polynomial.Chebyshev.leadingCoeff_T]
    positivity
  change (evenChebyshev t).coeff m ≠ 0
  rw [evenChebyshev, realChebyshev,
    Polynomial.finsetSum_coeff, sum_eq_single m]
  · rw [coeff_C_mul]
    exact mul_ne_zero htop hTtop
  · intro k hk hkm
    have hkBound : k ≤ m := by
      rw [support_cosineBlock, mem_evenCPrime] at hk
      rcases hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [show m = 2 * evenT t + (2 ^ t - 1) from parameterNumerator_eq_topIndex t]
        have hjle := Nat.le_sub_one_of_lt hj
        omega
      · rw [show m = 2 * evenT t + (2 ^ t - 1) from parameterNumerator_eq_topIndex t]
        exact Nat.add_le_add_left (Nat.le_sub_one_of_lt hj) _
    have hklt : k < m := lt_of_le_of_ne hkBound hkm
    have hTzero : (Polynomial.Chebyshev.T ℝ (k : ℤ)).coeff m = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hklt)
    rw [coeff_C_mul, hTzero, mul_zero]
  · intro hnot
    exact (hnot hm).elim

theorem evenChebyshev_sub_C_ne_zero (t : ℕ) (c : ℝ) :
    evenChebyshev t - Polynomial.C c ≠ 0 := by
  intro hzero
  have hconst : evenChebyshev t = Polynomial.C c :=
    sub_eq_zero.mp hzero
  have hdeg := natDegree_evenChebyshev t
  rw [hconst] at hdeg
  have hmpos : 0 < parameterNumerator t := by
    rw [parameterNumerator_eq_topIndex]
    have hT : 0 < evenT t := by simp [evenT]
    omega
  simp at hdeg
  omega

theorem continuous_evenCosine (t : ℕ) : Continuous (evenCosine t) := by
  unfold evenCosine unitPoint
  fun_prop

private abbrev QuadrantRun (n t : ℕ) (γ : ℝ) :=
  ↑(firstQuadrantRuns n t γ)

private noncomputable def runBadWitness {n t : ℕ} {γ : ℝ}
    (I : QuadrantRun n t γ) : ℝ :=
  Classical.choose (show BadCell n t γ I.1.1 by
    have hI := (mem_firstQuadrantRuns.mp I.2).1
    rw [mem_dangerousRuns] at hI
    exact hI.2.2.1 I.1.1 (Finset.mem_range.mpr (hI.1.trans_lt hI.2.1))
      le_rfl hI.1)

private theorem runBadWitness_mem {n t : ℕ} {γ : ℝ}
    (I : QuadrantRun n t γ) :
    runBadWitness I ∈ gridCell n I.1.1 := by
  exact (Classical.choose_spec (show BadCell n t γ I.1.1 by
    have hI := (mem_firstQuadrantRuns.mp I.2).1
    rw [mem_dangerousRuns] at hI
    exact hI.2.2.1 I.1.1 (Finset.mem_range.mpr (hI.1.trans_lt hI.2.1))
      le_rfl hI.1)).1

private theorem runBadWitness_lt {n t : ℕ} {γ : ℝ}
    (I : QuadrantRun n t γ) :
    |evenCosine t (runBadWitness I)| < threshold n γ := by
  exact (Classical.choose_spec (show BadCell n t γ I.1.1 by
    have hI := (mem_firstQuadrantRuns.mp I.2).1
    rw [mem_dangerousRuns] at hI
    exact hI.2.2.1 I.1.1 (Finset.mem_range.mpr (hI.1.trans_lt hI.2.1))
      le_rfl hI.1)).2

private theorem left_endpoint_ge {n t : ℕ} {γ : ℝ}
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (I : QuadrantRun n t γ) :
    threshold n γ ≤
      |evenCosine t (gridPoint n I.1.1)| := by
  have hI := (mem_firstQuadrantRuns.mp I.2).1
  rw [mem_dangerousRuns] at hI
  have hn : 0 < n := by
    have hb : I.1.2 < 2 * n := hI.2.1
    exact Nat.pos_of_ne_zero (fun hn0 ↦ by simpa [hn0] using hb)
  by_cases ha : I.1.1 = 0
  · simpa [ha, gridPoint_zero] using hzero
  · have hgood : ¬BadCell n t γ (I.1.1 - 1) :=
      hI.2.2.2.1.resolve_left ha
    by_contra hlt
    rw [not_le] at hlt
    apply hgood
    refine ⟨gridPoint n I.1.1, ?_, hlt⟩
    simp only [gridCell, mem_Icc]
    constructor
    · exact (gridPoint_mono (by omega)) (Nat.sub_le _ _)
    · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)]

private theorem right_endpoint_ge {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (I : QuadrantRun n t γ) :
    threshold n γ ≤
      |evenCosine t (gridPoint n (I.1.2 + 1))| := by
  have hmem := mem_firstQuadrantRuns.mp I.2
  have hI := hmem.1
  rw [mem_dangerousRuns] at hI
  by_cases heq : 2 * (I.1.2 + 1) = n
  · have hnEven : (n : ℝ) = 2 * (I.1.2 + 1 : ℕ) := by exact_mod_cast heq.symm
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have harg : gridPoint n (I.1.2 + 1) = π / 2 := by
      rw [gridPoint, div_eq_iff hnR]
      rw [hnEven]
      ring
    rwa [harg]
  · have hstrict : 2 * (I.1.2 + 1) < n := lt_of_le_of_ne hmem.2 heq
    have hnotlast : I.1.2 + 1 ≠ 2 * n := by omega
    have hgood : ¬BadCell n t γ (I.1.2 + 1) :=
      hI.2.2.2.2.resolve_left hnotlast
    by_contra hlt
    rw [not_le] at hlt
    apply hgood
    refine ⟨gridPoint n (I.1.2 + 1), ?_, hlt⟩
    simp only [gridCell, mem_Icc]
    exact ⟨le_rfl, (gridPoint_mono hn) (by omega)⟩

private theorem exists_left_contact {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (I : QuadrantRun n t γ) :
    ∃ x ∈ Icc (gridPoint n I.1.1) (runBadWitness I),
      |evenCosine t x| = threshold n γ := by
  apply exists_abs_level_between (continuous_evenCosine t)
  · exact (runBadWitness_mem I).1
  · exact Or.inr ⟨runBadWitness_lt I, left_endpoint_ge hzero I⟩

private theorem exists_right_contact {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (I : QuadrantRun n t γ) :
    ∃ x ∈ Icc (runBadWitness I)
        (gridPoint n (I.1.2 + 1)),
      |evenCosine t x| = threshold n γ := by
  apply exists_abs_level_between (continuous_evenCosine t)
  · have hw := (runBadWitness_mem I).2
    have hI := (mem_firstQuadrantRuns.mp I.2).1
    rw [mem_dangerousRuns] at hI
    exact hw.trans ((gridPoint_mono hn)
      (Nat.add_le_add_right hI.1 1))
  · exact Or.inl ⟨runBadWitness_lt I, right_endpoint_ge hn hhalf I⟩

private noncomputable def leftContact {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (I : QuadrantRun n t γ) : ℝ :=
  Classical.choose (exists_left_contact hn hzero I)

private noncomputable def rightContact {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (I : QuadrantRun n t γ) : ℝ :=
  Classical.choose (exists_right_contact hn hhalf I)

private theorem leftContact_spec {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (I : QuadrantRun n t γ) :
    leftContact hn hzero I ∈
        Icc (gridPoint n I.1.1) (runBadWitness I) ∧
      |evenCosine t (leftContact hn hzero I)| = threshold n γ :=
  Classical.choose_spec (exists_left_contact hn hzero I)

private theorem rightContact_spec {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (I : QuadrantRun n t γ) :
    rightContact hn hhalf I ∈
        Icc (runBadWitness I) (gridPoint n (I.1.2 + 1)) ∧
      |evenCosine t (rightContact hn hhalf I)| = threshold n γ :=
  Classical.choose_spec (exists_right_contact hn hhalf I)

private theorem leftContact_lt_witness {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (I : QuadrantRun n t γ) :
    leftContact hn hzero I < runBadWitness I := by
  have hs := leftContact_spec hn hzero I
  refine hs.1.2.lt_of_ne ?_
  intro heq
  have hv := hs.2
  rw [heq] at hv
  exact (runBadWitness_lt I).ne hv

private theorem witness_lt_rightContact {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (I : QuadrantRun n t γ) :
    runBadWitness I < rightContact hn hhalf I := by
  have hs := rightContact_spec hn hhalf I
  refine hs.1.1.lt_of_ne ?_
  intro heq
  have hv := hs.2
  rw [← heq] at hv
  exact (runBadWitness_lt I).ne hv

private noncomputable def pairedContact {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|) :
    QuadrantRun n t γ × Fin 2 → ℝ
  | (I, k) => if (k : ℕ) = 0 then leftContact hn hzero I else rightContact hn hhalf I

private theorem pairedContact_bounds {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (K : QuadrantRun n t γ) (k : Fin 2) :
    gridPoint n K.1.1 ≤ pairedContact hn hzero hhalf (K, k) ∧
    pairedContact hn hzero hhalf (K, k) ≤
      gridPoint n (K.1.2 + 1) := by
  by_cases hk : (k : ℕ) = 0
  · simp only [pairedContact, ite_eq_left hk]
    refine ⟨(leftContact_spec hn hzero K).1.1, ?_⟩
    have hrun := mem_dangerousRuns.mp (mem_firstQuadrantRuns.mp K.2).1
    exact (leftContact_spec hn hzero K).1.2.trans <|
      (runBadWitness_mem K).2.trans <|
        (gridPoint_mono hn) (Nat.add_le_add_right hrun.1 1)
  · simp only [pairedContact, ite_eq_right hk]
    have hleft := (runBadWitness_mem K).1
    exact ⟨hleft.trans (rightContact_spec hn hhalf K).1.1,
      (rightContact_spec hn hhalf K).1.2⟩

private theorem pairedContact_level {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (K : QuadrantRun n t γ) (k : Fin 2) :
    |evenCosine t (pairedContact hn hzero hhalf (K, k))| =
      threshold n γ := by
  by_cases hk : (k : ℕ) = 0
  · simpa only [pairedContact, ite_eq_left hk] using (leftContact_spec hn hzero K).2
  · simpa only [pairedContact, ite_eq_right hk] using (rightContact_spec hn hhalf K).2

private theorem pairedContact_injective {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|) :
    Function.Injective (pairedContact hn hzero hhalf) := by
  rintro ⟨I, i⟩ ⟨J, j⟩ hij
  have contact_bounds (K : QuadrantRun n t γ) (k : Fin 2) :
      gridPoint n K.1.1 ≤ pairedContact hn hzero hhalf (K, k) ∧
      pairedContact hn hzero hhalf (K, k) ≤
        gridPoint n (K.1.2 + 1) := by
    by_cases hk : (k : ℕ) = 0
    · simp only [pairedContact, ite_eq_left hk]
      have hspec := leftContact_spec hn hzero K
      refine ⟨hspec.1.1, ?_⟩
      have hrun := mem_dangerousRuns.mp (mem_firstQuadrantRuns.mp K.2).1
      exact (leftContact_spec hn hzero K).1.2.trans <|
        (runBadWitness_mem K).2.trans <|
          (gridPoint_mono hn) (Nat.add_le_add_right hrun.1 1)
    · simp only [pairedContact, ite_eq_right hk]
      exact ⟨(runBadWitness_mem K).1.trans (rightContact_spec hn hhalf K).1.1,
        (rightContact_spec hn hhalf K).1.2⟩
  have hIJ : I = J := by
    apply Subtype.ext
    rcases lt_trichotomy I.1.1 J.1.1 with hlt | heq | hgt
    · have hI := (mem_firstQuadrantRuns.mp I.2).1
      have hJ := (mem_firstQuadrantRuns.mp J.2).1
      have hbc : I.1.2 < J.1.1 := by
        by_contra hnot
        have hmaxI := (mem_dangerousRuns.mp hI)
        have hmaxJ := (mem_dangerousRuns.mp hJ)
        have hJpos : 0 < J.1.1 := by omega
        have hpred : J.1.1 - 1 ≥ I.1.1 := by omega
        have hpred_le : J.1.1 - 1 ≤ I.1.2 := by omega
        have hbad := hmaxI.2.2.1 (J.1.1 - 1)
          (Finset.mem_range.mpr (hpred_le.trans_lt hmaxI.2.1)) hpred hpred_le
        exact hmaxJ.2.2.2.1.resolve_left (Nat.ne_of_gt hJpos) hbad
      have hsep := dangerousRuns_separated hI hJ hbc
      have hidx : I.1.2 + 1 < J.1.1 := by
        calc
          I.1.2 + 1 < (I.1.2 + 1) + 1 := Nat.lt_succ_self _
          _ ≤ J.1.1 := by simpa [Nat.add_assoc] using hsep
      have hgrid : gridPoint n (I.1.2 + 1) <
          gridPoint n J.1.1 :=
        gridPoint_strictMono hn hidx
      have hi := pairedContact_bounds hn hzero hhalf I i
      have hj := pairedContact_bounds hn hzero hhalf J j
      rw [hij] at hi
      linarith
    · have hmaxI := mem_dangerousRuns.mp (mem_firstQuadrantRuns.mp I.2).1
      have hmaxJ := mem_dangerousRuns.mp (mem_firstQuadrantRuns.mp J.2).1
      exact IsMaximalBadRun.eq_of_start_eq hmaxI hmaxJ heq
    · have hI := (mem_firstQuadrantRuns.mp I.2).1
      have hJ := (mem_firstQuadrantRuns.mp J.2).1
      have hdc : J.1.2 < I.1.1 := by
        by_contra hnot
        have hmaxI := (mem_dangerousRuns.mp hI)
        have hmaxJ := (mem_dangerousRuns.mp hJ)
        have hIpos : 0 < I.1.1 := by omega
        have hpred : I.1.1 - 1 ≥ J.1.1 := by omega
        have hpred_le : I.1.1 - 1 ≤ J.1.2 := by omega
        have hbad := hmaxJ.2.2.1 (I.1.1 - 1)
          (Finset.mem_range.mpr (hpred_le.trans_lt hmaxJ.2.1)) hpred hpred_le
        exact hmaxI.2.2.2.1.resolve_left (Nat.ne_of_gt hIpos) hbad
      have hsep := dangerousRuns_separated hJ hI hdc
      have hidx : J.1.2 + 1 < I.1.1 := by
        calc
          J.1.2 + 1 < (J.1.2 + 1) + 1 := Nat.lt_succ_self _
          _ ≤ I.1.1 := by simpa [Nat.add_assoc] using hsep
      have hgrid : gridPoint n (J.1.2 + 1) <
          gridPoint n I.1.1 :=
        gridPoint_strictMono hn hidx
      have hi := pairedContact_bounds hn hzero hhalf I i
      have hj := pairedContact_bounds hn hzero hhalf J j
      rw [hij] at hi
      linarith
  subst J
  congr 1
  by_contra hne
  have hfin : ((i : ℕ) = 0 ∧ (j : ℕ) ≠ 0) ∨
      ((i : ℕ) ≠ 0 ∧ (j : ℕ) = 0) := by
    omega
  rcases hfin with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · simp only [pairedContact, ite_eq_left hi, ite_eq_right hj] at hij
    exact (leftContact_lt_witness hn hzero I).trans
      (witness_lt_rightContact hn hhalf I) |>.ne hij
  · simp only [pairedContact, ite_eq_right hi, ite_eq_left hj] at hij
    exact (leftContact_lt_witness hn hzero I).trans
      (witness_lt_rightContact hn hhalf I) |>.ne hij.symm

private noncomputable def absoluteLevelRoots
    (q : Polynomial ℝ) (level : ℝ) : Finset ℝ :=
  (q - Polynomial.C level).roots.toFinset ∪
    (q - Polynomial.C (-level)).roots.toFinset

private theorem card_absoluteLevelRoots_le
    (q : Polynomial ℝ) (level : ℝ) :
    (absoluteLevelRoots q level).card ≤ 2 * q.natDegree := by
  have hplus : (q - Polynomial.C level).roots.toFinset.card ≤ q.natDegree :=
    (Multiset.toFinset_card_le _).trans <|
      (card_roots' _).trans <|
        (natDegree_sub_le _ _).trans <| by
          simp only [max_le_iff]
          exact ⟨le_rfl, by simp⟩
  have hminus : (q - Polynomial.C (-level)).roots.toFinset.card ≤ q.natDegree :=
    (Multiset.toFinset_card_le _).trans <|
      (card_roots' _).trans <|
        (natDegree_sub_le _ _).trans <| by
          simp only [max_le_iff]
          exact ⟨le_rfl, by simp⟩
  calc
    (absoluteLevelRoots q level).card ≤
        (q - Polynomial.C level).roots.toFinset.card +
          (q - Polynomial.C (-level)).roots.toFinset.card :=
      card_union_le _ _
    _ ≤ q.natDegree + q.natDegree := Nat.add_le_add hplus hminus
    _ = 2 * q.natDegree := by omega

private theorem eval_mem_absoluteLevelRoots
    {q : Polynomial ℝ} {level x : ℝ}
    (hlevel : 0 ≤ level)
    (hplus : q - Polynomial.C level ≠ 0)
    (hminus : q - Polynomial.C (-level) ≠ 0)
    (hx : |q.eval x| = level) :
    x ∈ absoluteLevelRoots q level := by
  rw [abs_eq hlevel] at hx
  rw [absoluteLevelRoots, Finset.mem_union]
  rcases hx with hx | hx
  · left
    rw [Multiset.mem_toFinset, mem_roots hplus, Polynomial.IsRoot.def]
    simp [hx]
  · right
    rw [Multiset.mem_toFinset, mem_roots hminus, Polynomial.IsRoot.def]
    simp [hx]

theorem card_firstQuadrantRuns_le_polynomial_degree
    {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hlevel : 0 ≤ threshold n γ)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (q : Polynomial ℝ)
    (hq : ∀ x, q.eval (cos (2 * x)) = evenCosine t x)
    (hplus : q - Polynomial.C (threshold n γ) ≠ 0)
    (hminus : q - Polynomial.C (-threshold n γ) ≠ 0) :
    (firstQuadrantRuns n t γ).card ≤ q.natDegree := by
  let roots := absoluteLevelRoots q (threshold n γ)
  let f : QuadrantRun n t γ × Fin 2 → ↑roots := fun p ↦
    ⟨cos (2 * pairedContact hn hzero hhalf p), by
      apply eval_mem_absoluteLevelRoots hlevel hplus hminus
      rw [hq]
      exact pairedContact_level hn hzero hhalf p.1 p.2⟩
  have hcos_inj : Set.InjOn (fun x : ℝ ↦ cos (2 * x))
      (Icc 0 (π / 2)) := by
    intro x hx y hy hxy
    have h2x : 2 * x ∈ Icc (0 : ℝ) π := by
      constructor
      · exact mul_nonneg (by norm_num) hx.1
      · calc
          2 * x ≤ 2 * (π / 2) := mul_le_mul_of_nonneg_left hx.2 (by norm_num)
          _ = π := by ring
    have h2y : 2 * y ∈ Icc (0 : ℝ) π := by
      constructor
      · exact mul_nonneg (by norm_num) hy.1
      · calc
          2 * y ≤ 2 * (π / 2) := mul_le_mul_of_nonneg_left hy.2 (by norm_num)
          _ = π := by ring
    have := Real.injOn_cos h2x h2y hxy
    linarith
  have hf : Function.Injective f := by
    intro p r hpr
    apply pairedContact_injective hn hzero hhalf
    apply hcos_inj
    · constructor
      · exact (show 0 ≤ gridPoint n p.1.1.1 by
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) pi_pos.le)
            (Nat.cast_nonneg _)).trans
          (pairedContact_bounds hn hzero hhalf p.1 p.2).1
      · have hp := (mem_firstQuadrantRuns.mp p.1.2).2
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hcast : (2 : ℝ) * ((p.1.1.2 + 1 : ℕ) : ℝ) ≤ n := by
          exact_mod_cast hp
        apply (pairedContact_bounds hn hzero hhalf p.1 p.2).2.trans
        simp only [gridPoint]
        apply (div_le_iff₀ hnR).2
        nlinarith [pi_pos]
    · constructor
      · exact (show 0 ≤ gridPoint n r.1.1.1 by
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) pi_pos.le)
            (Nat.cast_nonneg _)).trans
          (pairedContact_bounds hn hzero hhalf r.1 r.2).1
      · have hr := (mem_firstQuadrantRuns.mp r.1.2).2
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hcast : (2 : ℝ) * ((r.1.1.2 + 1 : ℕ) : ℝ) ≤ n := by
          exact_mod_cast hr
        apply (pairedContact_bounds hn hzero hhalf r.1 r.2).2.trans
        simp only [gridPoint]
        apply (div_le_iff₀ hnR).2
        nlinarith [pi_pos]
    · exact Subtype.ext_iff.mp hpr
  have hcard := Fintype.card_le_of_injective f hf
  have hrootcard : roots.card ≤ 2 * q.natDegree :=
    card_absoluteLevelRoots_le q (threshold n γ)
  have htwice : 2 * (firstQuadrantRuns n t γ).card ≤ 2 * q.natDegree := by
    calc
      2 * (firstQuadrantRuns n t γ).card = Fintype.card (QuadrantRun n t γ × Fin 2) := by
        simp [Fintype.card_prod, mul_comm]
      _ ≤ Fintype.card ↑roots := hcard
      _ = roots.card := card_coe _
      _ ≤ 2 * q.natDegree := hrootcard
  omega

theorem card_firstQuadrantRuns_le_parameterNumerator_of_polynomial
    {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hlevel : 0 ≤ threshold n γ)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|)
    (q : Polynomial ℝ)
    (hq : ∀ x, q.eval (cos (2 * x)) = evenCosine t x)
    (hplus : q - Polynomial.C (threshold n γ) ≠ 0)
    (hminus : q - Polynomial.C (-threshold n γ) ≠ 0)
    (hdegree : q.natDegree ≤ parameterNumerator t) :
    (firstQuadrantRuns n t γ).card ≤ parameterNumerator t :=
  (card_firstQuadrantRuns_le_polynomial_degree hn hlevel hzero hhalf q hq hplus hminus).trans
    hdegree

theorem card_firstQuadrantRuns_le_parameterNumerator
    {n t : ℕ} {γ : ℝ}
    (hn : 0 < n)
    (hlevel : 0 ≤ threshold n γ)
    (hzero : threshold n γ ≤ |evenCosine t 0|)
    (hhalf : threshold n γ ≤ |evenCosine t (π / 2)|) :
    (firstQuadrantRuns n t γ).card ≤ parameterNumerator t := by
  apply card_firstQuadrantRuns_le_parameterNumerator_of_polynomial
    hn hlevel hzero hhalf (evenChebyshev t)
  · exact eval_evenChebyshev t
  · exact evenChebyshev_sub_C_ne_zero t _
  · exact evenChebyshev_sub_C_ne_zero t _
  · exact natDegree_evenChebyshev_le t

end

end CosineConstruction

end

section

open Filter

def IsSign (a : ℂ) : Prop := a = 1 ∨ a = -1

def IsLittlewood (n : ℕ) (p : Polynomial ℂ) : Prop :=
  p.degree = n ∧ ∀ i ≤ n, IsSign (p.coeff i)

noncomputable def ofCoeffs (n : ℕ) (a : Fin (n + 1) → ℂ) : Polynomial ℂ :=
  ∑ i : Fin (n + 1), monomial (i : ℕ) (a i)

theorem coeff_ofCoeffs_of_le (n i : ℕ) (a : Fin (n + 1) → ℂ) (hi : i ≤ n) :
    (ofCoeffs n a).coeff i = a ⟨i, Nat.lt_succ_iff.mpr hi⟩ := by
  classical
  change lcoeff ℂ i
      (∑ j : Fin (n + 1), monomial (j : ℕ) (a j)) = _
  rw [map_sum]
  rw [sum_eq_single ⟨i, Nat.lt_succ_iff.mpr hi⟩]
  · simp
  · intro j _ hj
    simp only [lcoeff_apply, coeff_monomial]
    rw [ite_eq_right]
    intro hji
    apply hj
    exact Fin.ext hji
  · simp

theorem coeff_ofCoeffs_of_lt (n i : ℕ) (a : Fin (n + 1) → ℂ) (hi : n < i) :
    (ofCoeffs n a).coeff i = 0 := by
  classical
  change lcoeff ℂ i
      (∑ j : Fin (n + 1), monomial (j : ℕ) (a j)) = 0
  rw [map_sum]
  apply sum_eq_zero
  intro j _
  simp only [lcoeff_apply, coeff_monomial]
  rw [ite_eq_right]
  exact ne_of_lt ((Nat.le_of_lt_succ j.isLt).trans_lt hi)

theorem eval_ofCoeffs (n : ℕ) (a : Fin (n + 1) → ℂ) (z : ℂ) :
    (ofCoeffs n a).eval z = ∑ i, a i * z ^ (i : ℕ) := by
  classical
  simpa [ofCoeffs] using eval_finsetSum (Finset.univ : Finset (Fin (n + 1)))
    (fun i : Fin (n + 1) ↦ monomial (i : ℕ) (a i)) z

theorem degree_ofCoeffs (n : ℕ) (a : Fin (n + 1) → ℂ) (ha : a ⟨n, Nat.lt_succ_self n⟩ ≠ 0) :
    (ofCoeffs n a).degree = n := by
  apply degree_eq_of_le_of_coeff_ne_zero
  · rw [degree_le_iff_coeff_zero]
    intro m hm
    exact coeff_ofCoeffs_of_lt n m a (by exact_mod_cast hm)
  · simpa [coeff_ofCoeffs_of_le n n a le_rfl] using ha

theorem isLittlewood_ofCoeffs (n : ℕ) (a : Fin (n + 1) → ℂ)
    (ha : ∀ i, IsSign (a i)) : IsLittlewood n (ofCoeffs n a) := by
  constructor
  · apply degree_ofCoeffs
    rcases ha ⟨n, Nat.lt_succ_self n⟩ with h | h <;> simp [h]
  · intro i hi
    rw [coeff_ofCoeffs_of_le n i a hi]
    exact ha ⟨i, Nat.lt_succ_iff.mpr hi⟩

def HasFlatBounds (δ Δ : ℝ) (n : ℕ) (p : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 →
    δ * sqrt n ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ Δ * sqrt n

end

section

open Filter

noncomputable section

def InFundamentalAngle (θ : ℝ) : Prop :=
  θ ∈ Set.Icc (-π / 2) (3 * π / 2)

def oneTail (base r : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range r, monomial (base + 1 + j) 1

theorem coeff_oneTail (base r i : ℕ) :
    (oneTail base r).coeff i =
      if base < i ∧ i ≤ base + r then 1 else 0 := by
  classical
  change lcoeff ℂ i
      (∑ j ∈ Finset.range r, monomial (base + 1 + j) 1) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_monomial]
  by_cases hi : base < i ∧ i ≤ base + r
  · rw [ite_eq_left hi]
    have hj : i - (base + 1) < r := by omega
    rw [sum_eq_single (i - (base + 1))]
    · have heq : base + 1 + (i - (base + 1)) = i := by omega
      simp [heq]
    · intro b hb hne
      rw [ite_eq_right]
      intro heq
      apply hne
      omega
    · simp [hj]
  · rw [ite_eq_right hi]
    apply sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    intro heq
    apply hi
    simp only [Finset.mem_range] at hj
    omega

def appendOnes (base r : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p + oneTail base r

theorem coeff_appendOnes_of_le {base r i : ℕ} {p : Polynomial ℂ}
    (hi : i ≤ base) :
    (appendOnes base r p).coeff i = p.coeff i := by
  rw [appendOnes, coeff_add, coeff_oneTail]
  simp [show ¬base < i by omega]

theorem coeff_appendOnes_of_lt_le {base r i : ℕ} {p : Polynomial ℂ}
    (hp : p.degree = base) (hlo : base < i) (hhi : i ≤ base + r) :
    (appendOnes base r p).coeff i = 1 := by
  rw [appendOnes, coeff_add, coeff_oneTail, ite_eq_left ⟨hlo, hhi⟩]
  have hpzero : p.coeff i = 0 := by
    apply coeff_eq_zero_of_degree_lt
    rw [hp]
    exact_mod_cast hlo
  rw [hpzero, zero_add]

theorem degree_appendOnes {base r : ℕ} {p : Polynomial ℂ}
    (hp : p.degree = base) :
    (appendOnes base r p).degree = base + r := by
  apply degree_eq_of_le_of_coeff_ne_zero (n := base + r)
  · rw [degree_le_iff_coeff_zero]
    intro i hi
    have hisum : base + r < i := by exact_mod_cast hi
    rw [appendOnes, coeff_add, coeff_oneTail]
    have hibase : base < i := by omega
    have htail : ¬(base < i ∧ i ≤ base + r) := by omega
    rw [ite_eq_right htail]
    simp only [add_zero]
    apply coeff_eq_zero_of_degree_lt
    rw [hp]
    exact_mod_cast hibase
  · by_cases hr : r = 0
    · subst r
      simpa only [Nat.add_zero, appendOnes, oneTail, Finset.range_zero,
        Finset.sum_empty, add_zero] using
        (show p.coeff base ≠ 0 by
          apply Polynomial.coeff_ne_zero_of_eq_degree hp)
    · rw [coeff_appendOnes_of_lt_le hp (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hr)) le_rfl]
      norm_num

theorem isLittlewood_appendOnes {base r : ℕ} {p : Polynomial ℂ}
    (hp : IsLittlewood base p) :
    IsLittlewood (base + r) (appendOnes base r p) := by
  constructor
  · exact degree_appendOnes hp.1
  · intro i hi
    by_cases hibase : i ≤ base
    · rw [coeff_appendOnes_of_le hibase]
      exact hp.2 i hibase
    · rw [coeff_appendOnes_of_lt_le hp.1 (Nat.lt_of_not_ge hibase) hi]
      exact Or.inl rfl

theorem eval_oneTail (base r : ℕ) (z : ℂ) :
    (oneTail base r).eval z = ∑ j ∈ Finset.range r, z ^ (base + 1 + j) := by
  simp [oneTail, eval_finsetSum, eval_monomial]

theorem norm_eval_oneTail_le {base r : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(oneTail base r).eval z‖ ≤ r := by
  rw [eval_oneTail]
  calc
    ‖∑ j ∈ Finset.range r, z ^ (base + 1 + j)‖ ≤
        ∑ j ∈ Finset.range r, ‖z ^ (base + 1 + j)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.range r, (1 : ℝ) := by
      apply sum_congr rfl
      intro j hj
      simp [norm_pow, hz]
    _ = r := by simp

theorem norm_eval_appendOnes_upper {base r : ℕ} {p : Polynomial ℂ}
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(appendOnes base r p).eval z‖ ≤ ‖p.eval z‖ + r := by
  rw [appendOnes, eval_add]
  calc
    ‖p.eval z + (oneTail base r).eval z‖ ≤
        ‖p.eval z‖ + ‖(oneTail base r).eval z‖ := norm_add_le _ _
    _ ≤ ‖p.eval z‖ + r := by
      gcongr
      exact norm_eval_oneTail_le hz

theorem norm_eval_appendOnes_lower {base r : ℕ} {p : Polynomial ℂ}
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval z‖ - r ≤ ‖(appendOnes base r p).eval z‖ := by
  have htri : ‖p.eval z‖ ≤
      ‖(appendOnes base r p).eval z‖ + ‖(oneTail base r).eval z‖ := by
    calc
      ‖p.eval z‖ =
          ‖(appendOnes base r p).eval z - (oneTail base r).eval z‖ := by
            congr 1
            simp [appendOnes]
      _ ≤ _ := norm_sub_le _ _
  linarith [norm_eval_oneTail_le (base := base) (r := r) hz]

structure CenteredPairedInput (n : ℕ) where
  coeff : Fin (4 * n + 1) → ℂ
  coeff_isSign : ∀ j, IsSign (coeff j)
  cosine : ℝ → ℝ
  evenSine : ℝ → ℝ
  oddSine : ℝ → ℝ
  dangerous : ℝ → Prop
  eval_eq : ∀ θ,
    (ofCoeffs (4 * n) coeff).eval (unitPoint θ) =
      unitPoint θ ^ (2 * n) *
        assembledValue (cosine θ) (evenSine θ) (oddSine θ)
  cosine_upper : ∀ θ, |cosine θ| ≤ sqrt n
  evenSine_upper : ∀ θ, |evenSine θ| ≤ 6 * sqrt n
  oddSine_upper : ∀ θ, |oddSine θ| ≤ 2 ^ 10 * sqrt n
  cosine_lower_off_dangerous : ∀ θ, InFundamentalAngle θ →
    ¬ dangerous θ →
    (1 / 2 ^ 160 : ℝ) * sqrt n + 1 ≤ 2 * |cosine θ|
  oddSine_lower_on_dangerous : ∀ θ, InFundamentalAngle θ →
    dangerous θ →
    10 * sqrt n ≤ |oddSine θ|

def CenteredPairedInput.polynomial {n : ℕ} (A : CenteredPairedInput n) :
    Polynomial ℂ :=
  ofCoeffs (4 * n) A.coeff

theorem CenteredPairedInput.isLittlewood {n : ℕ}
    (A : CenteredPairedInput n) : IsLittlewood (4 * n) A.polynomial :=
  isLittlewood_ofCoeffs (4 * n) A.coeff A.coeff_isSign

theorem CenteredPairedInput.norm_eval_eq {n : ℕ}
    (A : CenteredPairedInput n) (θ : ℝ) :
    ‖A.polynomial.eval (unitPoint θ)‖ =
      ‖assembledValue (A.cosine θ) (A.evenSine θ) (A.oddSine θ)‖ := by
  rw [CenteredPairedInput.polynomial, A.eval_eq, norm_mul, norm_pow,
    norm_unitPoint, one_pow, one_mul]

theorem CenteredPairedInput.flat_on_parametrized_circle {n : ℕ}
    (hn : 1 ≤ n) (A : CenteredPairedInput n) (θ : ℝ)
    (hθ : InFundamentalAngle θ) :
    (1 / 2 ^ 160 : ℝ) * sqrt n ≤
        ‖A.polynomial.eval (unitPoint θ)‖ ∧
      ‖A.polynomial.eval (unitPoint θ)‖ ≤
        2 ^ 12 * sqrt n := by
  rw [A.norm_eval_eq]
  constructor
  · by_cases hdanger : A.dangerous θ
    · have hbig := eight_sqrt_le_norm_assembledValue_of_odd_sine
          (c := A.cosine θ)
          (A.evenSine_upper θ)
          (A.oddSine_lower_on_dangerous θ hθ hdanger)
      have hsqrt : 0 ≤ sqrt n := sqrt_nonneg _
      norm_num at hbig ⊢
      nlinarith
    · have hcos := two_mul_abs_sub_one_le_norm_assembledValue
          (A.cosine θ) (A.evenSine θ) (A.oddSine θ)
      have hlower := A.cosine_lower_off_dangerous θ hθ hdanger
      norm_num at hlower ⊢
      linarith
  · exact norm_assembledValue_le_two_pow_twelve_sqrt hn
      (A.cosine_upper θ) (A.evenSine_upper θ) (A.oddSine_upper θ)

@[simp] theorem unitPoint_add_two_pi (θ : ℝ) :
    unitPoint (θ + 2 * π) = unitPoint θ := by
  unfold unitPoint
  rw [show (((θ + 2 * π : ℝ) : ℂ) * Complex.I) =
      (θ : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I by
        push_cast
        ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem exists_fundamental_unitPoint_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, InFundamentalAngle θ ∧ unitPoint θ = z := by
  let a := z.arg
  have haLower : -π < a := Complex.neg_pi_lt_arg z
  have haUpper : a ≤ π := Complex.arg_le_pi z
  have haPoint : unitPoint a = z := by
    calc
      unitPoint a = Complex.exp ((a : ℂ) * Complex.I) := rfl
      _ = ‖z‖ * Complex.exp ((a : ℂ) * Complex.I) := by rw [hz]; simp
      _ = z := Complex.norm_mul_exp_arg_mul_I z
  by_cases ha : -π / 2 ≤ a
  · refine ⟨a, ⟨ha, ?_⟩, haPoint⟩
    nlinarith [pi_pos]
  · refine ⟨a + 2 * π, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [pi_pos]
    · nlinarith [lt_of_not_ge ha]
    · rw [unitPoint_add_two_pi]
      exact haPoint

theorem CenteredPairedInput.flat_on_circle {n : ℕ}
    (hn : 1 ≤ n) (A : CenteredPairedInput n) :
    ∀ z : ℂ, ‖z‖ = 1 →
      (1 / 2 ^ 160 : ℝ) * sqrt n ≤ ‖A.polynomial.eval z‖ ∧
      ‖A.polynomial.eval z‖ ≤ 2 ^ 12 * sqrt n := by
  intro z hz
  obtain ⟨θ, hθ, rfl⟩ :=
    exists_fundamental_unitPoint_of_norm_eq_one hz
  exact A.flat_on_parametrized_circle hn θ hθ

private theorem sqrt_sixteen_mul (n : ℕ) :
    sqrt (16 * (n : ℝ)) = 4 * sqrt n := by
  rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 16)]
  norm_num

private theorem sqrt_mono_nat {a b : ℕ} (h : a ≤ b) :
    sqrt a ≤ sqrt b :=
  sqrt_le_sqrt (by exact_mod_cast h)

theorem extend_centered_to_degree (d : ℕ)
    (hn : 1 ≤ d / 4) (A : CenteredPairedInput (d / 4))
    (habsorb : 3 ≤ (1 / 2 ^ 163 : ℝ) * sqrt d) :
    ∃ p : Polynomial ℂ, IsLittlewood d p ∧
      HasFlatBounds (1 / 2 ^ 163) (2 ^ 13) d p := by
  let n := d / 4
  let r := d % 4
  let q := A.polynomial
  let p := appendOnes (4 * n) r q
  have hr : r ≤ 3 := by
    dsimp [r]
    omega
  have hdecomp : 4 * n + r = d := by
    dsimp [n, r]
    omega
  have hqLittlewood : IsLittlewood (4 * n) q := by
    exact A.isLittlewood
  have hpLittlewood : IsLittlewood d p := by
    rw [← hdecomp]
    exact isLittlewood_appendOnes hqLittlewood
  refine ⟨p, hpLittlewood, ?_⟩
  intro z hz
  have hqflat := A.flat_on_circle hn z hz
  have hnle : n ≤ d := by
    dsimp [n]
    omega
  have hdle : d ≤ 16 * n := by
    rw [← hdecomp]
    omega
  have hsqrt_nd : sqrt n ≤ sqrt d := sqrt_mono_nat hnle
  have hsqrt_dn : sqrt d ≤ 4 * sqrt n := by
    calc
      sqrt d ≤ sqrt (16 * (n : ℝ)) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using sqrt_mono_nat hdle
      _ = 4 * sqrt n := sqrt_sixteen_mul n
  have hsqrt_nonneg : 0 ≤ sqrt d := sqrt_nonneg _
  have hsqrt_three : 3 ≤ sqrt d := by
    have hfactor : (1 / 2 ^ 163 : ℝ) ≤ 1 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right hfactor hsqrt_nonneg]
  constructor
  · have htail := norm_eval_appendOnes_lower
        (base := 4 * n) (r := r) (p := q) hz
    change ‖q.eval z‖ - (r : ℝ) ≤ ‖p.eval z‖ at htail
    have hrR : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    have hscale : (1 / 2 ^ 162 : ℝ) * sqrt d ≤
        (1 / 2 ^ 160 : ℝ) * sqrt n := by
      norm_num at ⊢
      nlinarith
    norm_num at hqflat habsorb ⊢
    nlinarith
  · have htail := norm_eval_appendOnes_upper
        (base := 4 * n) (r := r) (p := q) hz
    change ‖p.eval z‖ ≤ ‖q.eval z‖ + (r : ℝ) at htail
    have hrR : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    norm_num at hqflat ⊢
    nlinarith

def EventuallyCenteredPaired : Prop :=
  ∀ᶠ n : ℕ in atTop, Nonempty (CenteredPairedInput n)

private theorem eventually_absorb_three :
    ∀ᶠ d : ℕ in atTop,
      3 ≤ (1 / 2 ^ 163 : ℝ) * sqrt d := by
  have hsqrt : Filter.Tendsto (fun d : ℕ ↦ sqrt (d : ℝ))
      atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hscaled : Filter.Tendsto
      (fun d : ℕ ↦ (1 / 2 ^ 163 : ℝ) * sqrt d)
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hsqrt
  exact hscaled (eventually_ge_atTop 3)

theorem eventually_flat_of_eventually_centered
    (hcentered : EventuallyCenteredPaired) :
    ∀ᶠ d : ℕ in atTop, ∃ p : Polynomial ℂ,
      IsLittlewood d p ∧
      HasFlatBounds (1 / 2 ^ 163) (2 ^ 13) d p := by
  rw [EventuallyCenteredPaired, eventually_atTop] at hcentered
  obtain ⟨N, hN⟩ := hcentered
  filter_upwards [eventually_ge_atTop (4 * max N 1), eventually_absorb_three]
    with d hd habsorb
  have hnN : N ≤ d / 4 := by omega
  have hn1 : 1 ≤ d / 4 := by omega
  obtain ⟨A⟩ := hN (d / 4) hnN
  exact extend_centered_to_degree d hn1 A habsorb

end

end

section

namespace CosineConstruction

open Filter Set

noncomputable section

structure CosinePackage (n : ℕ) where
  t : ℕ
  γ : ℝ
  parameters : Parameters n t γ
  family : IntervalFamily n
  base_card : (family.base.card : ℝ) ≤ γ * n
  upper : ∀ θ, |evenCosine t θ| ≤ sqrt n
  lower : ∀ θ, InFundamentalAngle θ →
    ¬IsDangerous family θ →
      cosineDelta γ * sqrt n ≤ |evenCosine t θ|

theorem sevenCellProperty_of_parameters
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ) :
    SevenCellProperty n t γ := by
  apply sevenCellProperty_of_normalized_good hparam
  exact normalizedH_re_hasGoodCellInEverySeven t hparam.eta_pos hparam.eta_lt

theorem endpoint_threshold_bounds
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ) :
    threshold n γ ≤ |evenCosine t 0| ∧
      threshold n γ ≤ |evenCosine t (π / 2)| := by
  have hthreshold := threshold_lt_half_normalization hparam
  have hscale : 0 < sqrt (2 ^ (t + 1) : ℝ) := by positivity
  constructor
  · rw [evenCosine_eq_normalizedH]
    simp only [mul_zero]
    rw [normalizedH_re_zero_of_odd hparam.t_odd]
    simp only [abs_mul, abs_one, mul_one, abs_of_pos hscale]
    linarith
  · rw [evenCosine_eq_normalizedH]
    have harg : 2 * (evenT t : ℝ) * (π / 2) =
        (evenT t : ℝ) * π := by ring
    rw [harg, normalizedH_re_evenT_mul_pi_of_odd hparam.t_odd]
    simp only [abs_mul, abs_one, mul_one, abs_of_pos hscale]
    linarith

theorem suitableFamily_base_card_le
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ)
    (hseven : SevenCellProperty n t γ)
    (hgeom : GeometricCertificate n t γ) :
    ((suitableIntervalFamilyOfDangerousRuns hparam.n_pos hseven hgeom).base.card : ℝ) ≤
      γ * n := by
  have hend := endpoint_threshold_bounds hparam
  have hcard := card_firstQuadrantRuns_le_parameterNumerator hparam.n_pos
    (threshold_pos hparam.n_pos hparam.gamma_pos).le hend.1 hend.2
  rw [suitableFamily_base_card hparam.n_pos hseven hgeom]
  have hcardR : ((firstQuadrantRuns n t γ).card : ℝ) ≤
      parameterNumerator t := by exact_mod_cast hcard
  rwa [hparam.equation]

def cosinePackageOfParameters
    {n t : ℕ} {γ : ℝ} (hparam : Parameters n t γ) :
    CosinePackage n := by
  let hseven : SevenCellProperty n t γ :=
    sevenCellProperty_of_parameters hparam
  let hgeom : GeometricCertificate n t γ :=
    geometricCertificate_of_parameters hparam
  let F : IntervalFamily n :=
    suitableIntervalFamilyOfDangerousRuns hparam.n_pos hseven hgeom
  refine
    { t := t
      γ := γ
      parameters := hparam
      family := F
      base_card := ?_
      upper := ?_
      lower := ?_ }
  · simpa only [F] using suitableFamily_base_card_le hparam hseven hgeom
  · intro θ
    exact abs_evenCosine_le_sqrt_of_parameters hparam.toEvenParameters θ
  · intro θ hθ hout
    have hfirst : ∀ x ∈ Icc 0 (π / 2),
        ¬InBaseFamily F x → threshold n γ ≤ |evenCosine t x| := by
      intro x hx hbase
      apply le_of_not_gt
      intro hsmall
      apply hbase
      obtain ⟨I, hI, hxI⟩ :=
        low_point_covered_by_firstQuadrantIntervals hparam hx hsmall
      refine ⟨I, ?_, hxI⟩
      change I ∈ firstQuadrantIntervals n t γ
      exact hI
    have hlower := lower_on_fundamental_of_lower_off_base F hfirst θ
      (by simpa only [InFundamentalAngle] using hθ) hout
    simpa only [threshold] using hlower

theorem eventually_exists_cosinePackage :
    ∀ᶠ n : ℕ in atTop, Nonempty (CosinePackage n) := by
  filter_upwards [eventually_exists_parameters] with n hparam
  obtain ⟨t, γ, hparam⟩ := hparam
  exact ⟨cosinePackageOfParameters hparam⟩

end

end CosineConstruction

end

section

namespace OddSine


noncomputable section

def firstParameter (n N : ℕ) : ℝ :=
  14 * sqrt (log ((16 * n : ℕ) / (N : ℝ)))

private lemma firstColoring_ratio_ge
    {n N : ℕ} {γ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (hcard : (N : ℝ) ≤ γ * n) :
    (2 : ℝ) ^ 44 ≤ (16 * n : ℕ) / (N : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsmall : (N : ℝ) ≤ (n : ℝ) / 2 ^ 40 := by
    calc
      (N : ℝ) ≤ γ * n := hcard
      _ ≤ (1 / (2 : ℝ) ^ 40) * n :=
        mul_le_mul_of_nonneg_right hγ hnR.le
      _ = (n : ℝ) / 2 ^ 40 := by ring
  apply (le_div_iff₀ hNR).2
  push_cast
  norm_num at hsmall ⊢
  nlinarith

private lemma firstColoring_log_ratio_nonneg
    {n N : ℕ} {γ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (hcard : (N : ℝ) ≤ γ * n) :
    0 ≤ log ((16 * n : ℕ) / (N : ℝ)) := by
  apply log_nonneg
  exact (by norm_num : (1 : ℝ) ≤ 2 ^ 44).trans
    (firstColoring_ratio_ge hn hN hγ hcard)

private lemma log_ratio_div_ratio_le
    {n N : ℕ} {γ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (hcard : (N : ℝ) ≤ γ * n) :
    log ((16 * n : ℕ) / (N : ℝ)) /
        ((16 * n : ℕ) / (N : ℝ)) ≤
      (28 / 5 : ℝ) ^ 2 / 2 ^ 44 := by
  let q : ℝ := (16 * n : ℕ) / (N : ℝ)
  have hq : (2 : ℝ) ^ 44 ≤ q := firstColoring_ratio_ge hn hN hγ hcard
  have hexp : Real.exp 1 ≤ (2 : ℝ) ^ 44 := by
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hmono : log q / q ≤ log ((2 : ℝ) ^ 44) / (2 : ℝ) ^ 44 :=
    Real.log_div_self_antitoneOn hexp (hexp.trans hq) hq
  have hlog2 : log 2 ≤ (7 / 10 : ℝ) :=
    log_two_lt_d9.le.trans (by norm_num)
  have hlogpow : log ((2 : ℝ) ^ 44) ≤ 44 * (7 / 10 : ℝ) := by
    rw [Real.log_pow]
    nlinarith
  dsimp only [q] at hmono
  calc
    log ((16 * n : ℕ) / (N : ℝ)) /
          ((16 * n : ℕ) / (N : ℝ)) ≤
        log ((2 : ℝ) ^ 44) / (2 : ℝ) ^ 44 := hmono
    _ ≤ (28 / 5 : ℝ) ^ 2 / 2 ^ 44 := by
      apply div_le_div_of_nonneg_right (hlogpow.trans (by norm_num)) (by positivity)

private lemma sqrt_card_scale_le
    {n N : ℕ} {γ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (hcard : (N : ℝ) ≤ γ * n) :
    sqrt N * sqrt n / n ≤ (1 : ℝ) / 2 ^ 20 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNR : (0 : ℝ) ≤ N := by positivity
  have hsmall : (N : ℝ) ≤ (n : ℝ) / 2 ^ 40 := by
    calc
      (N : ℝ) ≤ γ * n := hcard
      _ ≤ (1 / (2 : ℝ) ^ 40) * n :=
        mul_le_mul_of_nonneg_right hγ hnR.le
      _ = (n : ℝ) / 2 ^ 40 := by ring
  have hsqrtn_sq : (sqrt n) ^ 2 = (n : ℝ) := sq_sqrt hnR.le
  have hsqrtN_sq : (sqrt N) ^ 2 = (N : ℝ) := sq_sqrt hNR
  have hscale_nonneg : 0 ≤ sqrt N * sqrt n / (n : ℝ) := by positivity
  have hsquare :
      (sqrt N * sqrt n / (n : ℝ)) ^ 2 = (N : ℝ) / n := by
    rw [div_pow, mul_pow, hsqrtN_sq, hsqrtn_sq]
    field_simp
  have htarget_nonneg : (0 : ℝ) ≤ 1 / 2 ^ 20 := by positivity
  have hratio : (N : ℝ) / n ≤ (1 : ℝ) / 2 ^ 40 := by
    apply (div_le_iff₀ hnR).2
    calc
      (N : ℝ) ≤ (n : ℝ) / 2 ^ 40 := hsmall
      _ = ((1 : ℝ) / 2 ^ 40) * n := by ring
  nlinarith [sq_nonneg
    (sqrt N * sqrt n / (n : ℝ) + (1 : ℝ) / 2 ^ 20)]

private lemma sqrt_log_mul_sqrt_card_scale_le
    {n N : ℕ} {γ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (hcard : (N : ℝ) ≤ γ * n) :
    sqrt (log ((16 * n : ℕ) / (N : ℝ))) *
        (sqrt N * sqrt n / n) ≤
      (28 / 5 : ℝ) / 2 ^ 20 := by
  let q : ℝ := (16 * n : ℕ) / (N : ℝ)
  let a : ℝ := sqrt N * sqrt n / n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hqpos : 0 < q := by
    dsimp [q]
    positivity
  have hlog : 0 ≤ log q := by
    dsimp only [q]
    exact firstColoring_log_ratio_nonneg hn hN hγ hcard
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hsqrta : a ^ 2 = 16 / q := by
    have hsqrtn_sq : (sqrt n) ^ 2 = (n : ℝ) := sq_sqrt hnR.le
    have hsqrtN_sq : (sqrt N) ^ 2 = (N : ℝ) := sq_sqrt hNR.le
    dsimp [a, q]
    rw [div_pow, mul_pow, hsqrtN_sq, hsqrtn_sq]
    push_cast
    field_simp
  have hquot := log_ratio_div_ratio_le hn hN hγ hcard
  change log q / q ≤ (28 / 5 : ℝ) ^ 2 / 2 ^ 44 at hquot
  have hsqrtlog_sq : (sqrt (log q)) ^ 2 = log q :=
    sq_sqrt hlog
  have hleft_nonneg : 0 ≤ sqrt (log q) * a := by positivity
  have hright_nonneg : (0 : ℝ) ≤ (28 / 5 : ℝ) / 2 ^ 20 := by positivity
  have hsquare :
      (sqrt (log q) * a) ^ 2 = 16 * (log q / q) := by
    rw [mul_pow, hsqrtlog_sq, hsqrta]
    field_simp
  nlinarith

theorem exp_neg_firstParameter_sq
    {n N : ℕ} {γ : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (hcard : (N : ℝ) ≤ γ * n) :
    Real.exp (-(firstParameter n N) ^ 2 / 196) =
      (N : ℝ) / (16 * n) := by
  have hlog := firstColoring_log_ratio_nonneg hn hN hγ hcard
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [firstParameter, mul_pow, sq_sqrt hlog]
  have hqpos : (0 : ℝ) < (16 * n : ℕ) / (N : ℝ) := by positivity
  rw [show -((14 : ℝ) ^ 2 * log ((16 * n : ℕ) / (N : ℝ))) / 196 =
      -log ((16 * n : ℕ) / (N : ℝ)) by ring]
  rw [Real.exp_neg, exp_log hqpos]
  push_cast
  field_simp

theorem firstColoringAdmissible_of_card_le
    {n : ℕ} (hn : 0 < n) (F : IntervalFamily n) {γ : ℝ}
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (hbase : 0 < F.base.card)
    (hcard : (F.base.card : ℝ) ≤ γ * n) :
    FirstColoringAdmissible F
      (fun _ ↦ firstParameter n F.base.card) := by
  classical
  apply firstColoringAdmissible_of_numeric hn
  · intro j
    exact mul_nonneg (by norm_num) (sqrt_nonneg _)
  · simp_rw [exp_neg_firstParameter_sq hn hbase hγ hcard]
    simp
    field_simp
    norm_num
  · intro j
    have hscale := sqrt_card_scale_le hn hbase hγ hcard
    have hlogscale :=
      sqrt_log_mul_sqrt_card_scale_le hn hbase hγ hcard
    have hpi : π ≤ (22 / 7 : ℝ) :=
      Real.pi_lt_d4.le.trans (by norm_num)
    rw [firstParameter]
    simp only [K_eq]
    have hnonneg :
        0 ≤ (14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
          (sqrt F.base.card * sqrt n / n) := by
      have hlog := firstColoring_log_ratio_nonneg hn hbase hγ hcard
      positivity
    calc
      (14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
          sqrt (Fintype.card ↥F.base) *
          (24 * 128 * π * sqrt n / n) =
        (24 * 128 * π) *
          ((14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
            (sqrt F.base.card * sqrt n / n)) := by
          simp only [card_coe]
          ring
      _ ≤ (24 * 128 * (22 / 7 : ℝ)) *
          ((14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
            (sqrt F.base.card * sqrt n / n)) := by
          gcongr
      _ ≤ (24 * 128 * (22 / 7 : ℝ)) *
          (14 * ((28 / 5 : ℝ) / 2 ^ 20) + 30 * ((1 : ℝ) / 2 ^ 20)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc
            (14 * sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) + 30) *
                (sqrt F.base.card * sqrt n / n) =
              14 * (sqrt (log ((16 * n : ℕ) / (F.base.card : ℝ))) *
                (sqrt F.base.card * sqrt n / n)) +
              30 * (sqrt F.base.card * sqrt n / n) := by ring
            _ ≤ 14 * ((28 / 5 : ℝ) / 2 ^ 20) +
                30 * ((1 : ℝ) / 2 ^ 20) := by gcongr
      _ ≤ 1 := by norm_num

theorem exists_intervalColoring_of_base_card_eq_zero
    {n : ℕ} (F : IntervalFamily n) (hbase : F.base.card = 0) :
    ∃ α : ↥F.base → ℝ,
      Discrepancy.IsSign α ∧
        ∀ j < n, |fourierTarget F α j| ≤ 1 := by
  classical
  have hempty : F.base = ∅ := Finset.card_eq_zero.mp hbase
  have hisEmpty : IsEmpty ↥F.base := Finset.isEmpty_coe_sort.mpr hempty
  let α : ↥F.base → ℝ := fun _ ↦ 1
  refine ⟨α, fun I ↦ Or.inl rfl, ?_⟩
  intro j hj
  simp [fourierTarget, hj]

end

end OddSine

end


end Erdos228
