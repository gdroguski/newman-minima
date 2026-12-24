-- Locally adapted from open-math-agents PR 3834 (commit 22725d2606ffd73f0208ed4d1039dbb8217b7358).
-- Changes for the Newman proof: use a local sign sum instead of FormalConjectures,
-- expose Bounds, and give the final theorem an explicit type and a new name.
-- Split into four modules for bounded memory, with Mathlib 4.35 compatibility edits.
import FlatKernel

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
open Kernel
open KernelNearGeometry
open KernelDistantClaim
open KernelMonotonicity

section

namespace KernelCertificate

open scoped Interval
open Set

noncomputable section

open OddSine

open scoped Classical

def normalizedTarget {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) : ℝ :=
  targetSine F α θ / (K * sqrt n)

private def clippedMagnitude (dangerous : Prop) [Decidable dangerous]
    (a : ℝ) : ℝ :=
  min 4 (max (if dangerous then 4 / 3 else 0) a)

private lemma clippedMagnitude_nonneg (dangerous : Prop) [Decidable dangerous]
    {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ clippedMagnitude dangerous a := by
  unfold clippedMagnitude
  apply le_min (by norm_num)
  exact le_max_of_le_right ha

private lemma clippedMagnitude_le_four (dangerous : Prop) [Decidable dangerous]
    (a : ℝ) :
    clippedMagnitude dangerous a ≤ 4 :=
  min_le_left _ _

private lemma four_thirds_le_clippedMagnitude {dangerous : Prop}
    [Decidable dangerous] {a : ℝ} (hdangerous : dangerous) :
    4 / 3 ≤ clippedMagnitude dangerous a := by
  unfold clippedMagnitude
  rw [ite_eq_left hdangerous]
  apply le_min (by norm_num)
  exact le_max_left _ _

private lemma abs_sub_clippedMagnitude_le {dangerous : Prop}
    [Decidable dangerous] {a : ℝ} (ha : 0 ≤ a)
    (haUpper : a ≤ 14 / 3)
    (haLower : dangerous → 2 / 3 ≤ a) :
    |a - clippedMagnitude dangerous a| ≤ 2 / 3 := by
  classical
  unfold clippedMagnitude
  by_cases hdangerous : dangerous
  · rw [ite_eq_left hdangerous]
    have halower := haLower hdangerous
    by_cases ha4 : a ≤ 4
    · rw [min_eq_right]
      · by_cases ha43 : 4 / 3 ≤ a
        · rw [max_eq_right ha43]
          norm_num
        · rw [max_eq_left (le_of_not_ge ha43)]
          rw [abs_of_nonpos]
          · linarith
          · linarith
      · exact max_le (by norm_num) ha4
    · have h4a : 4 ≤ max (4 / 3) a := by
        exact le_max_of_le_right (le_of_not_ge ha4)
      rw [min_eq_left h4a, abs_of_nonneg (sub_nonneg.2 (le_of_not_ge ha4))]
      linarith
  · rw [ite_eq_right hdangerous, max_eq_right ha]
    by_cases ha4 : a ≤ 4
    · rw [min_eq_right ha4]
      norm_num
    · rw [min_eq_left (le_of_not_ge ha4),
        abs_of_nonneg (sub_nonneg.2 (le_of_not_ge ha4))]
      linarith

private def clippedMain {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) : ℝ :=
  let m := clippedMagnitude (IsDangerous F θ)
    |normalizedTarget F α θ|
  if 0 ≤ normalizedTarget F α θ then m else -m

private def clippedError {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) : ℝ :=
  normalizedTarget F α θ - clippedMain F α θ

private lemma abs_clippedMain {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) :
    |clippedMain F α θ| =
      clippedMagnitude (IsDangerous F θ)
        |normalizedTarget F α θ| := by
  classical
  simp only [clippedMain]
  by_cases hv : 0 ≤ normalizedTarget F α θ
  · rw [ite_eq_left hv,
      abs_of_nonneg (clippedMagnitude_nonneg _ (abs_nonneg _))]
  · rw [ite_eq_right hv, abs_neg,
      abs_of_nonneg (clippedMagnitude_nonneg _ (abs_nonneg _))]

private lemma abs_clippedError {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) :
    |clippedError F α θ| =
      |(|normalizedTarget F α θ| -
        clippedMagnitude (IsDangerous F θ)
          |normalizedTarget F α θ|)| := by
  classical
  unfold clippedError clippedMain
  by_cases hv : 0 ≤ normalizedTarget F α θ
  · rw [ite_eq_left hv, abs_of_nonneg hv]
  · rw [ite_eq_right hv, abs_of_neg (lt_of_not_ge hv)]
    have heq : normalizedTarget F α θ +
        clippedMagnitude (IsDangerous F θ)
            (-normalizedTarget F α θ) =
          -(-normalizedTarget F α θ -
            clippedMagnitude (IsDangerous F θ)
              (-normalizedTarget F α θ)) := by ring
    rw [sub_neg_eq_add, heq, abs_neg]

noncomputable def kernelCertificate_of_normalized_bounds {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n)
    (α : ↥F.base → ℝ)
    (hlower : ∀ θ, IsDangerous F θ →
      2 / 3 ≤ |normalizedTarget F α θ|)
    (hupper : ∀ θ, |normalizedTarget F α θ| ≤ 14 / 3) :
    KernelCertificate F α := by
  classical
  refine
    { main := clippedMain F α
      error := clippedError F α
      decomposition := ?_
      main_lower := ?_
      main_upper := ?_
      error_bound := ?_ }
  · intro θ
    have hscale : K * sqrt n ≠ 0 := by
      apply mul_ne_zero
      · norm_num [K]
      · exact ne_of_gt (sqrt_pos.2 (by exact_mod_cast hn))
    rw [show clippedMain F α θ + clippedError F α θ =
        normalizedTarget F α θ by
      simp only [clippedError]
      ring]
    simp only [normalizedTarget]
    rw [mul_comm]
    exact (div_mul_cancel₀ _ hscale).symm
  · intro θ hθ
    rw [abs_clippedMain]
    exact four_thirds_le_clippedMagnitude hθ
  · intro θ
    rw [abs_clippedMain]
    exact clippedMagnitude_le_four _ _
  · intro θ
    rw [abs_clippedError]
    exact abs_sub_clippedMagnitude_le (abs_nonneg _)
      (hupper θ) (hlower θ)

theorem normalized_bounds_of_firstQuadrant {n : ℕ}
    (F : IntervalFamily n)
    (α : ↥F.base → ℝ)
    (hlower : ∀ θ ∈ Icc 0 (π / 2),
      IsDangerous F θ → 2 / 3 ≤ |normalizedTarget F α θ|)
    (hupper : ∀ θ ∈ Icc 0 (π / 2),
      |normalizedTarget F α θ| ≤ 14 / 3) :
    (∀ θ, IsDangerous F θ →
      2 / 3 ≤ |normalizedTarget F α θ|) ∧
    (∀ θ, |normalizedTarget F α θ| ≤ 14 / 3) := by
  constructor
  · intro θ hθ
    obtain ⟨I, hI, hmem | hmem | hmem | hmem⟩ := hθ
    · exact hlower θ
        ⟨(F.in_first_quadrant I hI).1.trans hmem.1,
          hmem.2.trans (F.in_first_quadrant I hI).2⟩
        ⟨I, hI, Or.inl hmem⟩
    · have hqmem : -θ ∈ Icc 0 (π / 2) :=
        ⟨(F.in_first_quadrant I hI).1.trans hmem.1,
          hmem.2.trans (F.in_first_quadrant I hI).2⟩
      have hqdanger : IsDangerous F (-θ) :=
        ⟨I, hI, Or.inl hmem⟩
      have hq := hlower (-θ) hqmem hqdanger
      simpa only [normalizedTarget, targetSine,
        oddSineSum_neg, abs_div, abs_neg] using hq
    · have hqmem : π - θ ∈ Icc 0 (π / 2) :=
        ⟨(F.in_first_quadrant I hI).1.trans hmem.1,
          hmem.2.trans (F.in_first_quadrant I hI).2⟩
      have hqdanger : IsDangerous F (π - θ) :=
        ⟨I, hI, Or.inl hmem⟩
      have hq := hlower (π - θ) hqmem hqdanger
      simpa only [normalizedTarget, targetSine,
        oddSineSum_pi_sub, abs_div] using hq
    · have hqmem : θ - π ∈ Icc 0 (π / 2) :=
        ⟨(F.in_first_quadrant I hI).1.trans hmem.1,
          hmem.2.trans (F.in_first_quadrant I hI).2⟩
      have hqdanger : IsDangerous F (θ - π) :=
        ⟨I, hI, Or.inl hmem⟩
      have hq := hlower (θ - π) hqmem hqdanger
      have heq : θ = (θ - π) + π := by ring
      rw [heq]
      simpa only [normalizedTarget, targetSine,
        oddSineSum_add_pi, abs_div, abs_neg] using hq
  · intro θ
    obtain ⟨θ', hθ', heq⟩ :=
      exists_firstQuadrant_abs_oddSineSum_eq n (fourierTarget F α) θ
    have hq := hupper θ' hθ'
    simp only [normalizedTarget, targetSine, abs_div] at hq ⊢
    rw [heq]
    exact hq

theorem exists_gridIndices_lt {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) (I : ↥F.base) :
    ∃ a b : ℤ, a < b ∧
      I.1.1 = (a : ℝ) * π / n ∧
      I.1.2 = (b : ℝ) * π / n := by
  obtain ⟨a, b, ha, hb⟩ := F.grid_endpoints I.1 I.property
  refine ⟨a, b, ?_, ha, hb⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hscalePos : 0 < π / (n : ℝ) := div_pos pi_pos hnR
  have hscaled : (a : ℝ) * (π / (n : ℝ)) <
      (b : ℝ) * (π / (n : ℝ)) := by
    simpa only [mul_div_assoc, ha, hb] using
      F.nondegenerate I.1 I.property
  have habR : (a : ℝ) < b := by
    nlinarith [hscalePos]
  exact_mod_cast habR

theorem principalIntegral_self_mem {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {θ : ℝ}
    (I : ↥F.base) (hθ : InInterval I.1 θ) :
    principalIntegral n I.1 θ ∈
      Icc ((4 : ℝ) / 3) 4 := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_gridIndices_lt hn F I
  have hshort : (b : ℝ) * π / n - (a : ℝ) * π / n ≤
      6 * π / n := by
    rw [← ha, ← hb]
    exact F.short I.1 I.property
  have hθ' : θ ∈ Icc ((a : ℝ) * π / n)
      ((b : ℝ) * π / n) := by
    change θ ∈ Icc I.1.1 I.1.2 at hθ
    simpa only [← ha, ← hb] using hθ
  have hmain := SineIntegralGrid.principal_grid_interval_inside
    n hn a b hab hshort hθ'
  simpa only [principalIntegral, ha, hb] using hmain

theorem abs_principalIntegral_le_two_of_near_of_not_mem {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n) {θ : ℝ}
    (I : ↥F.base)
    (hnear : I ∈ nearBaseIntervals F θ)
    (hout : ¬InInterval I.1 θ) :
    |principalIntegral n I.1 θ| ≤ 2 := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_gridIndices_lt hn F I
  have hshort : (b : ℝ) * π / n - (a : ℝ) * π / n ≤
      6 * π / n := by
    rw [← ha, ← hb]
    exact F.short I.1 I.property
  have hnearGap : Near n θ I.1 := by
    simpa only [nearBaseIntervals,
      mem_filter, Finset.mem_univ, true_and] using hnear
  rw [InInterval, mem_Icc] at hout
  have hside :
      (θ ≤ (a : ℝ) * π / n ∧
        (a : ℝ) * π / n - θ ≤ π / n) ∨
      ((b : ℝ) * π / n ≤ θ ∧
        θ - (b : ℝ) * π / n ≤ π / n) := by
    rcases not_and_or.mp hout with hleft | hright
    · left
      have hθ : θ ≤ I.1.1 := (lt_of_not_ge hleft).le
      have hgap := hnearGap
      rw [Near,
        intervalGap_eq_left
          (F.ordered I.1 I.property) hθ] at hgap
      rw [← ha]
      exact ⟨hθ, hgap.le⟩
    · right
      have hθ : I.1.2 ≤ θ := (lt_of_not_ge hright).le
      have hgap := hnearGap
      rw [Near,
        intervalGap_eq_right
          (F.ordered I.1 I.property) hθ] at hgap
      rw [← hb]
      exact ⟨hθ, hgap.le⟩
  have hoff := SineIntegralGrid.principal_grid_interval_outside_near
    n hn a b hab hshort hside
  simpa only [principalIntegral, ha, hb] using hoff

theorem firstQuadrant_normalized_bounds_of_decomposition {n : ℕ}
    (hn : 0 < n) (F : IntervalFamily n)
    (α : ↥F.base → ℝ)
    (hα : Discrepancy.IsSign α)
    (principal : ↥F.base → ℝ → ℝ) (error : ℝ → ℝ)
    (hdecomposition : ∀ θ ∈ Icc 0 (π / 2),
      normalizedTarget F α θ =
        (∑ I ∈ nearBaseIntervals F θ,
          α I * principal I θ) + error θ)
    (herror : ∀ θ ∈ Icc 0 (π / 2),
      |error θ| ≤ 2 / 3)
    (hself_lower : ∀ θ ∈ Icc 0 (π / 2),
      ∀ I : ↥F.base, InInterval I.1 θ →
        4 / 3 ≤ |principal I θ|)
    (hself_upper : ∀ θ ∈ Icc 0 (π / 2),
      ∀ I : ↥F.base, InInterval I.1 θ →
        |principal I θ| ≤ 4)
    (hoff_upper : ∀ θ ∈ Icc 0 (π / 2),
      ∀ I ∈ nearBaseIntervals F θ,
        ¬InInterval I.1 θ → |principal I θ| ≤ 2) :
    (∀ θ ∈ Icc 0 (π / 2), IsDangerous F θ →
      2 / 3 ≤ |normalizedTarget F α θ|) ∧
    (∀ θ ∈ Icc 0 (π / 2),
      |normalizedTarget F α θ| ≤ 14 / 3) := by
  classical
  have hα_abs (I : ↥F.base) : |α I| = 1 := by
    rcases hα I with hI | hI <;> simp [hI]
  constructor
  · intro θ hθ hdangerous
    obtain ⟨I, hθI, _hunique⟩ :=
      existsUnique_baseSubtype_of_dangerous_firstQuadrant
        hn F hθ hdangerous
    have hnear := sum_nearBaseIntervals_eq_of_mem hn F
      I.property hθI (fun J ↦ α J * principal J θ)
    have hmainLower : 4 / 3 ≤ |α I * principal I θ| := by
      rw [abs_mul, hα_abs, one_mul]
      exact hself_lower θ hθ I hθI
    have hreverse : |α I * principal I θ| ≤
        |normalizedTarget F α θ| + |error θ| := by
      rw [hdecomposition θ hθ, hnear]
      calc
        |α I * principal I θ| =
            |(α I * principal I θ + error θ) - error θ| := by
              ring_nf
        _ ≤ _ := abs_sub _ _
    linarith [herror θ hθ]
  · intro θ hθ
    have hmainUpper :
        |∑ I ∈ nearBaseIntervals F θ,
          α I * principal I θ| ≤ 4 := by
      by_cases hin : InBaseUnion F θ
      · obtain ⟨I, hI, hθI⟩ := hin
        rw [sum_nearBaseIntervals_eq_of_mem hn F hI hθI]
        rw [abs_mul, hα_abs, one_mul]
        exact hself_upper θ hθ ⟨I, hI⟩ hθI
      · have htwo :=
          abs_sum_nearBaseIntervals_le_two_mul_of_not_inBaseUnion
            hn F hin (show (0 : ℝ) ≤ 2 by norm_num)
            (fun I ↦ α I * principal I θ) (by
              intro I hI
              rw [abs_mul, hα_abs, one_mul]
              exact hoff_upper θ hθ I hI
                (fun hmem ↦ hin ⟨I.1, I.property, hmem⟩))
        norm_num at htwo ⊢
        exact htwo
    rw [hdecomposition θ hθ]
    calc
      |(∑ I ∈ nearBaseIntervals F θ,
            α I * principal I θ) + error θ| ≤
          |∑ I ∈ nearBaseIntervals F θ,
            α I * principal I θ| + |error θ| := abs_add_le _ _
      _ ≤ 4 + 2 / 3 := add_le_add hmainUpper (herror θ hθ)
      _ = 14 / 3 := by norm_num

def concreteError {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) : ℝ :=
  normalizedTarget F α θ -
    ∑ I ∈ nearBaseIntervals F θ,
      α I * principalIntegral n I.1 θ

theorem concrete_decomposition {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) :
    normalizedTarget F α θ =
      (∑ I ∈ nearBaseIntervals F θ,
        α I * principalIntegral n I.1 θ) +
        concreteError F α θ := by
  simp only [concreteError]
  ring

theorem abs_concreteError_le_two_thirds {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n)
    (α : ↥F.base → ℝ)
    (hα : Discrepancy.IsSign α) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (π / 2)) :
    |concreteError F α θ| ≤ 2 / 3 := by
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have htarget :=
    OddKernelIdentity.targetSine_div_eq_sum_quotientIntegral_of_theta_mem_Icc
      hnpos F α hθ
  rw [concreteError]
  change normalizedTarget F α θ =
      ∑ I : ↥F.base, α I *
        ConcreteKernelClaims.quotientIntegral n I.1 θ at htarget
  rw [htarget]
  exact ConcreteKernelClaims.signed_kernel_residual_le_two_thirds
    hn F α hα hθ

theorem concrete_firstQuadrant_normalized_bounds {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n)
    (α : ↥F.base → ℝ)
    (hα : Discrepancy.IsSign α) :
    (∀ θ ∈ Icc 0 (π / 2), IsDangerous F θ →
      2 / 3 ≤ |normalizedTarget F α θ|) ∧
    (∀ θ ∈ Icc 0 (π / 2),
      |normalizedTarget F α θ| ≤ 14 / 3) := by
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  apply firstQuadrant_normalized_bounds_of_decomposition hnpos F α hα
    (fun I θ ↦ principalIntegral n I.1 θ)
    (concreteError F α)
  · exact fun θ _ ↦ concrete_decomposition F α θ
  · exact fun _ hθ ↦ abs_concreteError_le_two_thirds hn F α hα hθ
  · intro θ _ I hθ
    have hmain := principalIntegral_self_mem hnpos F I hθ
    rw [abs_of_nonneg (by linarith [hmain.1])]
    exact hmain.1
  · intro θ _ I hθ
    have hmain := principalIntegral_self_mem hnpos F I hθ
    rw [abs_of_nonneg (by linarith [hmain.1])]
    exact hmain.2
  · intro θ _ I hnear hout
    exact abs_principalIntegral_le_two_of_near_of_not_mem hnpos F I hnear hout

noncomputable def kernelCertificate {n : ℕ} (hn : 4096 ≤ n)
    (F : IntervalFamily n)
    (α : ↥F.base → ℝ)
    (hα : Discrepancy.IsSign α) :
    KernelCertificate F α := by
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hfirst := concrete_firstQuadrant_normalized_bounds hn F α hα
  have hglobal := normalized_bounds_of_firstQuadrant F α hfirst.1 hfirst.2
  exact kernelCertificate_of_normalized_bounds hnpos F α hglobal.1 hglobal.2

end

end KernelCertificate

end

section

namespace OddSine

open scoped Interval
open Set

noncomputable section

def roundingMeshSize (n : ℕ) : ℕ := 16 * n

def roundingMeshPoint (n : ℕ) (g : Fin (roundingMeshSize n)) : ℝ :=
  (2 * (g : ℕ) + 1 : ℕ) * π / (64 * n)

def roundingParameter (l : ℕ) : ℝ :=
  14 * sqrt ((9 + l : ℕ) * log 2)

@[simp] theorem roundingMeshSize_eq (n : ℕ) : roundingMeshSize n = 16 * n := rfl

theorem roundingParameter_nonneg (l : ℕ) : 0 ≤ roundingParameter l :=
  mul_nonneg (by norm_num) (sqrt_nonneg _)

theorem roundingParameter_sq (l : ℕ) :
    (roundingParameter l) ^ 2 = 196 * ((9 + l : ℕ) * log 2) := by
  rw [roundingParameter, mul_pow, sq_sqrt]
  · norm_num
  · exact mul_nonneg (by positivity) (log_nonneg (by norm_num))

theorem exp_roundingParameter (l : ℕ) :
    Real.exp (-(roundingParameter l) ^ 2 / 196) =
      (1 / 2 : ℝ) ^ (9 + l) := by
  rw [roundingParameter_sq]
  have hcancel :
      -(196 * (((9 + l : ℕ) : ℝ) * log 2)) / 196 =
        -(((9 + l : ℕ) : ℝ) * log 2) := by ring
  rw [hcancel]
  calc
    Real.exp (-(((9 + l : ℕ) : ℝ) * log 2)) =
        Real.exp (((9 + l : ℕ) : ℝ) * (-log 2)) := by ring_nf
    _ = Real.exp (-log 2) ^ (9 + l) := Real.exp_nat_mul _ _
    _ = (1 / 2 : ℝ) ^ (9 + l) := by
      rw [Real.exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num

theorem sum_exp_roundingParameter_le (n : ℕ) :
    (∑ l : Fin n, Real.exp (-(roundingParameter l) ^ 2 / 196)) ≤
      (1 / 256 : ℝ) := by
  simp_rw [exp_roundingParameter]
  calc
    (∑ l : Fin n, (1 / 2 : ℝ) ^ (9 + (l : ℕ))) =
        (1 / 512 : ℝ) * ∑ l : Fin n, (1 / 2 : ℝ) ^ (l : ℕ) := by
          simp_rw [pow_add]
          norm_num
          rw [Finset.mul_sum]
    _ ≤ (1 / 512 : ℝ) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Fin.sum_univ_eq_sum_range]
      exact sum_geometric_two_le n
    _ = 1 / 256 := by norm_num

theorem roundingParameter_add_thirty_le (l : ℕ) :
    roundingParameter l + 30 ≤ 65 + 2 * l := by
  have htwo_exp : (2 : ℝ) < Real.exp (25 / 36) := by
    refine lt_of_lt_of_le ?_
      (Real.sum_le_exp_of_nonneg (x := (25 / 36 : ℝ)) (by norm_num) 5)
    norm_num [sum_range_succ, Nat.factorial]
  have hlog : log 2 < 25 / 36 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    exact htwo_exp
  have hradicand :
      ((9 + l : ℕ) : ℝ) * log 2 ≤
        ((35 + 2 * (l : ℝ)) / 14) ^ 2 := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hlog)
      (show (0 : ℝ) ≤ ((9 + l : ℕ) : ℝ) by positivity)
    push_cast at hmul
    nlinarith [sq_nonneg (l : ℝ)]
  have hsqrt := sqrt_le_sqrt hradicand
  have hright : 0 ≤ (35 + 2 * (l : ℝ)) / 14 := by positivity
  rw [sqrt_sq hright] at hsqrt
  unfold roundingParameter
  nlinarith

theorem exists_roundingMeshPoint {n : ℕ} (hn : 0 < n) (θ : ℝ)
    (hθ : θ ∈ Icc 0 (π / 2)) :
    ∃ g : Fin (roundingMeshSize n),
      |θ - roundingMeshPoint n g| ≤ π / (64 * n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi : (0 : ℝ) < π := pi_pos
  have hmesh : 0 < roundingMeshSize n := by
    simp [roundingMeshSize, hn]
  by_cases hend : θ = π / 2
  · let g : Fin (roundingMeshSize n) :=
      ⟨roundingMeshSize n - 1, Nat.sub_lt hmesh (by omega)⟩
    refine ⟨g, ?_⟩
    have hsub : (roundingMeshSize n - 1 : ℕ) + 1 = roundingMeshSize n := by
      omega
    have hdifference :
        θ - roundingMeshPoint n g = π / (64 * n) := by
      rw [hend]
      simp only [roundingMeshPoint, g]
      rw [show 2 * (roundingMeshSize n - 1) + 1 =
          2 * roundingMeshSize n - 1 by omega]
      simp only [roundingMeshSize]
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * (16 * n))]
      field_simp
      ring
    rw [hdifference, abs_of_nonneg (by positivity)]
  · have hθ_lt : θ < π / 2 :=
      lt_of_le_of_ne hθ.2 hend
    let y : ℝ := θ * (32 * n) / π
    have hy_nonneg : 0 ≤ y := by
      exact div_nonneg (mul_nonneg hθ.1 (by positivity)) hpi.le
    have hy_lt : y < (roundingMeshSize n : ℕ) := by
      rw [roundingMeshSize]
      apply (div_lt_iff₀ hpi).2
      have hmul := mul_lt_mul_of_pos_right hθ_lt
        (show (0 : ℝ) < 32 * n by positivity)
      push_cast at hmul ⊢
      nlinarith
    let k : ℕ := ⌊y⌋₊
    have hk_le : (k : ℝ) ≤ y := Nat.floor_le hy_nonneg
    have hy_succ : y < (k : ℝ) + 1 := by
      simpa [k] using Nat.lt_floor_add_one y
    have hk_mesh : k < roundingMeshSize n := by
      exact_mod_cast lt_of_le_of_lt hk_le hy_lt
    let g : Fin (roundingMeshSize n) := ⟨k, hk_mesh⟩
    refine ⟨g, ?_⟩
    have habs : |y - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hdifference :
        θ - roundingMeshPoint n g =
          (y - ((k : ℝ) + 1 / 2)) * (π / (32 * n)) := by
      simp only [roundingMeshPoint, g]
      dsimp only [y]
      push_cast
      field_simp
      ring
    rw [hdifference, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ π / (32 * (n : ℝ)))]
    calc
      |y - ((k : ℝ) + 1 / 2)| * (π / (32 * n)) ≤
          (1 / 2) * (π / (32 * n)) :=
        mul_le_mul_of_nonneg_right habs (by positivity)
      _ = π / (64 * n) := by ring

def explicitRoundingSetup {n : ℕ} (hn : 0 < n) :
    RoundingSetup n (Fin (roundingMeshSize n)) where
  point := roundingMeshPoint n
  parameter := fun q ↦ roundingParameter q.2
  parameter_nonneg := fun q ↦ roundingParameter_nonneg q.2
  budget := by
    rw [Fintype.sum_prod_type]
    simp only
    calc
      (∑ _g : Fin (roundingMeshSize n),
          ∑ l : Fin n, Real.exp (-(roundingParameter l) ^ 2 / 196)) =
          (roundingMeshSize n : ℝ) *
            ∑ l : Fin n, Real.exp (-(roundingParameter l) ^ 2 / 196) := by
        simp only [Finset.sum_const, Finset.card_univ, card_fin,
          nsmul_eq_mul]
      _ ≤ (roundingMeshSize n : ℝ) * (1 / 256 : ℝ) := by
        apply mul_le_mul_of_nonneg_left (sum_exp_roundingParameter_le n)
        positivity
      _ = (n : ℝ) / 16 := by
        simp [roundingMeshSize]
        ring
  parameter_bound := fun _g l ↦ roundingParameter_add_thirty_le l
  cover := by
    intro a θ
    obtain ⟨θ', hθ', habs⟩ :=
      exists_firstQuadrant_abs_oddSineSum_eq n a θ
    obtain ⟨g, hnear⟩ := exists_roundingMeshPoint hn θ' hθ'
    exact ⟨g, θ', hnear, habs⟩

theorem exists_roundingSetup {n : ℕ} (hn : 0 < n) :
    Nonempty (RoundingSetup n (Fin (16 * n))) :=
  ⟨explicitRoundingSetup hn⟩

end

end OddSine

end

section

open Filter Set
open scoped Topology

noncomputable section

namespace Discrepancy

variable {I J : Type*} [Fintype I] [Fintype J]

def approximateFixedCoordinates [DecidableEq I]
    (ε : ℝ) (x : I → ℝ) : Finset I :=
  Finset.univ.filter fun i ↦ 1 - ε ≤ |x i|

@[simp]
theorem mem_approximateFixedCoordinates [DecidableEq I]
    {ε : ℝ} {x : I → ℝ} {i : I} :
    i ∈ approximateFixedCoordinates ε x ↔ 1 - ε ≤ |x i| := by
  simp [approximateFixedCoordinates]

omit [Fintype I] in

theorem isCompact_inCube : IsCompact {x : I → ℝ | InCube x} := by
  have hset : {x : I → ℝ | InCube x} =
      Set.pi Set.univ (fun _ : I ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, mem_Icc]
    constructor
    · intro hx i
      simpa only [abs_le] using hx i
    · intro hx i
      simpa only [abs_le] using hx i
  rw [hset]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

omit [Fintype J] in

theorem hasPartialColoring_of_approximate [DecidableEq I]
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ x : I → ℝ,
        InCube x ∧
          Fintype.card I ≤
            2 * (approximateFixedCoordinates ε x).card ∧
          ∀ j, |dot (x - x₀) (v j)| ≤ c j * l2Norm (v j)) :
    HasPartialColoring v x₀ c := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by
    dsimp only [ε]
    positivity
  have hwitness : ∀ n : ℕ, ∃ x : I → ℝ,
      InCube x ∧
        Fintype.card I ≤
          2 * (approximateFixedCoordinates (ε n) x).card ∧
        ∀ j, |dot (x - x₀) (v j)| ≤ c j * l2Norm (v j) := by
    intro n
    exact happrox (ε n) (hε_pos n)
  choose x hxCube hxCard hxDiscrepancy using hwitness
  obtain ⟨xLimit, hxLimitCube, phi, hphi, hxLimit⟩ :=
    isCompact_inCube.tendsto_subseq hxCube
  refine ⟨xLimit, hxLimitCube, ?_, ?_⟩
  · have hε_tendsto :
        Tendsto ε atTop (nhds (0 : ℝ)) := by
      simpa only [ε, Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0))
    have hε_subseq :
        Tendsto (fun n ↦ ε (phi n)) atTop (nhds (0 : ℝ)) :=
      hε_tendsto.comp hphi.tendsto_atTop
    have hxCoordinate (i : I) :
        Tendsto (fun n ↦ x (phi n) i) atTop (nhds (xLimit i)) :=
      tendsto_pi_nhds.mp hxLimit i
    have hnotApprox (i : I) (hi : i ∉ fixedCoordinates xLimit) :
        ∀ᶠ n in atTop,
          i ∉ approximateFixedCoordinates (ε (phi n)) (x (phi n)) := by
      have habs_le : |xLimit i| ≤ 1 := hxLimitCube i
      have habs_ne : |xLimit i| ≠ 1 := by
        simpa [fixedCoordinates] using hi
      have hgap : 0 < 1 - |xLimit i| := sub_pos.mpr (lt_of_le_of_ne habs_le habs_ne)
      have htendsto :
          Tendsto
            (fun n ↦ 1 - ε (phi n) - |x (phi n) i|)
            atTop (nhds (1 - |xLimit i|)) := by
        simpa using
          (tendsto_const_nhds.sub hε_subseq).sub
            ((hxCoordinate i).abs)
      have hpositive :
          ∀ᶠ n in atTop, 0 < 1 - ε (phi n) - |x (phi n) i| :=
        htendsto.eventually (isOpen_Ioi.mem_nhds hgap)
      filter_upwards [hpositive] with n hn
      simp only [mem_approximateFixedCoordinates, not_le]
      linarith
    have hsubset_eventually :
        ∀ᶠ n in atTop,
          approximateFixedCoordinates (ε (phi n)) (x (phi n)) ⊆
            fixedCoordinates xLimit := by
      have hall :
          ∀ᶠ n in atTop, ∀ i : I,
            i ∈ approximateFixedCoordinates (ε (phi n)) (x (phi n)) →
              i ∈ fixedCoordinates xLimit := by
        apply Filter.eventually_all.mpr
        intro i
        by_cases hfixed : i ∈ fixedCoordinates xLimit
        · exact Eventually.of_forall fun _ _ ↦ hfixed
        · exact (hnotApprox i hfixed).mono fun _ hnot hmem ↦
            False.elim (hnot hmem)
      exact hall.mono fun _ hn _ hi ↦ hn _ hi
    obtain ⟨n, hsubset⟩ := hsubset_eventually.exists
    have hcardSubset := Finset.card_le_card hsubset
    exact (hxCard (phi n)).trans (Nat.mul_le_mul_left 2 hcardSubset)
  · intro j
    have hxCoordinate (i : I) :
        Tendsto (fun n ↦ x (phi n) i) atTop (nhds (xLimit i)) :=
      tendsto_pi_nhds.mp hxLimit i
    have hdot :
        Tendsto (fun n ↦ dot (x (phi n) - x₀) (v j)) atTop
          (nhds (dot (xLimit - x₀) (v j))) := by
      unfold dot
      apply tendsto_finsetSum
      intro i hi
      exact ((hxCoordinate i).sub tendsto_const_nhds).mul_const (v j i)
    exact le_of_tendsto' hdot.abs fun n ↦ hxDiscrepancy (phi n) j

end Discrepancy

end
end

section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace EdgeWalk

open Discrepancy GaussianWalk ProjectionWalk

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev toWalk (v : I → ℝ) : WalkSpace I := WithLp.toLp 2 v

theorem norm_walkSpace_sq (v : WalkSpace I) :
    ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [norm_eq_abs, sq_abs]

theorem l2Norm_eq_norm (v : I → ℝ) : l2Norm v = ‖toWalk v‖ := by
  rw [l2Norm, EuclideanSpace.norm_eq]
  simp only [PiLp.toLp_apply, norm_eq_abs, sq_abs]

theorem dot_eq_inner (x v : I → ℝ) :
    dot x v = inner ℝ (toWalk v) (toWalk x) := by
  simp [dot, toWalk, EuclideanSpace.inner_eq_star_dotProduct,
    RCLike.star_def, dotProduct, mul_comm]

def normalizedConstraint (v : I → ℝ) : WalkSpace I :=
  (l2Norm v)⁻¹ • toWalk v

theorem norm_normalizedConstraint_le_one (v : I → ℝ) :
    ‖normalizedConstraint v‖ ≤ 1 := by
  by_cases hv : l2Norm v = 0
  · simp [normalizedConstraint, hv]
  · rw [normalizedConstraint, norm_smul, norm_eq_abs,
      abs_inv, l2Norm_eq_norm]
    have hnorm : ‖toWalk v‖ ≠ 0 := by
      rw [← l2Norm_eq_norm]
      exact hv
    rw [abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnorm]

def scaledDiscrepancy (v : I → ℝ) (x₀ : I → ℝ)
    (x : WalkSpace I) : ℝ :=
  inner ℝ (normalizedConstraint v) (x - toWalk x₀)

theorem scaledDiscrepancy_mul_l2Norm {v : I → ℝ}
    (hv : 0 < l2Norm v) (x₀ : I → ℝ) (x : WalkSpace I) :
    scaledDiscrepancy v x₀ x * l2Norm v =
      dot (fun i ↦ x i - x₀ i) v := by
  calc
    scaledDiscrepancy v x₀ x * l2Norm v =
        inner ℝ (toWalk v) (x - toWalk x₀) := by
      rw [scaledDiscrepancy, normalizedConstraint, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]
      field_simp [hv.ne']
    _ = inner ℝ (toWalk v) (toWalk (fun i ↦ x i - x₀ i)) := by
      congr 1
    _ = dot (fun i ↦ x i - x₀ i) v :=
      (dot_eq_inner _ _).symm

def activeCoordinates [DecidableEq I] (δ : ℝ) (x : WalkSpace I) : Finset I :=
  Finset.univ.filter fun i ↦ 1 - δ ≤ |x i|

def activeDiscrepancies [DecidableEq J] (δ : ℝ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) : Finset J :=
  Finset.univ.filter fun j ↦
    0 < l2Norm (v j) ∧ c j - δ ≤ |scaledDiscrepancy (v j) x₀ x|

@[simp] theorem mem_activeCoordinates [DecidableEq I]
    {δ : ℝ} {x : WalkSpace I} {i : I} :
    i ∈ activeCoordinates δ x ↔ 1 - δ ≤ |x i| := by
  simp [activeCoordinates]

@[simp] theorem mem_activeDiscrepancies [DecidableEq J]
    {δ : ℝ} {v : J → I → ℝ} {x₀ : I → ℝ} {c : J → ℝ}
    {x : WalkSpace I} {j : J} :
    j ∈ activeDiscrepancies δ v x₀ c x ↔
      0 < l2Norm (v j) ∧
        c j - δ ≤ |scaledDiscrepancy (v j) x₀ x| := by
  simp [activeDiscrepancies]

def sampleVector (ω : I → ℝ) : WalkSpace I := toWalk ω

def projectedCoefficients (K : Submodule ℝ (WalkSpace I))
    (v : WalkSpace I) : I → ℝ := fun i ↦ K.starProjection v i

theorem inner_starProjection_sample_eq_sum
    (K : Submodule ℝ (WalkSpace I)) (v : WalkSpace I) (ω : I → ℝ) :
    inner ℝ v (K.starProjection (sampleVector ω)) =
      ∑ i, projectedCoefficients K v i * ω i := by
  rw [real_inner_comm, K.inner_starProjection_left_eq_right, real_inner_comm]
  simp [PiLp.inner_apply, projectedCoefficients, sampleVector, toWalk, mul_comm]

theorem integrable_exp_inner_starProjection_sample
    (K : Submodule ℝ (WalkSpace I)) (v : WalkSpace I) (t : ℝ) :
    Integrable (fun ω : I → ℝ ↦
      exp (t * inner ℝ v (K.starProjection (sampleVector ω))))
      (rademacherLaw I) := by
  rw [show (fun ω : I → ℝ ↦
      exp (t * inner ℝ v (K.starProjection (sampleVector ω)))) =
      (fun ω ↦ exp (t * ∑ i, projectedCoefficients K v i * ω i)) by
    funext ω
    rw [inner_starProjection_sample_eq_sum]]
  exact (hasSubgaussianMGF_weightedRademacherSum I
    (projectedCoefficients K v)).integrable_exp_mul t

theorem sum_projectedCoefficients_sq
    (K : Submodule ℝ (WalkSpace I)) (v : WalkSpace I) :
    ∑ i, projectedCoefficients K v i ^ 2 = ‖K.starProjection v‖ ^ 2 := by
  simpa [projectedCoefficients, EuclideanSpace.norm_sq_eq]

theorem sum_projectedCoefficients_sq_le
    (K : Submodule ℝ (WalkSpace I)) (v : WalkSpace I) :
    ∑ i, projectedCoefficients K v i ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [sum_projectedCoefficients_sq]
  nlinarith [norm_nonneg (K.starProjection v), norm_nonneg v,
    K.norm_starProjection_apply_le v]

theorem integral_exp_inner_starProjection_sample_le
    (K : Submodule ℝ (WalkSpace I)) (v : WalkSpace I) (t : ℝ) :
    ∫ ω : I → ℝ,
        exp (t * inner ℝ v (K.starProjection (sampleVector ω)))
      ∂(rademacherLaw I) ≤ exp (t ^ 2 * ‖v‖ ^ 2 / 2) := by
  rw [show (fun ω : I → ℝ ↦
      exp (t * inner ℝ v (K.starProjection (sampleVector ω)))) =
      (fun ω ↦ exp (t * ∑ i, projectedCoefficients K v i * ω i)) by
    funext ω
    rw [inner_starProjection_sample_eq_sum]]
  have hmgf := (hasSubgaussianMGF_weightedRademacherSum I
    (projectedCoefficients K v)).mgf_le t
  rw [mgf] at hmgf
  let q : I → ℝ≥0 := fun i ↦ ⟨projectedCoefficients K v i ^ 2,
    sq_nonneg (projectedCoefficients K v i)⟩
  let variance : ℝ≥0 := ∑ i, q i
  change (∫ ω : I → ℝ,
      exp (t * ∑ i, projectedCoefficients K v i * ω i)
    ∂(rademacherLaw I)) ≤ exp ((variance : ℝ) * t ^ 2 / 2) at hmgf
  have hcoe : (variance : ℝ) = ∑ i, projectedCoefficients K v i ^ 2 := by
    calc
      (variance : ℝ) = ↑(∑ i, q i) := rfl
      _ = ∑ i, (q i : ℝ) := by
        simpa using NNReal.coe_sum Finset.univ q
      _ = ∑ i, projectedCoefficients K v i ^ 2 := by
        apply sum_congr rfl
        intro i hi
        rfl
  calc
    ∫ ω : I → ℝ,
        exp (t * ∑ i, projectedCoefficients K v i * ω i)
      ∂(rademacherLaw I) ≤
        exp ((variance : ℝ) * t ^ 2 / 2) := hmgf
    _ ≤ exp (t ^ 2 * ‖v‖ ^ 2 / 2) := by
      apply exp_le_exp.mpr
      rw [hcoe]
      nlinarith [sum_projectedCoefficients_sq_le K v, sq_nonneg t]

theorem memLp_id_rademacherMeasure : MemLp id 2 rademacherMeasure := by
  exact memLp_of_bounded ae_mem_Icc_rademacherMeasure
    measurable_id.aestronglyMeasurable 2

theorem memLp_weighted_rademacher_coord (a : I → ℝ) (i : I) :
    MemLp (fun ω : I → ℝ ↦ a i * ω i) 2 (rademacherLaw I) := by
  exact (memLp_id_rademacherMeasure.comp_measurePreserving
    (measurePreserving_eval (μ := fun _ : I ↦ rademacherMeasure) i)).const_mul (a i)

theorem integral_weighted_rademacher_sum (a : I → ℝ) :
    ∫ ω, (∑ i, a i * ω i) ∂rademacherLaw I = 0 := by
  rw [integral_finset_sum]
  · apply sum_eq_zero
    intro i hi
    rw [integral_const_mul]
    have hmap : (rademacherLaw I).map (fun ω : I → ℝ ↦ ω i) =
        rademacherMeasure := by
      unfold rademacherLaw
      exact (measurePreserving_eval (μ := fun _ : I ↦ rademacherMeasure) i).map_eq
    rw [← integral_map (μ := rademacherLaw I) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable, hmap]
    rw [integral_id_rademacherMeasure]
    ring
  · intro i hi
    exact (memLp_weighted_rademacher_coord a i).integrable (by norm_num)

theorem integral_inner_starProjection_sample_eq_zero
    (K : Submodule ℝ (WalkSpace I)) (v : WalkSpace I) :
    ∫ ω, inner ℝ v (K.starProjection (sampleVector ω))
      ∂rademacherLaw I = 0 := by
  simp_rw [inner_starProjection_sample_eq_sum]
  exact integral_weighted_rademacher_sum (projectedCoefficients K v)

theorem memLp_weighted_rademacher_sum (a : I → ℝ) :
    MemLp (fun ω : I → ℝ ↦ ∑ i, a i * ω i) 2
      (rademacherLaw I) := by
  have h := memLp_finsetSum Finset.univ
    (fun i _ ↦ memLp_weighted_rademacher_coord a i)
  simpa only [Finset.sum_apply] using h

theorem integral_sq_weighted_rademacher_sum (a : I → ℝ) :
    ∫ ω, (∑ i, a i * ω i) ^ 2 ∂rademacherLaw I = ∑ i, a i ^ 2 := by
  have hvar : Var[fun ω : I → ℝ ↦ ∑ i, a i * ω i;
      rademacherLaw I] = ∑ i, a i ^ 2 := by
    have hfun : (fun ω : I → ℝ ↦ ∑ i, a i * ω i) =
        ∑ i, fun ω : I → ℝ ↦ a i * ω i := by
      funext ω
      simp
    rw [hfun]
    unfold rademacherLaw
    rw [variance_sum_pi]
    · apply sum_congr rfl
      intro i hi
      rw [variance_const_mul]
      have hid : Var[id; rademacherMeasure] = 1 := by
        rw [variance_eq_sub memLp_id_rademacherMeasure]
        simp only [Pi.pow_apply, id_eq, integral_id_rademacherMeasure, sub_zero]
        have hsq : (fun x : ℝ ↦ x ^ 2) =ᵐ[rademacherMeasure] fun _ ↦ 1 := by
          filter_upwards [ae_abs_eq_one_rademacherMeasure] with x hx
          rw [← sq_abs, hx]
          norm_num
        rw [integral_congr_ae hsq]
        simp
      change a i ^ 2 * Var[id; rademacherMeasure] = a i ^ 2
      rw [hid, mul_one]
    · intro i
      exact memLp_id_rademacherMeasure.const_mul (a i)
  rw [← hvar]
  rw [variance_of_integral_eq_zero]
  · exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply i)).aemeasurable
  · exact integral_weighted_rademacher_sum a

theorem norm_sq_starProjection_eq_sum_inner_sq
    (K : Submodule ℝ (WalkSpace I)) (ω : I → ℝ) :
    ‖K.starProjection (sampleVector ω)‖ ^ 2 =
      ∑ k : Fin (Module.finrank ℝ K),
        inner ℝ ((stdOrthonormalBasis ℝ K k : K) : WalkSpace I)
          (sampleVector ω) ^ 2 := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K :=
    stdOrthonormalBasis ℝ K
  let y : K := ⟨K.starProjection (sampleVector ω),
    K.starProjection_apply_mem (sampleVector ω)⟩
  change ‖y‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq y, ← b.sum_inner_mul_inner y y]
  apply sum_congr rfl
  intro k hk
  have hproj : inner ℝ (b k) y =
      inner ℝ ((b k : K) : WalkSpace I) (sampleVector ω) := by
    change inner ℝ (b k) (K.orthogonalProjectionOnto (sampleVector ω)) = _
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_left (b k) (sampleVector ω)
  have hcomm : inner ℝ y (b k) = inner ℝ (b k) y :=
    (real_inner_comm y (b k)).symm
  rw [hcomm, hproj]
  ring

theorem integral_norm_sq_starProjection (K : Submodule ℝ (WalkSpace I)) :
    ∫ ω, ‖K.starProjection (sampleVector ω)‖ ^ 2
      ∂rademacherLaw I = (Module.finrank ℝ K : ℝ) := by
  simp_rw [norm_sq_starProjection_eq_sum_inner_sq K]
  rw [integral_finsetSum]
  · have hsquare (w : WalkSpace I) :
        ∫ ω, inner ℝ w (sampleVector ω) ^ 2 ∂rademacherLaw I = ‖w‖ ^ 2 := by
      simp_rw [show ∀ ω, inner ℝ w (sampleVector ω) =
          ∑ i, w i * ω i by
        intro ω
        simp [PiLp.inner_apply, sampleVector, toWalk, mul_comm]]
      rw [integral_sq_weighted_rademacher_sum]
      exact (EuclideanSpace.real_norm_sq_eq w).symm
    simp_rw [hsquare]
    calc
      (∑ k : Fin (Module.finrank ℝ K),
          ‖((stdOrthonormalBasis ℝ K k : K) : WalkSpace I)‖ ^ 2) =
          ∑ _k : Fin (Module.finrank ℝ K), (1 : ℝ) := by
        apply sum_congr rfl
        intro k hk
        change ‖stdOrthonormalBasis ℝ K k‖ ^ 2 = 1
        rw [OrthonormalBasis.norm_eq_one]
        norm_num
      _ = (Module.finrank ℝ K : ℝ) := by simp
  · intro k hk
    have hmem : MemLp
        (fun ω ↦ inner ℝ
          ((stdOrthonormalBasis ℝ K k : K) : WalkSpace I) (sampleVector ω))
        2 (rademacherLaw I) := by
      simp_rw [show ∀ ω, inner ℝ
          ((stdOrthonormalBasis ℝ K k : K) : WalkSpace I) (sampleVector ω) =
          ∑ i, (((stdOrthonormalBasis ℝ K k : K) : WalkSpace I) i) * ω i by
        intro ω
        simp [PiLp.inner_apply, sampleVector, toWalk, mul_comm]]
      exact memLp_weighted_rademacher_sum _
    exact hmem.integrable_sq

variable [DecidableEq I] [DecidableEq J]

def edgeSubspace (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) : Submodule ℝ (WalkSpace I) :=
  tightIncrementSubspace (fun j ↦ normalizedConstraint (v j))
    (activeCoordinates δ x) (activeDiscrepancies δ v x₀ c x)

def edgeIncrement (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ) : WalkSpace I :=
  (edgeSubspace δ v x₀ c x).starProjection (sampleVector ω)

def edgeStep (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ) : WalkSpace I :=
  x + γ • edgeIncrement δ v x₀ c x ω

theorem edgeIncrement_mem (δ : ℝ) (v : J → I → ℝ)
    (x₀ : I → ℝ) (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ) :
    edgeIncrement δ v x₀ c x ω ∈ edgeSubspace δ v x₀ c x :=
  (edgeSubspace δ v x₀ c x).starProjection_apply_mem _

theorem edgeIncrement_apply_eq_zero_of_active
    (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ)
    {i : I} (hi : i ∈ activeCoordinates δ x) :
    edgeIncrement δ v x₀ c x ω i = 0 := by
  exact (mem_tightIncrementSubspace_iff
    (fun j ↦ normalizedConstraint (v j))
    (activeCoordinates δ x) (activeDiscrepancies δ v x₀ c x) _).1
      (edgeIncrement_mem δ v x₀ c x ω) |>.1 i hi

theorem inner_edgeIncrement_eq_zero_of_active
    (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ)
    {j : J} (hj : j ∈ activeDiscrepancies δ v x₀ c x) :
    inner ℝ (normalizedConstraint (v j))
      (edgeIncrement δ v x₀ c x ω) = 0 := by
  exact (mem_tightIncrementSubspace_iff
    (fun j ↦ normalizedConstraint (v j))
    (activeCoordinates δ x) (activeDiscrepancies δ v x₀ c x) _).1
      (edgeIncrement_mem δ v x₀ c x ω) |>.2 j hj

theorem norm_edgeIncrement_le (δ : ℝ) (v : J → I → ℝ)
    (x₀ : I → ℝ) (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ) :
    ‖edgeIncrement δ v x₀ c x ω‖ ≤ ‖sampleVector ω‖ :=
  (edgeSubspace δ v x₀ c x).norm_starProjection_apply_le _

theorem norm_sampleVector_sq_of_signs {ω : I → ℝ}
    (hω : ∀ i, |ω i| = 1) :
    ‖sampleVector ω‖ ^ 2 = Fintype.card I := by
  rw [norm_walkSpace_sq]
  simp only [sampleVector, toWalk, PiLp.toLp_apply]
  calc
    ∑ i, ω i ^ 2 = ∑ _i : I, (1 : ℝ) := by
      apply sum_congr rfl
      intro i hi
      nlinarith [sq_abs (ω i), hω i]
    _ = Fintype.card I := by simp

theorem norm_sampleVector_le_sqrt_card {ω : I → ℝ}
    (hω : ∀ i, |ω i| = 1) :
    ‖sampleVector ω‖ ≤ sqrt (Fintype.card I) := by
  have hsq := norm_sampleVector_sq_of_signs hω
  rw [← sqrt_sq (norm_nonneg _), hsq]

theorem scaledDiscrepancy_edgeStep
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ) (j : J) :
    scaledDiscrepancy (v j) x₀ (edgeStep δ γ v x₀ c x ω) =
      scaledDiscrepancy (v j) x₀ x +
        γ * inner ℝ (normalizedConstraint (v j))
          (edgeIncrement δ v x₀ c x ω) := by
  rw [scaledDiscrepancy, scaledDiscrepancy, edgeStep]
  have hsub : x + γ • edgeIncrement δ v x₀ c x ω - toWalk x₀ =
      (x - toWalk x₀) + γ • edgeIncrement δ v x₀ c x ω := by
    abel
  rw [hsub, inner_add_right, inner_smul_right]

def entropyWeight (a : ℝ) : ℝ := exp (-a ^ 2 / 16)

def signedRowPotential (sigma γ : ℝ) (t : ℕ) (a y : ℝ) : ℝ :=
  entropyWeight a *
    exp (sigma * (a / 5) * y - (a / 5) ^ 2 * γ ^ 2 * t / 2)

def rowPotential (γ : ℝ) (t : ℕ) (a y : ℝ) : ℝ :=
  signedRowPotential 1 γ t a y + signedRowPotential (-1) γ t a y

def discrepancyPotential (γ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) : ℝ :=
  ∑ j, rowPotential γ t (c j) (scaledDiscrepancy (v j) x₀ x)

def edgeScore (γ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) : ℝ :=
  ‖x‖ ^ 2 - 5 * discrepancyPotential γ t v x₀ c x

theorem discrepancyPotential_zero (γ : ℝ) (v : J → I → ℝ)
    (x₀ : I → ℝ) (c : J → ℝ) :
    discrepancyPotential γ 0 v x₀ c (toWalk x₀) =
      2 * ∑ j, entropyWeight (c j) := by
  simp [discrepancyPotential, rowPotential, signedRowPotential,
    scaledDiscrepancy, entropyWeight, Finset.mul_sum, two_mul]

theorem signedRowPotential_nonneg (sigma γ : ℝ) (t : ℕ) (a y : ℝ) :
    0 ≤ signedRowPotential sigma γ t a y :=
  mul_nonneg (le_of_lt (exp_pos _)) (le_of_lt (exp_pos _))

theorem rowPotential_nonneg (γ : ℝ) (t : ℕ) (a y : ℝ) :
    0 ≤ rowPotential γ t a y :=
  add_nonneg (signedRowPotential_nonneg _ _ _ _ _)
    (signedRowPotential_nonneg _ _ _ _ _)

theorem integral_signedRowPotential_step_le
    (sigma γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) (j : J) (hsigma : sigma ^ 2 = 1) :
    ∫ ω,
        signedRowPotential sigma γ (t + 1) (c j)
          (scaledDiscrepancy (v j) x₀
            (edgeStep δ γ v x₀ c x ω))
      ∂rademacherLaw I ≤
        signedRowPotential sigma γ t (c j)
          (scaledDiscrepancy (v j) x₀ x) := by
  let S := edgeSubspace δ v x₀ c x
  let w := normalizedConstraint (v j)
  let a := c j / 5
  let y := scaledDiscrepancy (v j) x₀ x
  let q := sigma * a * γ
  let base := sigma * a * y - a ^ 2 * γ ^ 2 * t / 2 -
    a ^ 2 * γ ^ 2 / 2
  let B := entropyWeight (c j) * exp base
  have hrewrite (ω : I → ℝ) :
      signedRowPotential sigma γ (t + 1) (c j)
          (scaledDiscrepancy (v j) x₀
            (edgeStep δ γ v x₀ c x ω)) =
        B * exp (q * inner ℝ w (S.starProjection (sampleVector ω))) := by
    rw [scaledDiscrepancy_edgeStep]
    unfold signedRowPotential
    change entropyWeight (c j) * exp _ =
      (entropyWeight (c j) * exp base) * exp _
    calc
      entropyWeight (c j) * exp _ =
          entropyWeight (c j) *
            (exp base * exp (q * inner ℝ w
              (S.starProjection (sampleVector ω)))) := by
        congr 1
        rw [← exp_add]
        congr 1
        dsimp only [base, a, y, q, S, w, edgeIncrement]
        push_cast
        ring
      _ = (entropyWeight (c j) * exp base) *
          exp (q * inner ℝ w (S.starProjection (sampleVector ω))) := by
        ring
  simp_rw [hrewrite]
  rw [integral_const_mul]
  have hB : 0 ≤ B := mul_nonneg (le_of_lt (exp_pos _)) (le_of_lt (exp_pos _))
  calc
    B * ∫ ω, exp (q * inner ℝ w (S.starProjection (sampleVector ω)))
        ∂rademacherLaw I ≤ B * exp (q ^ 2 * ‖w‖ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left
        (integral_exp_inner_starProjection_sample_le S w q) hB
    _ ≤ B * exp (q ^ 2 / 2) := by
      gcongr
      have hwSq : ‖w‖ ^ 2 ≤ 1 := by
        nlinarith [mul_self_le_mul_self (norm_nonneg w)
          (norm_normalizedConstraint_le_one (v j))]
      nlinarith [hwSq, sq_nonneg q]
    _ = signedRowPotential sigma γ t (c j) y := by
      dsimp only [B, base, q, a]
      unfold signedRowPotential
      rw [mul_assoc, ← exp_add]
      congr 2
      push_cast
      nlinarith

theorem integrable_signedRowPotential_step
    (sigma γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) (j : J) :
    Integrable (fun ω ↦
      signedRowPotential sigma γ (t + 1) (c j)
        (scaledDiscrepancy (v j) x₀
          (edgeStep δ γ v x₀ c x ω)))
      (rademacherLaw I) := by
  let S := edgeSubspace δ v x₀ c x
  let w := normalizedConstraint (v j)
  let q := sigma * (c j / 5) * γ
  let base := sigma * (c j / 5) * scaledDiscrepancy (v j) x₀ x -
    (c j / 5) ^ 2 * γ ^ 2 * t / 2 -
    (c j / 5) ^ 2 * γ ^ 2 / 2
  let B := entropyWeight (c j) * exp base
  have heq : (fun ω ↦
      signedRowPotential sigma γ (t + 1) (c j)
        (scaledDiscrepancy (v j) x₀
          (edgeStep δ γ v x₀ c x ω))) =
      (fun ω ↦ B * exp (q * inner ℝ w
        (S.starProjection (sampleVector ω)))) := by
    funext ω
    rw [scaledDiscrepancy_edgeStep]
    unfold signedRowPotential
    change entropyWeight (c j) * exp _ =
      (entropyWeight (c j) * exp base) * exp _
    calc
      entropyWeight (c j) * exp _ =
          entropyWeight (c j) *
            (exp base * exp (q * inner ℝ w
              (S.starProjection (sampleVector ω)))) := by
        congr 1
        rw [← exp_add]
        congr 1
        dsimp only [base, q, S, w, edgeIncrement]
        push_cast
        ring
      _ = (entropyWeight (c j) * exp base) *
          exp (q * inner ℝ w (S.starProjection (sampleVector ω))) := by
        ring
  rw [heq]
  exact (integrable_exp_inner_starProjection_sample S w q).const_mul B

theorem integral_rowPotential_step_le
    (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) (j : J) :
    ∫ ω,
        rowPotential γ (t + 1) (c j)
          (scaledDiscrepancy (v j) x₀
            (edgeStep δ γ v x₀ c x ω))
      ∂rademacherLaw I ≤
        rowPotential γ t (c j)
          (scaledDiscrepancy (v j) x₀ x) := by
  unfold rowPotential
  rw [integral_add]
  · exact add_le_add
      (integral_signedRowPotential_step_le 1 γ δ t v x₀ c x j (by norm_num))
      (integral_signedRowPotential_step_le (-1) γ δ t v x₀ c x j (by norm_num))
  · exact integrable_signedRowPotential_step 1 γ δ t v x₀ c x j
  · exact integrable_signedRowPotential_step (-1) γ δ t v x₀ c x j

theorem integrable_discrepancyPotential_step
    (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) :
    Integrable (fun ω ↦ discrepancyPotential γ (t + 1) v x₀ c
      (edgeStep δ γ v x₀ c x ω)) (rademacherLaw I) := by
  unfold discrepancyPotential
  exact integrable_finset_sum Finset.univ fun j hj ↦
    integrable_signedRowPotential_step 1 γ δ t v x₀ c x j |>.add
      (integrable_signedRowPotential_step (-1) γ δ t v x₀ c x j)

theorem integral_discrepancyPotential_step_le
    (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) :
    ∫ ω, discrepancyPotential γ (t + 1) v x₀ c
        (edgeStep δ γ v x₀ c x ω)
      ∂rademacherLaw I ≤ discrepancyPotential γ t v x₀ c x := by
  unfold discrepancyPotential
  rw [integral_finsetSum]
  exact sum_le_sum fun j hj ↦
    integral_rowPotential_step_le γ δ t v x₀ c x j
  intro j hj
  exact (integrable_signedRowPotential_step 1 γ δ t v x₀ c x j).add
    (integrable_signedRowPotential_step (-1) γ δ t v x₀ c x j)

theorem integrable_inner_starProjection_sample
    (K : Submodule ℝ (WalkSpace I)) (v : WalkSpace I) :
    Integrable (fun ω ↦ inner ℝ v (K.starProjection (sampleVector ω)))
      (rademacherLaw I) := by
  simp_rw [inner_starProjection_sample_eq_sum]
  exact (memLp_weighted_rademacher_sum (projectedCoefficients K v)).integrable
    (by norm_num)

theorem integrable_norm_sq_starProjection
    (K : Submodule ℝ (WalkSpace I)) :
    Integrable (fun ω ↦ ‖K.starProjection (sampleVector ω)‖ ^ 2)
      (rademacherLaw I) := by
  simp_rw [norm_sq_starProjection_eq_sum_inner_sq K]
  exact integrable_finset_sum Finset.univ fun k hk ↦
    ((memLp_weighted_rademacher_sum
      (fun i ↦ (((stdOrthonormalBasis ℝ K k : K) : WalkSpace I) i))).integrable_sq.congr
        (Filter.Eventually.of_forall fun ω ↦ by
          congr 1
          simp [PiLp.inner_apply, sampleVector, toWalk, mul_comm]))

theorem norm_edgeStep_sq
    (γ δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ) :
    ‖edgeStep δ γ v x₀ c x ω‖ ^ 2 = ‖x‖ ^ 2 +
      2 * γ * inner ℝ x (edgeIncrement δ v x₀ c x ω) +
      γ ^ 2 * ‖edgeIncrement δ v x₀ c x ω‖ ^ 2 := by
  rw [edgeStep, norm_add_sq_real]
  simp only [norm_smul, norm_eq_abs, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [mul_pow, sq_abs]
  ring

theorem integral_norm_edgeStep_sq
    (γ δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) :
    ∫ ω, ‖edgeStep δ γ v x₀ c x ω‖ ^ 2
      ∂rademacherLaw I = ‖x‖ ^ 2 +
        γ ^ 2 * Module.finrank ℝ (edgeSubspace δ v x₀ c x) := by
  simp_rw [norm_edgeStep_sq]
  have hconst : Integrable (fun _omega : I → ℝ ↦ ‖x‖ ^ 2)
      (rademacherLaw I) := integrable_const _
  have hlinear : Integrable (fun ω : I → ℝ ↦
      2 * γ * inner ℝ x (edgeIncrement δ v x₀ c x ω))
      (rademacherLaw I) :=
    (integrable_inner_starProjection_sample
      (edgeSubspace δ v x₀ c x) x).const_mul (2 * γ)
  have hquadratic : Integrable (fun ω : I → ℝ ↦
      γ ^ 2 * ‖edgeIncrement δ v x₀ c x ω‖ ^ 2)
      (rademacherLaw I) :=
    (integrable_norm_sq_starProjection
      (edgeSubspace δ v x₀ c x)).const_mul (γ ^ 2)
  have hzero : ∫ ω,
      inner ℝ x (edgeIncrement δ v x₀ c x ω)
        ∂rademacherLaw I = 0 := by
    exact integral_inner_starProjection_sample_eq_zero
      (edgeSubspace δ v x₀ c x) x
  have hsquare : ∫ ω,
      ‖edgeIncrement δ v x₀ c x ω‖ ^ 2
        ∂rademacherLaw I =
        (Module.finrank ℝ (edgeSubspace δ v x₀ c x) : ℝ) := by
    exact integral_norm_sq_starProjection (edgeSubspace δ v x₀ c x)
  have hmeasure : (rademacherLaw I).real Set.univ = 1 := by
    rw [Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  rw [integral_add]
  · rw [integral_add]
    · rw [integral_const, integral_const_mul,
    hzero, mul_zero, integral_const_mul, hsquare]
      rw [hmeasure]
      simp only [mul_one, add_zero]
      ring
    · exact hconst
    · exact hlinear
  · exact hconst.add hlinear
  · exact hquadratic

theorem integrable_norm_edgeStep_sq
    (γ δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) :
    Integrable (fun ω ↦ ‖edgeStep δ γ v x₀ c x ω‖ ^ 2)
      (rademacherLaw I) := by
  simp_rw [norm_edgeStep_sq]
  exact (integrable_const _).add
    ((integrable_inner_starProjection_sample
      (edgeSubspace δ v x₀ c x) x).const_mul (2 * γ)) |>.add
        ((integrable_norm_sq_starProjection
          (edgeSubspace δ v x₀ c x)).const_mul (γ ^ 2))

theorem integrable_edgeScore_step
    (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) :
    Integrable (fun ω ↦ edgeScore γ (t + 1) v x₀ c
      (edgeStep δ γ v x₀ c x ω)) (rademacherLaw I) := by
  unfold edgeScore
  exact (integrable_norm_edgeStep_sq γ δ v x₀ c x).sub
    ((integrable_discrepancyPotential_step γ δ t v x₀ c x).const_mul 5)

theorem integral_edgeScore_step_ge
    (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) :
    edgeScore γ t v x₀ c x +
        γ ^ 2 * Module.finrank ℝ (edgeSubspace δ v x₀ c x) ≤
      ∫ ω, edgeScore γ (t + 1) v x₀ c
        (edgeStep δ γ v x₀ c x ω) ∂rademacherLaw I := by
  rw [edgeScore]
  simp_rw [edgeScore]
  rw [integral_sub, integral_const_mul, integral_norm_edgeStep_sq]
  · have hp := integral_discrepancyPotential_step_le γ δ t v x₀ c x
    linarith
  · exact integrable_norm_edgeStep_sq γ δ v x₀ c x
  · exact (integrable_discrepancyPotential_step γ δ t v x₀ c x).const_mul 5

theorem measure_not_signs_eq_zero :
    rademacherLaw I {ω | ¬ ∀ i, |ω i| = 1} = 0 := by
  rw [← ae_iff]
  simpa only [Set.mem_setOf_eq, not_not] using
    (ae_forall_abs_eq_one_rademacherLaw I)

theorem exists_sign_edgeScore_step
    (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) :
    ∃ ω : I → ℝ, (∀ i, |ω i| = 1) ∧
      edgeScore γ t v x₀ c x +
          γ ^ 2 * Module.finrank ℝ (edgeSubspace δ v x₀ c x) ≤
        edgeScore γ (t + 1) v x₀ c
          (edgeStep δ γ v x₀ c x ω) := by
  let N : Set (I → ℝ) := {ω | ¬ ∀ i, |ω i| = 1}
  obtain ⟨ω, hωN, hω⟩ :=
    exists_notMem_null_integral_le
      (μ := rademacherLaw I)
      (f := fun ω ↦ edgeScore γ (t + 1) v x₀ c
        (edgeStep δ γ v x₀ c x ω))
      (integrable_edgeScore_step γ δ t v x₀ c x)
      (show rademacherLaw I N = 0 by exact measure_not_signs_eq_zero)
  refine ⟨ω, ?_, (integral_edgeScore_step_ge γ δ t v x₀ c x).trans hω⟩
  simpa only [N, Set.mem_setOf_eq, not_not] using hωN

end EdgeWalk

end
end

section

open Real Set

noncomputable section

namespace EdgeWalk

open Discrepancy ProjectionWalk

universe u v

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J]

def edgeChoice (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) : I → ℝ :=
  Classical.choose (exists_sign_edgeScore_step γ δ t v x₀ c x)

theorem edgeChoice_isSign (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) :
    ∀ i, |edgeChoice γ δ t v x₀ c x i| = 1 :=
  (Classical.choose_spec
    (exists_sign_edgeScore_step γ δ t v x₀ c x)).1

theorem edgeChoice_score (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) :
    edgeScore γ t v x₀ c x +
        γ ^ 2 * Module.finrank ℝ (edgeSubspace δ v x₀ c x) ≤
      edgeScore γ (t + 1) v x₀ c
        (edgeStep δ γ v x₀ c x
          (edgeChoice γ δ t v x₀ c x)) :=
  (Classical.choose_spec
    (exists_sign_edgeScore_step γ δ t v x₀ c x)).2

def edgeWalk (δ γ : ℝ) (v : J → I → ℝ)
    (x₀ : I → ℝ) (c : J → ℝ) : ℕ → WalkSpace I
  | 0 => toWalk x₀
  | t + 1 => edgeStep δ γ v x₀ c (edgeWalk δ γ v x₀ c t)
      (edgeChoice γ δ t v x₀ c (edgeWalk δ γ v x₀ c t))

@[simp] theorem edgeWalk_zero (δ γ : ℝ) (v : J → I → ℝ)
    (x₀ : I → ℝ) (c : J → ℝ) :
    edgeWalk δ γ v x₀ c 0 = toWalk x₀ := rfl

@[simp] theorem edgeWalk_succ (δ γ : ℝ) (v : J → I → ℝ)
    (x₀ : I → ℝ) (c : J → ℝ) (t : ℕ) :
    edgeWalk δ γ v x₀ c (t + 1) =
      edgeStep δ γ v x₀ c (edgeWalk δ γ v x₀ c t)
        (edgeChoice γ δ t v x₀ c (edgeWalk δ γ v x₀ c t)) := rfl

theorem edgeWalk_score_step (δ γ : ℝ) (v : J → I → ℝ)
    (x₀ : I → ℝ) (c : J → ℝ) (t : ℕ) :
    edgeScore γ t v x₀ c (edgeWalk δ γ v x₀ c t) +
        γ ^ 2 * Module.finrank ℝ
          (edgeSubspace δ v x₀ c (edgeWalk δ γ v x₀ c t)) ≤
      edgeScore γ (t + 1) v x₀ c
        (edgeWalk δ γ v x₀ c (t + 1)) := by
  simpa only [edgeWalk_succ] using
    edgeChoice_score γ δ t v x₀ c (edgeWalk δ γ v x₀ c t)

theorem abs_apply_le_norm_walkSpace (x : WalkSpace I) (i : I) :
    |x i| ≤ ‖x‖ := by
  have hi : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_walkSpace_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]

theorem abs_edgeIncrement_le_sqrt_card
    (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ)
    (hω : ∀ i, |ω i| = 1) (i : I) :
    |edgeIncrement δ v x₀ c x ω i| ≤
      sqrt (Fintype.card I) := by
  exact (abs_apply_le_norm_walkSpace _ i).trans
    ((norm_edgeIncrement_le δ v x₀ c x ω).trans
      (norm_sampleVector_le_sqrt_card hω))

theorem abs_inner_edgeIncrement_le_sqrt_card
    (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ)
    (hω : ∀ i, |ω i| = 1) (j : J) :
    |inner ℝ (normalizedConstraint (v j))
        (edgeIncrement δ v x₀ c x ω)| ≤
      sqrt (Fintype.card I) := by
  calc
    |inner ℝ (normalizedConstraint (v j))
        (edgeIncrement δ v x₀ c x ω)| ≤
        ‖normalizedConstraint (v j)‖ *
          ‖edgeIncrement δ v x₀ c x ω‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ 1 * sqrt (Fintype.card I) := by
      gcongr
      · exact norm_normalizedConstraint_le_one (v j)
      · exact (norm_edgeIncrement_le δ v x₀ c x ω).trans
          (norm_sampleVector_le_sqrt_card hω)
    _ = sqrt (Fintype.card I) := one_mul _

theorem edgeStep_inCube
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ)
    (hx : InCube x) (hω : ∀ i, |ω i| = 1)
    (hγ : 0 ≤ γ)
    (hδ : δ = γ * sqrt (Fintype.card I)) :
    InCube (edgeStep δ γ v x₀ c x ω) := by
  intro i
  by_cases hi : i ∈ activeCoordinates δ x
  · rw [edgeStep]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      edgeIncrement_apply_eq_zero_of_active δ v x₀ c x ω hi,
      mul_zero, add_zero]
    exact hx i
  · have hxi : |x i| < 1 - δ := by
      simpa only [mem_activeCoordinates, not_le] using hi
    have hinc := abs_edgeIncrement_le_sqrt_card
      δ v x₀ c x ω hω i
    rw [edgeStep]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      |x i + γ * edgeIncrement δ v x₀ c x ω i| ≤
          |x i| + |γ * edgeIncrement δ v x₀ c x ω i| :=
        abs_add_le _ _
      _ = |x i| + γ * |edgeIncrement δ v x₀ c x ω i| := by
        rw [abs_mul, abs_of_nonneg hγ]
      _ ≤ |x i| + γ * sqrt (Fintype.card I) := by gcongr
      _ ≤ 1 := by rw [← hδ]; linarith

theorem edgeStep_scaledDiscrepancy_le
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ)
    (hx : ∀ j, |scaledDiscrepancy (v j) x₀ x| ≤ c j)
    (hω : ∀ i, |ω i| = 1) (hγ : 0 ≤ γ)
    (hδ : δ = γ * sqrt (Fintype.card I)) :
    ∀ j, |scaledDiscrepancy (v j) x₀
      (edgeStep δ γ v x₀ c x ω)| ≤ c j := by
  intro j
  by_cases hv : l2Norm (v j) = 0
  · simpa [scaledDiscrepancy, normalizedConstraint, hv] using hx j
  by_cases hj : j ∈ activeDiscrepancies δ v x₀ c x
  · rw [scaledDiscrepancy_edgeStep,
      inner_edgeIncrement_eq_zero_of_active δ v x₀ c x ω hj,
      mul_zero, add_zero]
    exact hx j
  · have hvpos : 0 < l2Norm (v j) :=
      lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hv)
    have hy : |scaledDiscrepancy (v j) x₀ x| < c j - δ := by
      simpa only [mem_activeDiscrepancies, hvpos, true_and, not_le] using hj
    have hinc := abs_inner_edgeIncrement_le_sqrt_card
      δ v x₀ c x ω hω j
    rw [scaledDiscrepancy_edgeStep]
    calc
      |scaledDiscrepancy (v j) x₀ x + γ *
          inner ℝ (normalizedConstraint (v j))
            (edgeIncrement δ v x₀ c x ω)| ≤
          |scaledDiscrepancy (v j) x₀ x| +
            |γ * inner ℝ (normalizedConstraint (v j))
              (edgeIncrement δ v x₀ c x ω)| := abs_add_le _ _
      _ = |scaledDiscrepancy (v j) x₀ x| + γ *
            |inner ℝ (normalizedConstraint (v j))
              (edgeIncrement δ v x₀ c x ω)| := by
        rw [abs_mul, abs_of_nonneg hγ]
      _ ≤ |scaledDiscrepancy (v j) x₀ x| +
            γ * sqrt (Fintype.card I) := by gcongr
      _ ≤ c j := by rw [← hδ]; linarith

theorem edgeWalk_inCube
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (hx₀ : InCube x₀) (hγ : 0 ≤ γ)
    (hδ : δ = γ * sqrt (Fintype.card I)) :
    ∀ t, InCube (edgeWalk δ γ v x₀ c t) := by
  intro t
  induction t with
  | zero => simpa [edgeWalk] using hx₀
  | succ t ht =>
      rw [edgeWalk_succ]
      exact edgeStep_inCube δ γ v x₀ c _ _ ht
        (edgeChoice_isSign γ δ t v x₀ c _) hγ hδ

theorem edgeWalk_scaledDiscrepancy_le
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (hγ : 0 ≤ γ)
    (hδ : δ = γ * sqrt (Fintype.card I)) :
    ∀ t j, |scaledDiscrepancy (v j) x₀
      (edgeWalk δ γ v x₀ c t)| ≤ c j := by
  intro t
  induction t with
  | zero =>
      intro j
      simpa [edgeWalk, scaledDiscrepancy] using hc j
  | succ t ht =>
      rw [edgeWalk_succ]
      exact edgeStep_scaledDiscrepancy_le δ γ v x₀ c _ _ ht
        (edgeChoice_isSign γ δ t v x₀ c _) hγ hδ

theorem activeCoordinates_mono_edgeStep
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ) :
    activeCoordinates δ x ⊆
      activeCoordinates δ (edgeStep δ γ v x₀ c x ω) := by
  intro i hi
  rw [mem_activeCoordinates]
  rw [edgeStep]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    edgeIncrement_apply_eq_zero_of_active δ v x₀ c x ω hi,
    mul_zero, add_zero]
  exact mem_activeCoordinates.mp hi

theorem activeDiscrepancies_mono_edgeStep
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (x : WalkSpace I) (ω : I → ℝ) :
    activeDiscrepancies δ v x₀ c x ⊆
      activeDiscrepancies δ v x₀ c
        (edgeStep δ γ v x₀ c x ω) := by
  intro j hj
  rw [mem_activeDiscrepancies]
  have hj' := (mem_activeDiscrepancies.mp hj)
  refine ⟨hj'.1, ?_⟩
  rw [scaledDiscrepancy_edgeStep,
    inner_edgeIncrement_eq_zero_of_active δ v x₀ c x ω hj,
    mul_zero, add_zero]
  exact hj'.2

theorem activeCoordinates_mono_edgeWalk
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) {s t : ℕ} (hst : s ≤ t) :
    activeCoordinates δ (edgeWalk δ γ v x₀ c s) ⊆
      activeCoordinates δ (edgeWalk δ γ v x₀ c t) := by
  induction t, hst using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ t hst ih =>
      exact ih.trans (by
        rw [edgeWalk_succ]
        exact activeCoordinates_mono_edgeStep δ γ v x₀ c _ _)

theorem activeDiscrepancies_mono_edgeWalk
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) {s t : ℕ} (hst : s ≤ t) :
    activeDiscrepancies δ v x₀ c (edgeWalk δ γ v x₀ c s) ⊆
      activeDiscrepancies δ v x₀ c (edgeWalk δ γ v x₀ c t) := by
  induction t, hst using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ t hst ih =>
      exact ih.trans (by
        rw [edgeWalk_succ]
        exact activeDiscrepancies_mono_edgeStep δ γ v x₀ c _ _)

theorem one_le_rowPotential_of_near_boundary
    (γ δ : ℝ) (t : ℕ) (a y : ℝ)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδSmall : δ ≤ 1 / 4)
    (htime : γ ^ 2 * (t : ℝ) ≤ 5)
    (hnear : a - δ ≤ |y|) :
    1 ≤ rowPotential γ t a y := by
  let Q : ℝ := (a / 5) ^ 2 * γ ^ 2 * (t : ℝ) / 2
  have hQ : Q ≤ a ^ 2 / 10 := by
    have hmul := mul_le_mul_of_nonneg_left htime
      (div_nonneg (sq_nonneg (a / 5)) (by norm_num : (0 : ℝ) ≤ 2))
    dsimp only [Q]
    nlinarith
  by_cases hlarge : 16 * δ ≤ 3 * a
  · have hprod : 16 * a * δ ≤ 3 * a ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlarge ha]
    by_cases hy : 0 ≤ y
    · have hay : a - δ ≤ y := by simpa [abs_of_nonneg hy] using hnear
      have haymul : a * (a - δ) ≤ a * y :=
        mul_le_mul_of_nonneg_left hay ha
      have hexponent :
          0 ≤ -a ^ 2 / 16 + a / 5 * y - Q := by
        nlinarith
      have hone : 1 ≤ signedRowPotential 1 γ t a y := by
        rw [signedRowPotential, entropyWeight, ← exp_add]
        have heq : -a ^ 2 / 16 +
            (1 * (a / 5) * y - (a / 5) ^ 2 * γ ^ 2 * (t : ℝ) / 2) =
            -a ^ 2 / 16 + a / 5 * y - Q := by
          dsimp only [Q]
          ring
        rw [heq]
        simpa only [exp_zero] using exp_le_exp.mpr hexponent
      exact hone.trans (le_add_of_nonneg_right
        (signedRowPotential_nonneg (-1) γ t a y))
    · have hy' : y ≤ 0 := le_of_not_ge hy
      have hay : a - δ ≤ -y := by simpa [abs_of_nonpos hy'] using hnear
      have haymul : a * (a - δ) ≤ a * (-y) :=
        mul_le_mul_of_nonneg_left hay ha
      have hexponent :
          0 ≤ -a ^ 2 / 16 + (-1) * (a / 5) * y - Q := by
        nlinarith
      have hone : 1 ≤ signedRowPotential (-1) γ t a y := by
        rw [signedRowPotential, entropyWeight, ← exp_add]
        have heq : -a ^ 2 / 16 +
            ((-1) * (a / 5) * y - (a / 5) ^ 2 * γ ^ 2 * (t : ℝ) / 2) =
            -a ^ 2 / 16 + (-1) * (a / 5) * y - Q := by
          dsimp only [Q]
          ring
        rw [heq]
        simpa only [exp_zero] using exp_le_exp.mpr hexponent
      exact hone.trans (le_add_of_nonneg_left
        (signedRowPotential_nonneg 1 γ t a y))
  · have haUpper : a < 4 / 3 := by
      have : 3 * a < 16 * δ := lt_of_not_ge hlarge
      nlinarith
    have haSq : 13 * a ^ 2 / 80 ≤ 1 / 2 := by
      nlinarith [sq_nonneg (a - 4 / 3)]
    have hbase : -1 / 2 ≤ -a ^ 2 / 16 - Q := by
      nlinarith
    let z : ℝ := a / 5 * y
    let base : ℝ := -a ^ 2 / 16 - Q
    have hsum : 1 ≤ (1 + (base + z)) + (1 + (base - z)) := by
      dsimp only [base]
      nlinarith
    calc
      1 ≤ (1 + (base + z)) + (1 + (base - z)) := hsum
      _ ≤ exp (base + z) + exp (base - z) :=
        add_le_add (by simpa [add_comm] using add_one_le_exp (base + z))
          (by simpa [add_comm] using add_one_le_exp (base - z))
      _ = rowPotential γ t a y := by
        unfold rowPotential signedRowPotential entropyWeight
        rw [← exp_add, ← exp_add]
        dsimp only [base, z, Q]
        congr 1 <;> ring

theorem edgeWalk_score_sum
    (δ γ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ)
    (c : J → ℝ) (t : ℕ) :
    edgeScore γ 0 v x₀ c (toWalk x₀) +
        γ ^ 2 * ∑ s ∈ Finset.range t,
          (Module.finrank ℝ
            (edgeSubspace δ v x₀ c (edgeWalk δ γ v x₀ c s)) : ℝ) ≤
      edgeScore γ t v x₀ c (edgeWalk δ γ v x₀ c t) := by
  induction t with
  | zero => simp
  | succ t ht =>
      rw [sum_range_succ]
      calc
        edgeScore γ 0 v x₀ c (toWalk x₀) + γ ^ 2 *
            ((∑ s ∈ Finset.range t,
              (Module.finrank ℝ (edgeSubspace δ v x₀ c
                (edgeWalk δ γ v x₀ c s)) : ℝ)) +
              (Module.finrank ℝ (edgeSubspace δ v x₀ c
                (edgeWalk δ γ v x₀ c t)) : ℝ)) =
            (edgeScore γ 0 v x₀ c (toWalk x₀) + γ ^ 2 *
              ∑ s ∈ Finset.range t,
                (Module.finrank ℝ (edgeSubspace δ v x₀ c
                  (edgeWalk δ γ v x₀ c s)) : ℝ)) +
              γ ^ 2 * (Module.finrank ℝ (edgeSubspace δ v x₀ c
                (edgeWalk δ γ v x₀ c t)) : ℝ) := by ring
        _ ≤ edgeScore γ t v x₀ c (edgeWalk δ γ v x₀ c t) +
              γ ^ 2 * (Module.finrank ℝ (edgeSubspace δ v x₀ c
                (edgeWalk δ γ v x₀ c t)) : ℝ) :=
          add_le_add ht (le_refl _)
        _ ≤ edgeScore γ (t + 1) v x₀ c
              (edgeWalk δ γ v x₀ c (t + 1)) :=
          edgeWalk_score_step δ γ v x₀ c t

theorem card_le_finrank_add_active
    (δ : ℝ) (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (x : WalkSpace I) :
    Fintype.card I ≤
      Module.finrank ℝ (edgeSubspace δ v x₀ c x) +
        (activeCoordinates δ x).card +
        (activeDiscrepancies δ v x₀ c x).card := by
  have h := card_sub_tight_card_le_finrank
    (fun j ↦ normalizedConstraint (v j))
    (activeCoordinates δ x) (activeDiscrepancies δ v x₀ c x)
  change Fintype.card I -
      ((activeCoordinates δ x).card +
        (activeDiscrepancies δ v x₀ c x).card) ≤
    Module.finrank ℝ (edgeSubspace δ v x₀ c x) at h
  omega

theorem card_activeDiscrepancies_le_potential
    (γ δ : ℝ) (t : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) (x : WalkSpace I)
    (hc : ∀ j, 0 ≤ c j) (hδ : 0 ≤ δ)
    (hδSmall : δ ≤ 1 / 4)
    (htime : γ ^ 2 * (t : ℝ) ≤ 5) :
    ((activeDiscrepancies δ v x₀ c x).card : ℝ) ≤
      discrepancyPotential γ t v x₀ c x := by
  let A := activeDiscrepancies δ v x₀ c x
  calc
    (A.card : ℝ) = ∑ _j ∈ A, (1 : ℝ) := by simp [A]
    _ ≤ ∑ j ∈ A,
        rowPotential γ t (c j) (scaledDiscrepancy (v j) x₀ x) := by
      apply sum_le_sum
      intro j hj
      exact one_le_rowPotential_of_near_boundary γ δ t (c j)
        (scaledDiscrepancy (v j) x₀ x) (hc j) hδ hδSmall htime
        ((mem_activeDiscrepancies.mp hj).2)
    _ ≤ ∑ j,
        rowPotential γ t (c j) (scaledDiscrepancy (v j) x₀ x) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun j hj₁ hj₂ ↦ rowPotential_nonneg γ t (c j)
          (scaledDiscrepancy (v j) x₀ x))
    _ = discrepancyPotential γ t v x₀ c x := rfl

theorem norm_sq_le_card_of_inCube (x : WalkSpace I) (hx : InCube x) :
    ‖x‖ ^ 2 ≤ Fintype.card I := by
  rw [norm_walkSpace_sq]
  calc
    ∑ i, x i ^ 2 ≤ ∑ _i : I, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hsq := mul_self_le_mul_self (abs_nonneg (x i)) (hx i)
      nlinarith [sq_abs (x i)]
    _ = Fintype.card I := by simp

theorem edgeWalk_terminal_half
    (δ γ : ℝ) (T : ℕ)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (hx₀ : InCube x₀) (hc : ∀ j, 0 ≤ c j)
    (hentropy : (∑ j, exp (-(c j) ^ 2 / 16)) ≤
      (Fintype.card I : ℝ) / 16)
    (hγ : 0 ≤ γ)
    (hδEq : δ = γ * sqrt (Fintype.card I))
    (hδ : 0 ≤ δ) (hδSmall : δ ≤ 1 / 4)
    (htime : γ ^ 2 * (T : ℝ) = 5) :
    Fintype.card I ≤ 2 *
      (activeCoordinates δ (edgeWalk δ γ v x₀ c T)).card := by
  let xT := edgeWalk δ γ v x₀ c T
  let C := (activeCoordinates δ xT).card
  let D := (activeDiscrepancies δ v x₀ c xT).card
  let N : ℝ := Fintype.card I
  by_contra hhalf
  have hClt : 2 * C < Fintype.card I := by
    exact Nat.lt_of_not_ge hhalf
  have hNpos : 0 < N := by
    dsimp only [N]
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le (2 * C)) hClt)
  have hrank (s : ℕ) (hs : s ∈ Finset.range T) :
      N - C - D ≤
        (Module.finrank ℝ
          (edgeSubspace δ v x₀ c (edgeWalk δ γ v x₀ c s)) : ℝ) := by
    have hsT : s ≤ T := Nat.le_of_lt (Finset.mem_range.mp hs)
    have hcoord := Finset.card_le_card
      (activeCoordinates_mono_edgeWalk δ γ v x₀ c hsT)
    have hdisc := Finset.card_le_card
      (activeDiscrepancies_mono_edgeWalk δ γ v x₀ c hsT)
    have hdim := card_le_finrank_add_active δ v x₀ c
      (edgeWalk δ γ v x₀ c s)
    have hcoordR :
        ((activeCoordinates δ (edgeWalk δ γ v x₀ c s)).card : ℝ) ≤ C := by
      exact_mod_cast hcoord
    have hdiscR :
        ((activeDiscrepancies δ v x₀ c
          (edgeWalk δ γ v x₀ c s)).card : ℝ) ≤ D := by
      exact_mod_cast hdisc
    have hdimR : N ≤
        (Module.finrank ℝ
          (edgeSubspace δ v x₀ c (edgeWalk δ γ v x₀ c s)) : ℝ) +
        (activeCoordinates δ (edgeWalk δ γ v x₀ c s)).card +
        (activeDiscrepancies δ v x₀ c
          (edgeWalk δ γ v x₀ c s)).card := by
      dsimp only [N]
      exact_mod_cast hdim
    linarith
  have hrankSum : (T : ℝ) * (N - C - D) ≤
      ∑ s ∈ Finset.range T,
        (Module.finrank ℝ
          (edgeSubspace δ v x₀ c (edgeWalk δ γ v x₀ c s)) : ℝ) := by
    calc
      (T : ℝ) * (N - C - D) =
          ∑ _s ∈ Finset.range T, (N - C - D) := by
        simp
        ring
      _ ≤ _ := sum_le_sum fun s hs ↦ hrank s hs
  have hscore := edgeWalk_score_sum δ γ v x₀ c T
  have hprogress :
      edgeScore γ 0 v x₀ c (toWalk x₀) + 5 * (N - C - D) ≤
        edgeScore γ T v x₀ c xT := by
    have hmul := mul_le_mul_of_nonneg_left hrankSum (sq_nonneg γ)
    calc
      edgeScore γ 0 v x₀ c (toWalk x₀) + 5 * (N - C - D) =
          edgeScore γ 0 v x₀ c (toWalk x₀) +
            γ ^ 2 * ((T : ℝ) * (N - C - D)) := by
        rw [← htime]
        ring
      _ ≤ edgeScore γ 0 v x₀ c (toWalk x₀) + γ ^ 2 *
          ∑ s ∈ Finset.range T,
            (Module.finrank ℝ (edgeSubspace δ v x₀ c
              (edgeWalk δ γ v x₀ c s)) : ℝ) := by linarith
      _ ≤ edgeScore γ T v x₀ c xT := hscore
  have hD : (D : ℝ) ≤ discrepancyPotential γ T v x₀ c xT := by
    exact card_activeDiscrepancies_le_potential γ δ T v x₀ c xT hc
      hδ hδSmall htime.le
  have hP0 : discrepancyPotential γ 0 v x₀ c (toWalk x₀) ≤ N / 8 := by
    rw [discrepancyPotential_zero]
    change 2 * ∑ j, exp (-(c j) ^ 2 / 16) ≤ N / 8
    linarith
  have hxTCube : InCube xT :=
    edgeWalk_inCube δ γ v x₀ c hx₀ hγ hδEq T
  have hxTNorm : ‖xT‖ ^ 2 ≤ N :=
    norm_sq_le_card_of_inCube xT hxTCube
  have hx₀Norm : 0 ≤ ‖toWalk x₀‖ ^ 2 := sq_nonneg _
  have hlower : -5 * (N / 8) + 5 * (N - C) ≤ ‖xT‖ ^ 2 := by
    dsimp only [xT] at hprogress hD hxTNorm ⊢
    simp only [edgeScore] at hprogress
    nlinarith
  have hCltR : 2 * (C : ℝ) < N := by
    dsimp only [N]
    exact_mod_cast hClt
  nlinarith

theorem exists_walk_parameters (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧
      let γ : ℝ := 1 / (q : ℝ)
      let δ : ℝ := γ * sqrt (Fintype.card I)
      let T : ℕ := 5 * q ^ 2
      0 ≤ γ ∧ 0 ≤ δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ε ∧
        γ ^ 2 * (T : ℝ) = 5 := by
  obtain ⟨q, hq⟩ := exists_nat_gt
    (max 1 (max (4 * sqrt (Fintype.card I))
      (sqrt (Fintype.card I) / ε)))
  have hqOne : (1 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq
  have hqposR : (0 : ℝ) < q := lt_trans (by norm_num) hqOne
  have hqpos : 0 < q := by exact_mod_cast hqposR
  have hqFour : 4 * sqrt (Fintype.card I) < (q : ℝ) := by
    exact lt_of_le_of_lt (le_trans (le_max_left _ _)
      (le_max_right 1 _)) hq
  have hqEpsilon : sqrt (Fintype.card I) / ε < (q : ℝ) := by
    exact lt_of_le_of_lt (le_trans (le_max_right _ _)
      (le_max_right _ _)) hq
  refine ⟨q, hqpos, ?_⟩
  dsimp only
  have hγ : 0 ≤ (1 : ℝ) / q := by positivity
  have hδ : 0 ≤ (1 / (q : ℝ)) * sqrt (Fintype.card I) := by positivity
  have hδForm : (1 / (q : ℝ)) * sqrt (Fintype.card I) =
      sqrt (Fintype.card I) / q := by ring
  have hδSmall : (1 / (q : ℝ)) * sqrt (Fintype.card I) ≤ 1 / 4 := by
    rw [hδForm, div_le_iff₀ hqposR]
    nlinarith
  have hδEpsilon :
      (1 / (q : ℝ)) * sqrt (Fintype.card I) ≤ ε := by
    rw [hδForm, div_le_iff₀ hqposR]
    have hsqrt : sqrt (Fintype.card I) < (q : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hqEpsilon
      nlinarith
    linarith
  refine ⟨hγ, hδ, hδSmall, hδEpsilon, ?_⟩
  push_cast
  field_simp

theorem exists_approximate_partialColoring
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (hx₀ : InCube x₀) (hc : ∀ j, 0 ≤ c j)
    (hentropy : (∑ j, exp (-(c j) ^ 2 / 16)) ≤
      (Fintype.card I : ℝ) / 16)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : I → ℝ,
      InCube x ∧
        Fintype.card I ≤ 2 * (approximateFixedCoordinates ε x).card ∧
        ∀ j, |dot (x - x₀) (v j)| ≤ c j * l2Norm (v j) := by
  obtain ⟨q, hq, hγ, hδ, hδSmall, hδEpsilon, htime⟩ :=
    exists_walk_parameters (I := I) ε hε
  let γ : ℝ := 1 / (q : ℝ)
  let δ : ℝ := γ * sqrt (Fintype.card I)
  let T : ℕ := 5 * q ^ 2
  let xT : WalkSpace I := edgeWalk δ γ v x₀ c T
  have hγ' : 0 ≤ γ := hγ
  have hδ' : 0 ≤ δ := hδ
  have hδSmall' : δ ≤ 1 / 4 := hδSmall
  have hδEpsilon' : δ ≤ ε := hδEpsilon
  have htime' : γ ^ 2 * (T : ℝ) = 5 := htime
  have hhalf : Fintype.card I ≤
      2 * (activeCoordinates δ xT).card := by
    exact edgeWalk_terminal_half δ γ T v x₀ c hx₀ hc hentropy
      hγ' rfl hδ' hδSmall' htime'
  have hxTCube : InCube xT :=
    edgeWalk_inCube δ γ v x₀ c hx₀ hγ' rfl T
  have hnormalized : ∀ j,
      |scaledDiscrepancy (v j) x₀ xT| ≤ c j :=
    edgeWalk_scaledDiscrepancy_le δ γ v x₀ c hc hγ' rfl T
  let x : I → ℝ := fun i ↦ xT i
  refine ⟨x, hxTCube, ?_, ?_⟩
  · have hsubset : activeCoordinates δ xT ⊆
        approximateFixedCoordinates ε x := by
      intro i hi
      rw [mem_approximateFixedCoordinates]
      have hi' := mem_activeCoordinates.mp hi
      dsimp only [x]
      linarith
    exact hhalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsubset))
  · intro j
    by_cases hv : l2Norm (v j) = 0
    · rw [dot_eq_zero_of_l2Norm_eq_zero (x - x₀) (v j) hv, hv]
      simp
    · have hvpos : 0 < l2Norm (v j) :=
        lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hv)
      have hscale := scaledDiscrepancy_mul_l2Norm hvpos x₀ xT
      have hnormNonneg : 0 ≤ l2Norm (v j) := sqrt_nonneg _
      change |dot (fun i ↦ xT i - x₀ i) (v j)| ≤ c j * l2Norm (v j)
      rw [← hscale, abs_mul, abs_of_nonneg hnormNonneg]
      exact mul_le_mul_of_nonneg_right (hnormalized j) hnormNonneg

omit [DecidableEq J] in

theorem partialColoringPrinciple (I : Type u) (J : Type v)
    [Fintype I] [Fintype J] [DecidableEq I] :
    PartialColoringPrinciple I J := by
  letI : DecidableEq J := Classical.decEq J
  intro v x₀ c hx₀ hc hentropy
  apply hasPartialColoring_of_approximate v x₀ c
  intro ε hε
  exact exists_approximate_partialColoring v x₀ c hx₀ hc hentropy ε hε

end EdgeWalk

end
end

section


noncomputable section

structure PairedSignData (n : ℕ) where
  C : Finset ℕ
  Se : Finset ℕ
  So : Finset ℕ
  cover : C ∪ Se ∪ So = Finset.Icc 1 (2 * n)
  disjoint_C_Se : Disjoint C Se
  disjoint_C_So : Disjoint C So
  disjoint_Se_So : Disjoint Se So
  epsC : ℕ → ℝ
  epsE : ℕ → ℝ
  epsO : ℕ → ℝ
  epsC_isSign : ∀ k ∈ C, epsC k = 1 ∨ epsC k = -1
  epsE_isSign : ∀ k ∈ Se, epsE k = 1 ∨ epsE k = -1
  epsO_isSign : ∀ k ∈ So, epsO k = 1 ∨ epsO k = -1

def PairedSignData.positiveCoefficient {n : ℕ} (D : PairedSignData n)
    (k : ℕ) : ℂ :=
  if k ∈ D.C then D.epsC k
  else if k ∈ D.Se then D.epsE k
  else D.epsO k

def PairedSignData.negativeCoefficient {n : ℕ} (D : PairedSignData n)
    (k : ℕ) : ℂ :=
  if k ∈ D.C then D.epsC k
  else if k ∈ D.Se then -D.epsE k
  else -D.epsO k

def PairedSignData.coeff {n : ℕ} (D : PairedSignData n) :
    Fin (4 * n + 1) → ℂ := fun j ↦
  if (j : ℕ) < 2 * n then D.negativeCoefficient (2 * n - j)
  else if (j : ℕ) = 2 * n then 1
  else D.positiveCoefficient ((j : ℕ) - 2 * n)

private theorem PairedSignData.disjoint_CSe_So {n : ℕ}
    (D : PairedSignData n) : Disjoint (D.C ∪ D.Se) D.So := by
  rw [Finset.disjoint_left]
  intro k hk hko
  simp only [Finset.mem_union] at hk
  rcases hk with hkc | hke
  · exact (Finset.disjoint_left.mp D.disjoint_C_So) hkc hko
  · exact (Finset.disjoint_left.mp D.disjoint_Se_So) hke hko

private theorem PairedSignData.C_subset {n : ℕ} (D : PairedSignData n) :
    D.C ⊆ Finset.Icc 1 (2 * n) := by
  intro k hk
  rw [← D.cover]
  simp [hk]

private theorem PairedSignData.Se_subset {n : ℕ} (D : PairedSignData n) :
    D.Se ⊆ Finset.Icc 1 (2 * n) := by
  intro k hk
  rw [← D.cover]
  simp [hk]

private theorem PairedSignData.So_subset {n : ℕ} (D : PairedSignData n) :
    D.So ⊆ Finset.Icc 1 (2 * n) := by
  intro k hk
  rw [← D.cover]
  simp [hk]

theorem PairedSignData.coeff_isSign {n : ℕ} (D : PairedSignData n) :
    ∀ j, IsSign (D.coeff j) := by
  intro j
  by_cases hjlt : (j : ℕ) < 2 * n
  · have hk : 2 * n - (j : ℕ) ∈ Finset.Icc 1 (2 * n) := by
      simp only [Finset.mem_Icc]
      omega
    rw [← D.cover] at hk
    simp only [Finset.mem_union] at hk
    simp only [PairedSignData.coeff, ite_eq_left hjlt,
      PairedSignData.negativeCoefficient]
    by_cases hC : 2 * n - (j : ℕ) ∈ D.C
    · rw [ite_eq_left hC]
      rcases D.epsC_isSign _ hC with h | h <;> simp [h, IsSign]
    · rw [ite_eq_right hC]
      by_cases hE : 2 * n - (j : ℕ) ∈ D.Se
      · rw [ite_eq_left hE]
        rcases D.epsE_isSign _ hE with h | h <;> simp [h, IsSign]
      · rw [ite_eq_right hE]
        have hO : 2 * n - (j : ℕ) ∈ D.So := by
          rcases hk with (hC' | hE') | hO
          · exact (hC hC').elim
          · exact (hE hE').elim
          · exact hO
        rcases D.epsO_isSign _ hO with h | h <;> simp [h, IsSign]
  · by_cases hjeq : (j : ℕ) = 2 * n
    · simp [PairedSignData.coeff, hjeq, IsSign]
    · have hjgt : 2 * n < (j : ℕ) := by omega
      have hk : (j : ℕ) - 2 * n ∈ Finset.Icc 1 (2 * n) := by
        simp only [Finset.mem_Icc]
        have hjtop : (j : ℕ) ≤ 4 * n := by omega
        omega
      rw [← D.cover] at hk
      simp only [Finset.mem_union] at hk
      simp only [PairedSignData.coeff, ite_eq_right hjlt, ite_eq_right hjeq,
        PairedSignData.positiveCoefficient]
      by_cases hC : (j : ℕ) - 2 * n ∈ D.C
      · rw [ite_eq_left hC]
        rcases D.epsC_isSign _ hC with h | h <;> simp [h, IsSign]
      · rw [ite_eq_right hC]
        by_cases hE : (j : ℕ) - 2 * n ∈ D.Se
        · rw [ite_eq_left hE]
          rcases D.epsE_isSign _ hE with h | h <;> simp [h, IsSign]
        · rw [ite_eq_right hE]
          have hO : (j : ℕ) - 2 * n ∈ D.So := by
            rcases hk with (hC' | hE') | hO
            · exact (hC hC').elim
            · exact (hE hE').elim
            · exact hO
          rcases D.epsO_isSign _ hO with h | h <;> simp [h, IsSign]

private theorem sum_range_center_sub {n : ℕ} (D : PairedSignData n)
    (z : ℂ) :
    (∑ j ∈ Finset.range (2 * n),
        D.negativeCoefficient (2 * n - j) * z ^ j) =
      ∑ k ∈ Finset.Icc 1 (2 * n),
        D.negativeCoefficient k * z ^ (2 * n - k) := by
  classical
  apply sum_bij (fun j _ ↦ 2 * n - j)
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨2 * n - k, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    congr 2
    omega

private theorem sum_range_center_add {n : ℕ} (D : PairedSignData n)
    (z : ℂ) :
    (∑ j ∈ Finset.range (2 * n),
        D.positiveCoefficient (j + 1) * z ^ (2 * n + (j + 1))) =
      ∑ k ∈ Finset.Icc 1 (2 * n),
        D.positiveCoefficient k * z ^ (2 * n + k) := by
  classical
  apply sum_bij (fun j _ ↦ j + 1)
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro a ha b hb hab
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨k - 1, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j hj
    rfl

private theorem PairedSignData.sum_positive_partition {n : ℕ}
    (D : PairedSignData n) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 (2 * n), D.positiveCoefficient k * f k) =
      (∑ k ∈ D.C, (D.epsC k : ℂ) * f k) +
      (∑ k ∈ D.Se, (D.epsE k : ℂ) * f k) +
      ∑ k ∈ D.So, (D.epsO k : ℂ) * f k := by
  classical
  rw [← D.cover, sum_union D.disjoint_CSe_So,
    sum_union D.disjoint_C_Se]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro k hk
      simp [PairedSignData.positiveCoefficient, hk]
    · apply sum_congr rfl
      intro k hk
      have hnotC : k ∉ D.C := fun hC ↦
        (Finset.disjoint_left.mp D.disjoint_C_Se) hC hk
      simp [PairedSignData.positiveCoefficient, hk, hnotC]
  · apply sum_congr rfl
    intro k hk
    have hnotC : k ∉ D.C := fun hC ↦
      (Finset.disjoint_left.mp D.disjoint_C_So) hC hk
    have hnotE : k ∉ D.Se := fun hE ↦
      (Finset.disjoint_left.mp D.disjoint_Se_So) hE hk
    simp [PairedSignData.positiveCoefficient, hnotC, hnotE]

private theorem PairedSignData.sum_negative_partition {n : ℕ}
    (D : PairedSignData n) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 (2 * n), D.negativeCoefficient k * f k) =
      (∑ k ∈ D.C, (D.epsC k : ℂ) * f k) -
      (∑ k ∈ D.Se, (D.epsE k : ℂ) * f k) -
      ∑ k ∈ D.So, (D.epsO k : ℂ) * f k := by
  classical
  rw [← D.cover, sum_union D.disjoint_CSe_So,
    sum_union D.disjoint_C_Se]
  simp only [sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro k hk
      simp [PairedSignData.negativeCoefficient, hk]
    · apply sum_congr rfl
      intro k hk
      have hnotC : k ∉ D.C := fun hC ↦
        (Finset.disjoint_left.mp D.disjoint_C_Se) hC hk
      simp [PairedSignData.negativeCoefficient, hk, hnotC]
  · apply sum_congr rfl
    intro k hk
    have hnotC : k ∉ D.C := fun hC ↦
      (Finset.disjoint_left.mp D.disjoint_C_So) hC hk
    have hnotE : k ∉ D.Se := fun hE ↦
      (Finset.disjoint_left.mp D.disjoint_Se_So) hE hk
    simp [PairedSignData.negativeCoefficient, hnotC, hnotE]

private theorem sum_center_sub_factor {n : ℕ} (s : Finset ℕ)
    (eps : ℕ → ℝ) (hs : s ⊆ Finset.Icc 1 (2 * n))
    (z : ℂ) (hz : z ≠ 0) :
    (∑ k ∈ s, (eps k : ℂ) * z ^ (2 * n - k)) =
      z ^ (2 * n) * ∑ k ∈ s, (eps k : ℂ) * z⁻¹ ^ k := by
  classical
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ 2 * n := (Finset.mem_Icc.mp (hs hk)).2
  rw [pow_sub₀ z hz hkn, inv_pow]
  ring

private theorem sum_center_add_factor {n : ℕ} (s : Finset ℕ)
    (eps : ℕ → ℝ) (z : ℂ) :
    (∑ k ∈ s, (eps k : ℂ) * z ^ (2 * n + k)) =
      z ^ (2 * n) * ∑ k ∈ s, (eps k : ℂ) * z ^ k := by
  classical
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [pow_add]
  ring

theorem PairedSignData.eval_eq {n : ℕ} (D : PairedSignData n)
    (θ : ℝ) :
    (ofCoeffs (4 * n) D.coeff).eval (unitPoint θ) =
      unitPoint θ ^ (2 * n) *
        pairedLaurentValue D.C D.Se D.So D.epsC D.epsE D.epsO θ := by
  classical
  let z := unitPoint θ
  have hz : z ≠ 0 := unitPoint_ne_zero θ
  rw [eval_ofCoeffs]
  change (∑ i : Fin (4 * n + 1), D.coeff i * z ^ (i : ℕ)) = _
  let term : ℕ → ℂ := fun j ↦
    if hj : j < 4 * n + 1 then D.coeff ⟨j, hj⟩ * z ^ j else 0
  have hfin :
      (∑ i : Fin (4 * n + 1), D.coeff i * z ^ (i : ℕ)) =
        ∑ j ∈ Finset.range (4 * n + 1), term j := by
    rw [← Fin.sum_univ_eq_sum_range term (4 * n + 1)]
    apply sum_congr rfl
    intro i hi
    rw [show term (i : ℕ) = D.coeff i * z ^ (i : ℕ) by
      simp only [term, dite_eq_left i.isLt]]
  rw [hfin]
  rw [show 4 * n + 1 = 2 * n + (1 + 2 * n) by omega,
    sum_range_add]
  rw [sum_range_add (fun j ↦
    term (2 * n + j)) 1 (2 * n)]
  simp only [Finset.sum_range_one, Nat.add_zero]
  have hnegative :
      (∑ j ∈ Finset.range (2 * n),
          term j) =
        ∑ k ∈ Finset.Icc 1 (2 * n),
          D.negativeCoefficient k * z ^ (2 * n - k) := by
    rw [← sum_range_center_sub D z]
    apply sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hjtop : j < 4 * n + 1 := by omega
    rw [show term j = D.coeff ⟨j, hjtop⟩ * z ^ j by
      simp only [term, dite_eq_left hjtop]]
    simp only [PairedSignData.coeff, ite_eq_left hj]
  have hcenter : term (2 * n) = z ^ (2 * n) := by
    have hjtop : 2 * n < 4 * n + 1 := by omega
    rw [show term (2 * n) = D.coeff ⟨2 * n, hjtop⟩ * z ^ (2 * n) by
      simp only [term, dite_eq_left hjtop]]
    simp [PairedSignData.coeff]
  have hpositive :
      (∑ j ∈ Finset.range (2 * n),
          term (2 * n + (1 + j))) =
        ∑ k ∈ Finset.Icc 1 (2 * n),
          D.positiveCoefficient k * z ^ (2 * n + k) := by
    rw [← sum_range_center_add D z]
    apply sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hjtop : 2 * n + (1 + j) < 4 * n + 1 := by omega
    have hne : 2 * n + (1 + j) ≠ 2 * n := by omega
    rw [show term (2 * n + (1 + j)) =
        D.coeff ⟨2 * n + (1 + j), hjtop⟩ * z ^ (2 * n + (1 + j)) by
      simp only [term, dite_eq_left hjtop]]
    simp only [PairedSignData.coeff, ite_eq_right (by omega : ¬2 * n + (1 + j) < 2 * n),
      ite_eq_right hne]
    congr 2 <;> omega
  rw [hnegative, hcenter, hpositive]
  rw [D.sum_negative_partition (fun k ↦ z ^ (2 * n - k)),
    D.sum_positive_partition (fun k ↦ z ^ (2 * n + k))]
  rw [sum_center_sub_factor D.C D.epsC D.C_subset z hz,
    sum_center_sub_factor D.Se D.epsE D.Se_subset z hz,
    sum_center_sub_factor D.So D.epsO D.So_subset z hz,
    sum_center_add_factor D.C D.epsC z,
    sum_center_add_factor D.Se D.epsE z,
    sum_center_add_factor D.So D.epsO z]
  simp only [pairedLaurentValue, z]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

def PairedSignData.toCenteredPairedInput {n : ℕ} (D : PairedSignData n)
    (dangerous : ℝ → Prop)
    (hcosUpper : ∀ θ, |cosineSum D.C D.epsC θ| ≤ sqrt n)
    (hevenUpper : ∀ θ, |sineSum D.Se D.epsE θ| ≤ 6 * sqrt n)
    (hoddUpper : ∀ θ, |sineSum D.So D.epsO θ| ≤ 2 ^ 10 * sqrt n)
    (hcosLower : ∀ θ, InFundamentalAngle θ → ¬dangerous θ →
      (1 / 2 ^ 160 : ℝ) * sqrt n + 1 ≤
        2 * |cosineSum D.C D.epsC θ|)
    (hoddLower : ∀ θ, InFundamentalAngle θ → dangerous θ →
      10 * sqrt n ≤ |sineSum D.So D.epsO θ|) :
    CenteredPairedInput n where
  coeff := D.coeff
  coeff_isSign := D.coeff_isSign
  cosine := cosineSum D.C D.epsC
  evenSine := sineSum D.Se D.epsE
  oddSine := sineSum D.So D.epsO
  dangerous := dangerous
  eval_eq := fun θ ↦ D.eval_eq θ |>.trans
    (congrArg (unitPoint θ ^ (2 * n) * ·)
      (pairedLaurentValue_eq_assembledValue
        D.C D.Se D.So D.epsC D.epsE D.epsO θ))
  cosine_upper := hcosUpper
  evenSine_upper := hevenUpper
  oddSine_upper := hoddUpper
  cosine_lower_off_dangerous := hcosLower
  oddSine_lower_on_dangerous := hoddLower

def oddS (n : ℕ) : Finset ℕ :=
  (Finset.range n).image oddFrequency

@[simp] theorem mem_oddS {n k : ℕ} :
    k ∈ oddS n ↔ ∃ j < n, k = 2 * j + 1 := by
  simp [oddS, oddFrequency, eq_comm]

private theorem evenC_union_evenS {n t : ℕ}
    (hblock : 2 * evenT t + 2 ^ t ≤ n + 1) :
    evenC t ∪ evenS n t =
      (Finset.Icc 1 n).image (fun j ↦ 2 * j) := by
  classical
  ext k
  simp only [Finset.mem_union, mem_evenC, mem_evenS, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨j, ?_, rfl⟩
      have hjrange := evenCPrime_subset_range hblock hj
      simp only [Finset.mem_range] at hjrange
      have hjpos : 1 ≤ j := by
        rw [mem_evenCPrime] at hj
        rcases hj with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · have hT : 0 < evenT t := by simp [evenT]
          omega
        · have hT : 0 < evenT t := by simp [evenT]
          omega
      exact ⟨hjpos, by omega⟩
    · have hj' := (mem_evenSPrime n t j).mp hj
      exact ⟨j, ⟨hj'.1, hj'.2.1⟩, rfl⟩
  · rintro ⟨j, ⟨hjpos, hjn⟩, rfl⟩
    by_cases hjC : j ∈ evenCPrime t
    · exact Or.inl ⟨j, hjC, rfl⟩
    · exact Or.inr ⟨j, (mem_evenSPrime n t j).mpr ⟨hjpos, hjn, hjC⟩, rfl⟩

private theorem evenOdd_cover {n t : ℕ}
    (hblock : 2 * evenT t + 2 ^ t ≤ n + 1) :
    evenC t ∪ evenS n t ∪ oddS n = Finset.Icc 1 (2 * n) := by
  classical
  rw [evenC_union_evenS hblock]
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, mem_oddS]
  constructor
  · rintro (⟨j, ⟨hjpos, hjn⟩, rfl⟩ | ⟨j, hjn, rfl⟩)
    · omega
    · omega
  · intro hk
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
    · left
      refine ⟨j, ?_, hj.symm⟩
      omega
    · right
      exact ⟨j, by omega, hj⟩

private theorem evenC_disjoint_oddS (n t : ℕ) :
    Disjoint (evenC t) (oddS n) := by
  rw [Finset.disjoint_left]
  intro k hkC hkO
  rw [mem_evenC] at hkC
  rw [mem_oddS] at hkO
  obtain ⟨a, ha, rfl⟩ := hkC
  obtain ⟨b, hb, hab⟩ := hkO
  omega

private theorem evenS_disjoint_oddS (n t : ℕ) :
    Disjoint (evenS n t) (oddS n) := by
  rw [Finset.disjoint_left]
  intro k hkE hkO
  rw [mem_evenS] at hkE
  rw [mem_oddS] at hkO
  obtain ⟨a, ha, rfl⟩ := hkE
  obtain ⟨b, hb, hab⟩ := hkO
  omega

def evenCosineCoefficient (t k : ℕ) : ℝ :=
  ((cosineBlock t).coeff (k / 2)).re

def evenSineCoefficient (n t u k : ℕ) : ℝ :=
  ((evenRemainder n t u).coeff (k / 2)).re

def oddSineCoefficient (eps : ℕ → ℝ) (k : ℕ) : ℝ :=
  eps (k / 2)

private theorem evenCosineCoefficient_isSign {t k : ℕ} (hk : k ∈ evenC t) :
    evenCosineCoefficient t k = 1 ∨ evenCosineCoefficient t k = -1 := by
  rw [mem_evenC] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  have hdiv : 2 * j / 2 = j := by omega
  simp only [evenCosineCoefficient, hdiv]
  rw [mem_evenCPrime] at hj
  rcases hj with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [coeff_cosineBlock_first t a ha]
    rcases coeff_rudinShapiroP_eq_one_or_neg_one ha with h | h <;>
      simp [h]
  · rw [coeff_cosineBlock_second t a ha]
    rcases coeff_rudinShapiroQ_eq_one_or_neg_one ha with h | h <;>
      simp [h]

private theorem evenSineCoefficient_isSign {n t u k : ℕ}
    (hprefix : n + 1 ≤ 2 ^ u) (hk : k ∈ evenS n t) :
    evenSineCoefficient n t u k = 1 ∨ evenSineCoefficient n t u k = -1 := by
  rw [mem_evenS] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  have hdiv : 2 * j / 2 = j := by omega
  simp only [evenSineCoefficient, hdiv]
  rcases coeff_evenRemainder_sign_of_mem_evenSPrime hprefix hj with h | h <;>
    simp [h]

private theorem oddSineCoefficient_isSign {n k : ℕ} {eps : ℕ → ℝ}
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) (hk : k ∈ oddS n) :
    oddSineCoefficient eps k = 1 ∨ oddSineCoefficient eps k = -1 := by
  rw [mem_oddS] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simpa [oddSineCoefficient, hdiv] using heps j

def concretePairedSignData (n t u : ℕ) (eps : ℕ → ℝ)
    (hblock : 2 * evenT t + 2 ^ t ≤ n + 1)
    (hprefix : n + 1 ≤ 2 ^ u)
    (heps : ∀ j, eps j = 1 ∨ eps j = -1) : PairedSignData n where
  C := evenC t
  Se := evenS n t
  So := oddS n
  cover := evenOdd_cover hblock
  disjoint_C_Se := evenC_disjoint_evenS n t
  disjoint_C_So := evenC_disjoint_oddS n t
  disjoint_Se_So := evenS_disjoint_oddS n t
  epsC := evenCosineCoefficient t
  epsE := evenSineCoefficient n t u
  epsO := oddSineCoefficient eps
  epsC_isSign := fun _ hk ↦ evenCosineCoefficient_isSign hk
  epsE_isSign := fun _ hk ↦ evenSineCoefficient_isSign hprefix hk
  epsO_isSign := fun _ hk ↦ oddSineCoefficient_isSign heps hk

private theorem eval_unitPoint_re_eq_cosine_support (p : Polynomial ℂ)
    (hreal : ∀ k ∈ p.support, (p.coeff k).im = 0) (θ : ℝ) :
    (p.eval (unitPoint θ)).re =
      ∑ k ∈ p.support, (p.coeff k).re * cos (k * θ) := by
  classical
  rw [eval_eq_sum, sum_def]
  change reLm (∑ k ∈ p.support, p.coeff k * unitPoint θ ^ k) = _
  rw [map_sum]
  apply sum_congr rfl
  intro k hk
  have hre : (unitPoint θ ^ k).re = cos (k * θ) := by
    have h := congrArg re (unitPoint_pow θ k)
    simpa only [add_re, ofReal_re, mul_re,
      ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, mul_one, add_zero] using h
  change (p.coeff k * unitPoint θ ^ k).re = _
  rw [mul_re, hreal k hk, zero_mul, sub_zero, hre]

private theorem eval_unitPoint_im_eq_sine_support (p : Polynomial ℂ)
    (hreal : ∀ k ∈ p.support, (p.coeff k).im = 0) (θ : ℝ) :
    (p.eval (unitPoint θ)).im =
      ∑ k ∈ p.support, (p.coeff k).re * sin (k * θ) := by
  classical
  rw [eval_eq_sum, sum_def]
  change imLm (∑ k ∈ p.support, p.coeff k * unitPoint θ ^ k) = _
  rw [map_sum]
  apply sum_congr rfl
  intro k hk
  have him : (unitPoint θ ^ k).im = sin (k * θ) := by
    have h := congrArg Complex.im (unitPoint_pow θ k)
    simpa only [Complex.add_im, ofReal_re, mul_im,
      ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      mul_one, add_zero, zero_add] using h
  change (p.coeff k * unitPoint θ ^ k).im = _
  rw [mul_im, hreal k hk, zero_mul, add_zero, him]

private theorem cosineBlock_coeff_im_eq_zero {t k : ℕ}
    (hk : k ∈ (cosineBlock t).support) :
    ((cosineBlock t).coeff k).im = 0 := by
  rw [support_cosineBlock] at hk
  rw [mem_evenCPrime] at hk
  rcases hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [coeff_cosineBlock_first t j hj]
    rcases coeff_rudinShapiroP_eq_one_or_neg_one hj with h | h <;> simp [h]
  · rw [coeff_cosineBlock_second t j hj]
    rcases coeff_rudinShapiroQ_eq_one_or_neg_one hj with h | h <;> simp [h]

theorem cosineSum_evenC_eq_evenCosine (t : ℕ) (θ : ℝ) :
    cosineSum (evenC t) (evenCosineCoefficient t) θ =
      evenCosine t θ := by
  classical
  rw [cosineSum, evenC, sum_image]
  · rw [evenCosine]
    rw [eval_unitPoint_re_eq_cosine_support
      (cosineBlock t) (fun k hk ↦ cosineBlock_coeff_im_eq_zero hk)]
    rw [support_cosineBlock]
    apply sum_congr rfl
    intro j hj
    have hdiv : 2 * j / 2 = j := by omega
    simp only [evenCosineCoefficient, hdiv]
    congr 2
    push_cast
    ring
  · intro a ha b hb hab
    dsimp only at hab
    omega

private theorem coeff_evenRemainder_zero {n t u : ℕ} :
    (evenRemainder n t u).coeff 0 = 1 := by
  have hzero : 0 ∉ evenCPrime t := by
    rw [mem_evenCPrime]
    push Not
    constructor
    · intro j hj
      have hT : 0 < evenT t := by simp [evenT]
      omega
    · intro j hj
      have hT : 0 < evenT t := by simp [evenT]
      omega
  rw [evenRemainder, coeff_sub,
    coeff_polynomialPrefix, ite_eq_left (by omega),
    coeff_deletedEvenBlock_eq_zero_of_outside t 0 hzero, sub_zero]
  have hstable := coeff_rudinShapiroP_stable
    (a := 0) (b := u) (k := 0) (Nat.zero_le u) (by norm_num)
  simpa [rudinShapiroP] using hstable

private theorem support_evenRemainder {n t u : ℕ}
    (hu : t + 12 ≤ u) (hblock : 2 * evenT t + 2 ^ t ≤ n + 1)
    (hprefix : n + 1 ≤ 2 ^ u) :
    (evenRemainder n t u).support =
      insert 0 (evenSPrime n t) := by
  classical
  ext k
  simp only [mem_support_iff, Finset.mem_insert, ne_eq]
  constructor
  · intro hk
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      rw [mem_evenSPrime]
      have hklt : k < n + 1 := by
        by_contra hnot
        have hlarge : n + 1 ≤ k := Nat.le_of_not_gt hnot
        have hkC : k ∉ evenCPrime t := by
          intro hkC
          have hkrange := evenCPrime_subset_range hblock hkC
          simp only [Finset.mem_range] at hkrange
          omega
        apply hk
        rw [evenRemainder, coeff_sub,
          coeff_polynomialPrefix, ite_eq_right (by omega),
          coeff_deletedEvenBlock_eq_zero_of_outside t k hkC,
          sub_zero]
      refine ⟨by omega, by omega, ?_⟩
      intro hkC
      exact hk (coeff_evenRemainder_eq_zero_on_CPrime hu hblock hkC)
  · rintro (rfl | hk)
    · rw [coeff_evenRemainder_zero]
      norm_num
    · rcases coeff_evenRemainder_sign_of_mem_evenSPrime hprefix hk with h | h <;>
        rw [h] <;> norm_num

private theorem evenRemainder_coeff_im_eq_zero {n t u k : ℕ}
    (hu : t + 12 ≤ u) (hblock : 2 * evenT t + 2 ^ t ≤ n + 1)
    (hprefix : n + 1 ≤ 2 ^ u)
    (hk : k ∈ (evenRemainder n t u).support) :
    ((evenRemainder n t u).coeff k).im = 0 := by
  rw [support_evenRemainder hu hblock hprefix] at hk
  simp only [Finset.mem_insert] at hk
  rcases hk with rfl | hk
  · simp [coeff_evenRemainder_zero]
  · rcases coeff_evenRemainder_sign_of_mem_evenSPrime hprefix hk with h | h <;>
      simp [h]

theorem sineSum_evenS_eq_evenSine (n t u : ℕ)
    (hu : t + 12 ≤ u) (hblock : 2 * evenT t + 2 ^ t ≤ n + 1)
    (hprefix : n + 1 ≤ 2 ^ u) (θ : ℝ) :
    sineSum (evenS n t) (evenSineCoefficient n t u) θ =
      evenSine n t u θ := by
  classical
  rw [sineSum, evenS, sum_image]
  · rw [evenSine]
    rw [eval_unitPoint_im_eq_sine_support
      (evenRemainder n t u)
      (fun k hk ↦ evenRemainder_coeff_im_eq_zero hu hblock hprefix hk)]
    rw [support_evenRemainder hu hblock hprefix]
    rw [Finset.sum_insert]
    · simp only [Nat.cast_zero, zero_mul, sin_zero, mul_zero, zero_add]
      apply sum_congr rfl
      intro j hj
      have hdiv : 2 * j / 2 = j := by omega
      simp only [evenSineCoefficient, hdiv]
      congr 2
      push_cast
      ring
    · simp [mem_evenSPrime]
  · intro a ha b hb hab
    dsimp only at hab
    omega

theorem sineSum_oddS_eq_oddSineSum (n : ℕ) (eps : ℕ → ℝ) (θ : ℝ) :
    sineSum (oddS n) (oddSineCoefficient eps) θ =
      oddSineSum n eps θ := by
  classical
  rw [sineSum, oddS, sum_image]
  · apply sum_congr rfl
    intro j hj
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp [oddSineCoefficient, hdiv, oddFrequency]
  · intro a ha b hb hab
    simp only [oddFrequency] at hab
    omega

private theorem exists_oddSine_of_intervalColoring {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n)
    (α : ↥F.base → ℝ)
    (htarget : ∀ j < n, |fourierTarget F α j| ≤ 1)
    (hkernel : KernelCertificate F α)
    {G : Type} [Fintype G]
    (setup : RoundingSetup n G) :
    ∃ eps : ℕ → ℝ, (∀ j, eps j = 1 ∨ eps j = -1) ∧
      (∀ θ, IsDangerous F θ →
        10 * sqrt n < |oddSineSum n eps θ|) ∧
      (∀ θ, |oddSineSum n eps θ| ≤
        2 ^ 10 * sqrt n) := by
  classical
  obtain ⟨eps, heps, hround⟩ := exists_rounding hn setup
    (fourierTarget F α) htarget
    (fun I _ _ ↦ EdgeWalk.partialColoringPrinciple I (G × Fin n))
  obtain ⟨hkernelLower, hkernelUpper⟩ :=
    targetSine_kernel_bounds hn F α hkernel
  refine ⟨eps, heps, ?_, ?_⟩
  · intro θ hθ
    have htri : |targetSine F α θ| ≤
        |oddSineSum n eps θ| +
          |oddSineSum n eps θ -
            targetSine F α θ| := by
      calc
        |targetSine F α θ| =
            |oddSineSum n eps θ -
              (oddSineSum n eps θ -
                targetSine F α θ)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hlower := hkernelLower θ hθ
    have herror := hround θ
    change |oddSineSum n eps θ -
      targetSine F α θ| ≤ 72 * sqrt n at herror
    rw [K_eq] at hlower
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith [sqrt_pos.2 hnR]
  · intro θ
    have htri := abs_add_le (targetSine F α θ)
      (oddSineSum n eps θ -
        targetSine F α θ)
    have heq : targetSine F α θ +
        (oddSineSum n eps θ -
          targetSine F α θ) =
          oddSineSum n eps θ := by ring
    rw [heq] at htri
    have hu := hkernelUpper θ
    have he := hround θ
    change |oddSineSum n eps θ -
      targetSine F α θ| ≤ 72 * sqrt n at he
    rw [K_eq] at hu
    norm_num at ⊢
    nlinarith [sqrt_nonneg n]

theorem exists_concrete_oddSine {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) {γ : ℝ}
    (hγ : γ ≤ 1 / (2 : ℝ) ^ 40)
    (hcard : (F.base.card : ℝ) ≤ γ * n)
    (hkernel : ∀ α : ↥F.base → ℝ,
      Discrepancy.IsSign α →
        KernelCertificate F α) :
    ∃ eps : ℕ → ℝ, (∀ j, eps j = 1 ∨ eps j = -1) ∧
      (∀ θ, IsDangerous F θ →
        10 * sqrt n < |oddSineSum n eps θ|) ∧
      (∀ θ, |oddSineSum n eps θ| ≤
        2 ^ 10 * sqrt n) := by
  classical
  obtain ⟨α, hα, htarget⟩ :
      ∃ α : ↥F.base → ℝ,
        Discrepancy.IsSign α ∧
          ∀ j < n, |fourierTarget F α j| ≤ 1 := by
    by_cases hbase : F.base.card = 0
    · exact exists_intervalColoring_of_base_card_eq_zero F hbase
    · have hbasePos : 0 < F.base.card := Nat.pos_of_ne_zero hbase
      have hadmissible := firstColoringAdmissible_of_card_le
        hn F hγ hbasePos hcard
      exact exists_intervalColoring F
        (fun _ ↦ firstParameter n F.base.card)
        hadmissible
        (fun I _ _ ↦ EdgeWalk.partialColoringPrinciple I (Fin n))
  obtain ⟨setup⟩ := exists_roundingSetup hn
  exact exists_oddSine_of_intervalColoring hn F α htarget
    (hkernel α hα) setup

private theorem nat_succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [pow_succ]
      omega

private theorem cosineDelta_gt_two_pow_neg_160 {γ : ℝ}
    (hγLower : (1 / 2 ^ 43 : ℝ) < γ) :
    (1 / 2 ^ 160 : ℝ) < CosineConstruction.cosineDelta γ := by
  have hγ : 0 < γ := by
    exact lt_trans (by positivity : (0 : ℝ) < 1 / 2 ^ 43) hγLower
  have hcube : (1 / 2 ^ 43 : ℝ) ^ 3 < γ ^ 3 := by
    gcongr
  have hsmallSq : (1 / 2 ^ 22 : ℝ) ^ 2 < γ := by
    have : (1 / 2 ^ 22 : ℝ) ^ 2 < (1 / 2 ^ 43 : ℝ) := by norm_num
    exact this.trans hγLower
  have hsqrtSq := sq_sqrt hγ.le
  have hsqrt : (1 / 2 ^ 22 : ℝ) < sqrt γ := by
    nlinarith [sqrt_nonneg γ]
  rw [CosineConstruction.cosineDelta]
  calc
    (1 / 2 ^ 160 : ℝ) < (1 / 2 ^ 159 : ℝ) := by norm_num
    _ = (1 / 2 ^ 8 : ℝ) * (1 / 2 ^ 43 : ℝ) ^ 3 * (1 / 2 ^ 22 : ℝ) := by
      norm_num
    _ < (1 / 2 ^ 8 : ℝ) * γ ^ 3 * sqrt γ := by
      gcongr

theorem exists_centeredPairedInput_of_components
    {n t : ℕ} {γ : ℝ}
    (hparam : CosineConstruction.Parameters n t γ)
    (F : IntervalFamily n)
    (hcard : (F.base.card : ℝ) ≤ γ * n)
    (hcosUpper : ∀ θ, |evenCosine t θ| ≤ sqrt n)
    (hcosLower : ∀ θ, InFundamentalAngle θ →
      ¬IsDangerous F θ →
      CosineConstruction.cosineDelta γ * sqrt n ≤
        |evenCosine t θ|)
    (hkernel : ∀ α : ↥F.base → ℝ,
      Discrepancy.IsSign α →
        KernelCertificate F α)
    (habsorb : 1 ≤ (1 / 2 ^ 160 : ℝ) * sqrt n) :
    Nonempty (CenteredPairedInput n) := by
  have heven := hparam.toEvenParameters
  have hu : t + 12 ≤ n := by
    have ht : t + 12 ≤ 2 ^ (t + 11) := by
      simpa only [Nat.reduceAdd] using nat_succ_le_two_pow (t + 11)
    exact ht.trans heven.pow_t_add_eleven_le_n
  have hprefix : n + 1 ≤ 2 ^ n := nat_succ_le_two_pow n
  obtain ⟨eps, heps, hoddLower, hoddUpper⟩ :=
    exists_concrete_oddSine hparam.n_pos F hparam.gamma_upper hcard hkernel
  let D := concretePairedSignData n t n eps heven.blocks_fit hprefix heps
  refine ⟨D.toCenteredPairedInput (IsDangerous F) ?_ ?_ ?_ ?_ ?_⟩
  · intro θ
    rw [show cosineSum D.C D.epsC θ = evenCosine t θ by
      exact cosineSum_evenC_eq_evenCosine t θ]
    exact hcosUpper θ
  · intro θ
    rw [show sineSum D.Se D.epsE θ = evenSine n t n θ by
      exact sineSum_evenS_eq_evenSine n t n hu heven.blocks_fit hprefix θ]
    exact abs_evenSine_le_six_sqrt_of_parameters heven hprefix θ
  · intro θ
    rw [show sineSum D.So D.epsO θ =
        oddSineSum n eps θ by
      exact sineSum_oddS_eq_oddSineSum n eps θ]
    exact hoddUpper θ
  · intro θ hθ hsafe
    rw [show cosineSum D.C D.epsC θ = evenCosine t θ by
      exact cosineSum_evenC_eq_evenCosine t θ]
    have hlower := hcosLower θ hθ hsafe
    have hδ := cosineDelta_gt_two_pow_neg_160 hparam.gamma_lower
    have hsqrt : 0 ≤ sqrt n := sqrt_nonneg _
    nlinarith
  · intro θ _htheta hdanger
    rw [show sineSum D.So D.epsO θ =
        oddSineSum n eps θ by
      exact sineSum_oddS_eq_oddSineSum n eps θ]
    exact (hoddLower θ hdanger).le

private theorem eventually_absorb_one :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ (1 / 2 ^ 160 : ℝ) * sqrt n := by
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ sqrt (n : ℝ))
      atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hscaled : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 2 ^ 160 : ℝ) * sqrt n)
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hsqrt
  exact hscaled (eventually_ge_atTop 1)

theorem eventuallyCenteredPaired : EventuallyCenteredPaired := by
  rw [EventuallyCenteredPaired]
  filter_upwards [CosineConstruction.eventually_exists_cosinePackage,
    eventually_ge_atTop 4096, eventually_absorb_one]
    with n hpackage hn habsorb
  obtain ⟨P⟩ := hpackage
  exact exists_centeredPairedInput_of_components P.parameters P.family
    P.base_card P.upper P.lower
    (KernelCertificate.kernelCertificate hn P.family) habsorb

end

end

end Erdos228

namespace OMA.FlatSigns
open Finset Filter
noncomputable def signPoly {n : ℕ} (ε : Fin (n+1) → ℤ) (z : ℂ) : ℂ :=
  ∑ i, (ε i:ℂ) * z ^ i.val

def Bounds (n : ℕ) (l u : ℝ) : Prop :=
  ∃ ε : Fin (n + 1) → ℤ, (∀ k, ε k = 1 ∨ ε k = -1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → l * √n ≤ ‖signPoly ε z‖ ∧ ‖signPoly ε z‖ ≤ u * √n

private theorem widen {n : ℕ} {l u l' u' : ℝ} (h : Bounds n l u)
    (hl : l' ≤ l) (hu : u ≤ u') : Bounds n l' u' := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨a, b⟩ := h z hz
  exact ⟨(mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)).trans a,
    b.trans (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))⟩

private def signs (n : ℕ) (k : Fin (n + 1)) : ℤ := if k = 0 then -1 else 1

private theorem signs_eval (n : ℕ) (z : ℂ) :
    signPoly (signs n) z = (∑ j ∈ range (n + 1), z ^ j) - 2 := by
  unfold signPoly
  rw [Fin.sum_univ_succ, Finset.sum_range_succ']
  simp [signs]
  rw [Fin.sum_univ_eq_sum_range (fun i => z ^ (i + 1))]
  ring

private theorem signs_nonzero {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    signPoly (signs n) z ≠ 0 := by
  rw [signs_eval]
  intro bad
  have hsum : ∑ j ∈ range (n+1), z ^ j = 2 := sub_eq_zero.mp bad
  have hgeom := geom_sum_mul z (n+1)
  rw [hsum] at hgeom
  have hpow : z ^ (n+1) = z + z - 1 := by linear_combination -hgeom
  have hnorm : ‖z + z - 1‖ = 1 := by rw [← hpow, norm_pow, hz, one_pow]
  have hunit : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; norm_num
  have hunit' : Complex.normSq (z+z-1) = 1 := by rw [← Complex.sq_norm, hnorm]; norm_num
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, sub_zero] at hunit hunit'
  have hr : z.re = 1 := by nlinarith
  have hi : z.im = 0 := by rw [hr] at hunit; nlinarith
  have heq : z = 1 := Complex.ext hr hi
  subst z
  simp at hsum
  norm_cast at hsum
  omega

private theorem one_degree {n : ℕ} (hn : 2 ≤ n) :
    ∃ l u : ℝ, 0 < l ∧ Bounds n l u := by
  let f := fun z : ℂ => ‖signPoly (signs n) z‖
  have hf : Continuous f := by
    unfold f signPoly
    fun_prop
  let S := Metric.sphere (0 : ℂ) 1
  have hs : S.Nonempty := ⟨1, mem_sphere_zero_iff_norm.mpr (norm_one)⟩
  obtain ⟨a, ha, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hs hf.continuousOn
  obtain ⟨b, hb, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hs hf.continuousOn
  have ha' : 0 < f a := norm_pos_iff.mpr (signs_nonzero hn (mem_sphere_zero_iff_norm.mp ha))
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  refine ⟨f a / √n, f b / √n, div_pos ha' hn', signs n, ?_, ?_⟩
  · intro k
    by_cases h : k = 0 <;> simp [signs, h]
  · intro z hz
    rw [div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne']
    exact ⟨hmin (mem_sphere_zero_iff_norm.mpr hz), hmax (mem_sphere_zero_iff_norm.mpr hz)⟩

private theorem extend (k : ℕ) {l u : ℝ} (hl : 0 < l)
    (h : ∀ n, k+2 ≤ n → Bounds n l u) :
    ∃ δ Δ : ℝ, 0 < δ ∧ ∀ n, 2 ≤ n → Bounds n δ Δ := by
  induction k generalizing l u with
  | zero => exact ⟨l, u, hl, h⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hsmall⟩ := one_degree (n := k+2) (by omega)
    apply ih (l := min l a) (u := max u b) (lt_min hl ha)
    intro n hn
    rcases hn.eq_or_lt with rfl | hlt
    · exact widen hsmall (min_le_right ..) (le_max_right ..)
    · exact widen (h n (by omega)) (min_le_left ..) (le_max_left ..)

private theorem from_polynomial {n : ℕ} {l u : ℝ} (p : Polynomial ℂ)
    (hd : p.degree = n) (hc : ∀ i ≤ n, p.coeff i = 1 ∨ p.coeff i = -1)
    (hp : ∀ z : ℂ, ‖z‖ = 1 → l * √n ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ u * √n) :
    Bounds n l u := by
  classical
  let ε (k : Fin (n+1)) : ℤ := if p.coeff k = 1 then 1 else -1
  have hcoeff (k : Fin (n+1)) : (ε k : ℂ) = p.coeff k := by
    rcases hc k (by omega) with hk | hk
    · simp [ε, hk]
    · simp [ε, hk, show (-1 : ℂ) ≠ 1 by norm_num]
  refine ⟨ε, fun k => by by_cases h : p.coeff k = 1 <;> simp [ε, h], fun z hz => ?_⟩
  have heval : signPoly ε z = p.eval z := by
    unfold signPoly
    simp_rw [hcoeff]
    rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * z ^ k)]
    exact (Polynomial.eval_eq_sum_range' (by rw [Polynomial.natDegree_eq_of_degree_eq_some hd]; omega) z).symm
  simpa only [heval] using hp z hz

end OMA.FlatSigns

open OMA.FlatSigns Filter in
theorem OMA.bbmst : ∃ δ Δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∀ n : ℕ, 2 ≤ n → Bounds n δ Δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Erdos228.eventually_flat_of_eventually_centered
    Erdos228.eventuallyCenteredPaired)
  obtain ⟨δ, Δ, hδ, h⟩ := extend N (l := 1 / 2 ^ 163) (u := 2 ^ 13) (by positivity) (by
    intro n hn
    obtain ⟨p, hp, flat⟩ := hN n (by omega)
    exact from_polynomial p hp.1 hp.2 flat)
  exact ⟨δ, max (δ + 1) Δ, hδ, (lt_add_one δ).trans_le (le_max_left ..),
    fun n hn => widen (h n hn) le_rfl (le_max_right ..)⟩

#print axioms OMA.bbmst
