module

-- Locally adapted from open-math-agents PR 3834 (commit 22725d2606ffd73f0208ed4d1039dbb8217b7358).
-- Changes for the Newman proof: use a local sign sum instead of FormalConjectures,
-- expose Bounds, and give the final theorem an explicit type and a new name.
-- Split into four modules for bounded memory, with Mathlib 4.35 compatibility edits.
public import Mathlib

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


section

namespace Bernstein


def frequency (k : ℕ) : ℂ := (k : ℂ) * Complex.I

noncomputable def fourierDerivative (r : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ s, a k * frequency k ^ r *
    Complex.exp (((k : ℂ) * (x : ℂ)) * Complex.I)

@[simp]
theorem fourierDerivative_zero (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :
    fourierDerivative 0 s a x =
      ∑ k ∈ s, a k * Complex.exp (((k : ℂ) * (x : ℂ)) * Complex.I) := by
  simp [fourierDerivative]

theorem eval_reflect_mul_pow {p : Polynomial ℂ} {n : ℕ} (hdeg : p.natDegree ≤ n)
    {w : ℂ} (hw : w ≠ 0) :
    (p.reflect n).eval w⁻¹ * w ^ n = p.eval w := by
  let iw : Invertible w := invertibleOfNonzero hw
  simpa [invOf_eq_inv] using
    (@Polynomial.eval₂_reflect_mul_pow ℂ _ ℂ _ (RingHom.id ℂ) w iw n p hdeg)

theorem norm_reflect_eval_le_of_circle_bound {p : Polynomial ℂ} {n : ℕ}
    (hdeg : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(p.reflect n).eval u‖ ≤ M := by
  let q := p.reflect n
  have hboundary : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro hzzero
      simp [hzzero] at hz
    have hzinv : ‖z⁻¹‖ = 1 := by simp [hz]
    have hrel := eval_reflect_mul_pow hdeg (w := z⁻¹) (inv_ne_zero hz0)
    have hnorm : ‖q.eval z‖ = ‖p.eval z⁻¹‖ := by
      have hpownorm : ‖(z⁻¹) ^ n‖ = 1 := by
        rw [norm_pow, hzinv, one_pow]
      calc
        ‖q.eval z‖ = ‖q.eval z‖ * 1 := by simp
        _ = ‖q.eval z‖ * ‖(z⁻¹) ^ n‖ := by rw [hpownorm]
        _ = ‖q.eval z * (z⁻¹) ^ n‖ := by rw [norm_mul]
        _ = ‖p.eval z⁻¹‖ := by
          rw [show q.eval z * (z⁻¹) ^ n = p.eval z⁻¹ by simpa [q] using hrel]
    rw [hnorm]
    exact hM z⁻¹ hzinv
  by_cases hueq : ‖u‖ = 1
  · exact hboundary u hueq
  have hult : ‖u‖ < 1 := lt_of_le_of_ne hu hueq
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball
      ((p.reflect n).differentiableOn.diffContOnCl_ball Set.Subset.rfl)
      (C := M)
  · intro z hz
    apply hboundary z
    have hzsphere : z ∈ Metric.sphere (0 : ℂ) 1 :=
      Metric.frontier_ball_subset_sphere hz
    simpa [Metric.mem_sphere, dist_zero_right] using hzsphere
  · exact subset_closure (by simpa [Metric.mem_ball, dist_zero_right] using hult)

theorem norm_eval_le_circle_bound_mul_pow {p : Polynomial ℂ} {n : ℕ}
    (hdeg : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M)
    {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖p.eval w‖ ≤ M * ‖w‖ ^ n := by
  have hw0 : w ≠ 0 := by
    apply norm_ne_zero_iff.mp
    linarith
  have hu : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (lt_of_lt_of_le zero_lt_one hw)).2 hw
  have hq := norm_reflect_eval_le_of_circle_bound hdeg hM hu
  have hrel := eval_reflect_mul_pow hdeg hw0
  calc
    ‖p.eval w‖ = ‖(p.reflect n).eval w⁻¹‖ * ‖w‖ ^ n := by
      rw [← hrel, norm_mul, norm_pow]
    _ ≤ M * ‖w‖ ^ n :=
      mul_le_mul_of_nonneg_right hq (by positivity)

theorem norm_coeff_le_of_circle_bound {p : Polynomial ℂ} {n : ℕ}
    (hdeg : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M) :
    ‖p.coeff n‖ ≤ M := by
  have hq := norm_reflect_eval_le_of_circle_bound hdeg hM (u := (0 : ℂ)) (by norm_num)
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
    Polynomial.revAt_zero] at hq
  exact hq

theorem norm_derivative_eval_le_degree_mul_circleSup {p : Polynomial ℂ} {n : ℕ}
    (hdeg : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.derivative.eval z‖ ≤ (n : ℝ) * M := by
  by_cases hn : n = 0
  · subst n
    have hpdeg : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.derivative_eq_zero.mpr hpdeg]
    simp
  have hnNat : 0 < n := Nat.pos_of_ne_zero hn
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hnNat
  by_contra hbound
  rw [not_le] at hbound
  have hz0 : z ≠ 0 := by
    intro hzero
    simp [hzero] at hz
  let β : ℂ := p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))
  have hdenom : (n : ℂ) * z ^ (n - 1) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast hn) (pow_ne_zero _ hz0)
  have hβcancel : β * (n : ℂ) * z ^ (n - 1) = p.derivative.eval z := by
    dsimp [β]
    field_simp
  have hβnorm : ‖β‖ = ‖p.derivative.eval z‖ / (n : ℝ) := by
    dsimp [β]
    rw [norm_div, norm_mul, norm_pow, hz, one_pow, mul_one]
    simp
  have hβM : M < ‖β‖ := by
    rw [hβnorm, lt_div_iff₀ hnReal]
    simpa [mul_comm] using hbound
  let P : Polynomial ℂ := p - Polynomial.C β * Polynomial.X ^ n
  have hpcoeff : ‖p.coeff n‖ ≤ M := norm_coeff_le_of_circle_bound hdeg hM
  have hcoeffne : p.coeff n ≠ β := by
    intro heq
    rw [heq] at hpcoeff
    exact (not_le_of_gt hβM) hpcoeff
  have hPcoeff : P.coeff n ≠ 0 := by
    simpa [P, Polynomial.coeff_C_mul_X_pow] using sub_ne_zero.mpr hcoeffne
  have hPnatDegreePos : 0 < P.natDegree :=
    hnNat.trans_le (Polynomial.le_natDegree_of_ne_zero hPcoeff)
  have hPdegreePos : 0 < P.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp hPnatDegreePos
  have hPderiv : P.derivative.eval z = 0 := by
    rw [show P.derivative.eval z = p.derivative.eval z -
        β * (n : ℂ) * z ^ (n - 1) by
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_C_mul_X_pow,
        eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X_pow]]
    exact sub_eq_zero.mpr hβcancel.symm
  have hPderiv_ne : P.derivative ≠ 0 := by
    rw [Polynomial.derivative_ne_zero]
    exact hPnatDegreePos.ne'
  have hzDerivRoot : z ∈ P.derivative.rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hPderiv_ne, hPderiv⟩
  have hroots : P.rootSet ℂ ⊆ Metric.ball 0 1 := by
    intro w hwroot
    rw [mem_rootSet] at hwroot
    have hPeval0 : P.eval w = 0 := by
      simpa [Polynomial.coe_aeval_eq_eval] using hwroot.2
    have hPeval : p.eval w = β * w ^ n := by
      apply sub_eq_zero.mp
      simpa [P] using hPeval0
    have hwlt : ‖w‖ < 1 := by
      by_contra hwlt
      have hwge : 1 ≤ ‖w‖ := le_of_not_gt hwlt
      have hout := norm_eval_le_circle_bound_mul_pow hdeg hM hwge
      have hmul : ‖β‖ * ‖w‖ ^ n ≤ M * ‖w‖ ^ n := by
        rw [hPeval, norm_mul, norm_pow] at hout
        exact hout
      have hpow : 0 < ‖w‖ ^ n := pow_pos (lt_of_lt_of_le zero_lt_one hwge) n
      have : ‖β‖ ≤ M := le_of_mul_le_mul_right hmul hpow
      exact (not_le_of_gt hβM) this
    simpa [Metric.mem_ball, dist_zero_right] using hwlt
  have hconvex : convexHull ℝ (P.rootSet ℂ) ⊆ Metric.ball 0 1 :=
    convexHull_min hroots (convex_ball 0 1)
  have hzHull : z ∈ convexHull ℝ (P.rootSet ℂ) :=
    Polynomial.rootSet_derivative_subset_convexHull_rootSet hPdegreePos hzDerivRoot
  have hzlt : ‖z‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hconvex hzHull
  linarith

noncomputable def eulerDerivative (p : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.X * p.derivative

@[simp]
theorem eval_eulerDerivative (p : Polynomial ℂ) (z : ℂ) :
    (eulerDerivative p).eval z = z * p.derivative.eval z := by
  simp [eulerDerivative]

theorem natDegree_eulerDerivative_le (p : Polynomial ℂ) :
    (eulerDerivative p).natDegree ≤ p.natDegree := by
  by_cases hp : p.natDegree = 0
  · simp [eulerDerivative, Polynomial.derivative_of_natDegree_zero hp, hp]
  have hd := Polynomial.natDegree_derivative_le p
  calc
    (eulerDerivative p).natDegree ≤
        Polynomial.X.natDegree + p.derivative.natDegree := by
      exact natDegree_mul_le
    _ ≤ 1 + (p.natDegree - 1) := by
      simp only [Polynomial.natDegree_X]
      exact Nat.add_le_add_left hd 1
    _ = p.natDegree := by omega

theorem natDegree_iterate_eulerDerivative_le (r : ℕ) (p : Polynomial ℂ) :
    (eulerDerivative^[r] p).natDegree ≤ p.natDegree := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (natDegree_eulerDerivative_le _).trans ih

theorem norm_iterate_eulerDerivative_eval_le_pow_mul_circleSup
    {p : Polynomial ℂ} {n : ℕ} (hdeg : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ M)
    (r : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(eulerDerivative^[r] p).eval z‖ ≤ (n : ℝ) ^ r * M := by
  induction r generalizing z with
  | zero => simpa using hM z hz
  | succ r ih =>
      let q := eulerDerivative^[r] p
      have hqdeg : q.natDegree ≤ n :=
        (natDegree_iterate_eulerDerivative_le r p).trans hdeg
      have hqM : ∀ w : ℂ, ‖w‖ = 1 → ‖q.eval w‖ ≤ (n : ℝ) ^ r * M := by
        intro w hw
        exact ih hw
      have hderiv :=
        norm_derivative_eval_le_degree_mul_circleSup hqdeg hqM hz
      rw [Function.iterate_succ_apply']
      calc
        ‖(eulerDerivative q).eval z‖ = ‖q.derivative.eval z‖ := by
          rw [eval_eulerDerivative, norm_mul, hz, one_mul]
        _ ≤ (n : ℝ) * ((n : ℝ) ^ r * M) := hderiv
        _ = (n : ℝ) ^ (r + 1) * M := by rw [pow_succ]; ring

end Bernstein

end

open Bernstein


section

namespace CosineAlgebra

def leadingDerivative (k : ℕ) (A B : ℂ) : ℂ :=
  Complex.I ^ k * A + ((2 : ℂ) * Complex.I) ^ k * B

def leadingReal (k : ℕ) (A B : ℂ) : ℝ :=
  (leadingDerivative k A B).re

@[simp] theorem leadingReal_zero (A B : ℂ) :
    leadingReal 0 A B = A.re + B.re := by
  simp [leadingReal, leadingDerivative]

@[simp] theorem leadingReal_one (A B : ℂ) :
    leadingReal 1 A B = -A.im - 2 * B.im := by
  simp [leadingReal, leadingDerivative]
  ring

@[simp] theorem leadingReal_two (A B : ℂ) :
    leadingReal 2 A B = -A.re - 4 * B.re := by
  norm_num [leadingReal, leadingDerivative, pow_succ]
  ring

@[simp] theorem leadingReal_three (A B : ℂ) :
    leadingReal 3 A B = A.im + 8 * B.im := by
  norm_num [leadingReal, leadingDerivative, pow_succ]

theorem energy_le_of_leadingReal_le {A B : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h0 : |leadingReal 0 A B| ≤ ε)
    (h1 : |leadingReal 1 A B| ≤ ε)
    (h2 : |leadingReal 2 A B| ≤ ε)
    (h3 : |leadingReal 3 A B| ≤ ε) :
    ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ (55 / 9 : ℝ) * ε ^ 2 := by
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have hAre : |A.re| ≤ (5 / 3 : ℝ) * ε := by
    rw [abs_le]
    simp only [leadingReal_zero, leadingReal_two] at h0' h2'
    constructor <;> nlinarith
  have hAim : |A.im| ≤ (5 / 3 : ℝ) * ε := by
    rw [abs_le]
    simp only [leadingReal_one, leadingReal_three] at h1' h3'
    constructor <;> nlinarith
  have hBre : |B.re| ≤ (2 / 3 : ℝ) * ε := by
    rw [abs_le]
    simp only [leadingReal_zero, leadingReal_two] at h0' h2'
    constructor <;> nlinarith
  have hBim : |B.im| ≤ (1 / 3 : ℝ) * ε := by
    rw [abs_le]
    simp only [leadingReal_one, leadingReal_three] at h1' h3'
    constructor <;> nlinarith
  have hAreSq : A.re ^ 2 ≤ ((5 / 3 : ℝ) * ε) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg A.re) (mul_nonneg (by norm_num) hε)).2 hAre
  have hAimSq : A.im ^ 2 ≤ ((5 / 3 : ℝ) * ε) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg A.im) (mul_nonneg (by norm_num) hε)).2 hAim
  have hBreSq : B.re ^ 2 ≤ ((2 / 3 : ℝ) * ε) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg B.re) (mul_nonneg (by norm_num) hε)).2 hBre
  have hBimSq : B.im ^ 2 ≤ ((1 / 3 : ℝ) * ε) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg B.im) (mul_nonneg (by norm_num) hε)).2 hBim
  rw [sq_norm, sq_norm, normSq_apply, normSq_apply]
  nlinarith

theorem energy_le_fiftyFive_div_sixtyFour {A B : ℂ}
    (h : ∀ k : Fin 4, |leadingReal k A B| ≤ 3 / 8) :
    ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ (55 / 64 : ℝ) := by
  have hbound := energy_le_of_leadingReal_le (A := A) (B := B)
    (ε := (3 / 8 : ℝ)) (by norm_num)
    (by simpa using h ⟨0, by omega⟩)
    (by simpa using h ⟨1, by omega⟩)
    (by simpa using h ⟨2, by omega⟩)
    (by simpa using h ⟨3, by omega⟩)
  norm_num at hbound ⊢
  exact hbound

theorem exists_large_of_real_error {A B : ℂ} (D : Fin 4 → ℝ)
    (henergy : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1)
    (herror : ∀ k : Fin 4, |D k - leadingReal k A B| ≤ 1 / 8) :
    ∃ k : Fin 4, 1 / 4 ≤ |D k| := by
  by_contra hlarge
  push Not at hlarge
  have hleading : ∀ k : Fin 4, |leadingReal k A B| ≤ 3 / 8 := by
    intro k
    calc
      |leadingReal k A B| = |D k - (D k - leadingReal k A B)| := by ring_nf
      _ ≤ |D k| + |D k - leadingReal k A B| := abs_sub _ _
      _ ≤ 3 / 8 := by
        have hk := herror k
        have hk' := hlarge k
        linarith
  have hsmall := energy_le_fiftyFive_div_sixtyFour hleading
  rw [henergy] at hsmall
  norm_num at hsmall

theorem exists_large_re_of_complex_error {A B : ℂ} (D : Fin 4 → ℂ)
    (henergy : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1)
    (herror : ∀ k : Fin 4, ‖D k - leadingDerivative k A B‖ ≤ 1 / 8) :
    ∃ k : Fin 4, 1 / 4 ≤ |(D k).re| := by
  apply exists_large_of_real_error (fun k ↦ (D k).re) henergy
  intro k
  have hre :
      |(D k - leadingDerivative k A B).re| ≤
        ‖D k - leadingDerivative k A B‖ :=
    abs_re_le_norm _
  have hid :
      (D k - leadingDerivative k A B).re =
        (D k).re - leadingReal k A B := by
    rfl
  rw [hid] at hre
  exact hre.trans (herror k)

theorem phase_energy {u v α beta : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (henergy : ‖α‖ ^ 2 + ‖beta‖ ^ 2 = 1) :
    ‖u * α‖ ^ 2 + ‖v * beta‖ ^ 2 = 1 := by
  rw [norm_mul, norm_mul, hu, hv, one_mul, one_mul]
  exact henergy

theorem exists_large_re_of_normalized_modes {u v α beta : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (henergy : ‖α‖ ^ 2 + ‖beta‖ ^ 2 = 1)
    (D : Fin 4 → ℂ)
    (herror : ∀ k : Fin 4,
      ‖D k - leadingDerivative k (u * α) (v * beta)‖ ≤ 1 / 8) :
    ∃ k : Fin 4, 1 / 4 ≤ |(D k).re| :=
  exists_large_re_of_complex_error D (phase_energy hu hv henergy) herror

end CosineAlgebra

end

section

open scoped ComplexConjugate

noncomputable section

def unitPoint (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

@[simp]
theorem norm_unitPoint (θ : ℝ) : ‖unitPoint θ‖ = 1 := by
  simp [unitPoint, Complex.norm_exp]

@[simp]
theorem unitPoint_ne_zero (θ : ℝ) : unitPoint θ ≠ 0 := by
  simp [unitPoint]

@[simp]
theorem unitPoint_neg (θ : ℝ) : unitPoint (-θ) = (unitPoint θ)⁻¹ := by
  simp [unitPoint, Complex.exp_neg]

theorem unitPoint_pow (θ : ℝ) (k : ℕ) :
    unitPoint θ ^ k =
      (cos (k * θ) : ℂ) + (sin (k * θ) : ℂ) * Complex.I := by
  rw [unitPoint, ← exp_nat_mul]
  have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) =
      (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, ← Complex.cos_add_sin_I]
  simp

theorem unitPoint_inv_pow (θ : ℝ) (k : ℕ) :
    (unitPoint θ)⁻¹ ^ k =
      (cos (k * θ) : ℂ) - (sin (k * θ) : ℂ) * Complex.I := by
  rw [← unitPoint_neg, unitPoint_pow]
  simp [cos_neg, sin_neg]
  ring_nf

theorem unitPoint_pow_add_inv_pow (θ : ℝ) (k : ℕ) :
    unitPoint θ ^ k + (unitPoint θ)⁻¹ ^ k =
      (2 * cos (k * θ) : ℝ) := by
  rw [unitPoint_pow, unitPoint_inv_pow]
  push_cast
  ring

theorem unitPoint_pow_sub_inv_pow (θ : ℝ) (k : ℕ) :
    unitPoint θ ^ k - (unitPoint θ)⁻¹ ^ k =
      (2 * sin (k * θ) : ℝ) * Complex.I := by
  rw [unitPoint_pow, unitPoint_inv_pow]
  push_cast
  ring

def cosineSum (s : Finset ℕ) (eps : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ s, eps k * cos (k * θ)

def sineSum (s : Finset ℕ) (eps : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ s, eps k * sin (k * θ)

def pairedLaurentValue (C Se So : Finset ℕ)
    (epsC epsE epsO : ℕ → ℝ) (θ : ℝ) : ℂ :=
  1 +
    ∑ k ∈ C, (epsC k : ℂ) *
      (unitPoint θ ^ k + (unitPoint θ)⁻¹ ^ k) +
    ∑ k ∈ Se, (epsE k : ℂ) *
      (unitPoint θ ^ k - (unitPoint θ)⁻¹ ^ k) +
    ∑ k ∈ So, (epsO k : ℂ) *
      (unitPoint θ ^ k - (unitPoint θ)⁻¹ ^ k)

def assembledValue (c se so : ℝ) : ℂ :=
  ((1 + 2 * c : ℝ) : ℂ) + ((2 * (se + so) : ℝ) : ℂ) * Complex.I

@[simp]
theorem assembledValue_re (c se so : ℝ) :
    (assembledValue c se so).re = 1 + 2 * c := by
  simp [assembledValue]

@[simp]
theorem assembledValue_im (c se so : ℝ) :
    (assembledValue c se so).im = 2 * (se + so) := by
  simp [assembledValue]

theorem pairedLaurentValue_eq_assembledValue (C Se So : Finset ℕ)
    (epsC epsE epsO : ℕ → ℝ) (θ : ℝ) :
    pairedLaurentValue C Se So epsC epsE epsO θ =
      assembledValue (cosineSum C epsC θ)
        (sineSum Se epsE θ) (sineSum So epsO θ) := by
  classical
  have hC :
      (∑ k ∈ C, (epsC k : ℂ) *
        (unitPoint θ ^ k + (unitPoint θ)⁻¹ ^ k)) =
        ((2 * cosineSum C epsC θ : ℝ) : ℂ) := by
    rw [cosineSum]
    push_cast
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [unitPoint_pow_add_inv_pow]
    push_cast
    ring
  have hE :
      (∑ k ∈ Se, (epsE k : ℂ) *
        (unitPoint θ ^ k - (unitPoint θ)⁻¹ ^ k)) =
        ((2 * sineSum Se epsE θ : ℝ) : ℂ) * Complex.I := by
    rw [sineSum]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [unitPoint_pow_sub_inv_pow]
    push_cast
    ring
  have hO :
      (∑ k ∈ So, (epsO k : ℂ) *
        (unitPoint θ ^ k - (unitPoint θ)⁻¹ ^ k)) =
        ((2 * sineSum So epsO θ : ℝ) : ℂ) * Complex.I := by
    rw [sineSum]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [unitPoint_pow_sub_inv_pow]
    push_cast
    ring
  rw [pairedLaurentValue, hC, hE, hO]
  simp only [assembledValue]
  push_cast
  ring

theorem two_mul_abs_sub_one_le_norm_assembledValue (c se so : ℝ) :
    2 * |c| - 1 ≤ ‖assembledValue c se so‖ := by
  have htriangle : |2 * c| ≤ |1 + 2 * c| + 1 := by
    calc
      |2 * c| = |(1 + 2 * c) - 1| := by ring_nf
      _ ≤ |1 + 2 * c| + |(1 : ℝ)| := abs_sub _ _
      _ = |1 + 2 * c| + 1 := by norm_num
  have hre : |1 + 2 * c| ≤ ‖assembledValue c se so‖ := by
    simpa using abs_re_le_norm (assembledValue c se so)
  rw [abs_mul] at htriangle
  norm_num at htriangle
  linarith

theorem two_mul_abs_sub_abs_le_norm_assembledValue (c se so : ℝ) :
    2 * (|so| - |se|) ≤ ‖assembledValue c se so‖ := by
  have htriangle : |so| ≤ |se + so| + |se| := by
    calc
      |so| = |(se + so) - se| := by ring_nf
      _ ≤ |se + so| + |se| := abs_sub _ _
  have him : |2 * (se + so)| ≤ ‖assembledValue c se so‖ := by
    simpa using abs_im_le_norm (assembledValue c se so)
  rw [abs_mul] at him
  norm_num at him
  linarith

theorem le_norm_assembledValue_of_sine_gap {a c se so : ℝ}
    (hgap : a / 2 + |se| ≤ |so|) :
    a ≤ ‖assembledValue c se so‖ := by
  have h := two_mul_abs_sub_abs_le_norm_assembledValue c se so
  linarith

theorem norm_assembledValue_le (c se so A B D : ℝ)
    (hA : |c| ≤ A) (hB : |se| ≤ B) (hD : |so| ≤ D) :
    ‖assembledValue c se so‖ ≤ 1 + 2 * (A + B + D) := by
  calc
    ‖assembledValue c se so‖ ≤ |1 + 2 * c| + |2 * (se + so)| := by
      simpa [assembledValue] using
        Complex.norm_le_abs_re_add_abs_im (assembledValue c se so)
    _ ≤ (1 + 2 * |c|) + 2 * (|se| + |so|) := by
      calc
        |1 + 2 * c| + |2 * (se + so)| ≤
            (|1| + |2 * c|) + |2| * (|se| + |so|) := by
              gcongr
              · exact abs_add_le _ _
              · rw [abs_mul]
                gcongr
                exact abs_add_le _ _
        _ = (1 + 2 * |c|) + 2 * (|se| + |so|) := by norm_num
    _ ≤ 1 + 2 * (A + B + D) := by linarith

theorem norm_assembledValue_le_two_pow_twelve_sqrt {n : ℕ} {c se so : ℝ}
    (hn : 1 ≤ n)
    (hc : |c| ≤ sqrt n)
    (hse : |se| ≤ 6 * sqrt n)
    (hso : |so| ≤ 2 ^ 10 * sqrt n) :
    ‖assembledValue c se so‖ ≤ 2 ^ 12 * sqrt n := by
  have hsqrt : 1 ≤ sqrt n := by
    rw [one_le_sqrt]
    exact_mod_cast hn
  have h := norm_assembledValue_le c se so
    (sqrt n) (6 * sqrt n) (2 ^ 10 * sqrt n) hc hse hso
  norm_num at h ⊢
  nlinarith

theorem eight_sqrt_le_norm_assembledValue_of_odd_sine {n : ℕ} {c se so : ℝ}
    (hse : |se| ≤ 6 * sqrt n)
    (hso : 10 * sqrt n ≤ |so|) :
    8 * sqrt n ≤ ‖assembledValue c se so‖ := by
  apply le_norm_assembledValue_of_sine_gap
  linarith

end

end

section

open scoped ComplexConjugate

noncomputable section

mutual

  def rudinShapiroP : ℕ → Polynomial ℂ
    | 0 => 1
    | t + 1 => rudinShapiroP t + Polynomial.X ^ (2 ^ t) * rudinShapiroQ t

  def rudinShapiroQ : ℕ → Polynomial ℂ
    | 0 => 1
    | t + 1 => rudinShapiroP t - Polynomial.X ^ (2 ^ t) * rudinShapiroQ t
end

@[simp] theorem rudinShapiroP_zero : rudinShapiroP 0 = 1 := rfl
@[simp] theorem rudinShapiroQ_zero : rudinShapiroQ 0 = 1 := rfl

@[simp] theorem rudinShapiroP_succ (t : ℕ) :
    rudinShapiroP (t + 1) =
      rudinShapiroP t + Polynomial.X ^ (2 ^ t) * rudinShapiroQ t := rfl

@[simp] theorem rudinShapiroQ_succ (t : ℕ) :
    rudinShapiroQ (t + 1) =
      rudinShapiroP t - Polynomial.X ^ (2 ^ t) * rudinShapiroQ t := rfl

@[simp] theorem eval_rudinShapiroP_succ (t : ℕ) (z : ℂ) :
    (rudinShapiroP (t + 1)).eval z =
      (rudinShapiroP t).eval z + z ^ (2 ^ t) * (rudinShapiroQ t).eval z := by
  simp [rudinShapiroP_succ]

@[simp] theorem eval_rudinShapiroQ_succ (t : ℕ) (z : ℂ) :
    (rudinShapiroQ (t + 1)).eval z =
      (rudinShapiroP t).eval z - z ^ (2 ^ t) * (rudinShapiroQ t).eval z := by
  simp [rudinShapiroQ_succ]

lemma normSq_add_mul_add_normSq_sub_mul (a b u : ℂ) :
    normSq (a + u * b) + normSq (a - u * b) =
      2 * (normSq a + normSq u * normSq b) := by
  rw [Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul]
  ring

theorem rudinShapiro_energy (t : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroP t).eval z‖ ^ 2 + ‖(rudinShapiroQ t).eval z‖ ^ 2 =
      (2 ^ (t + 1) : ℝ) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
      rw [eval_rudinShapiroP_succ, eval_rudinShapiroQ_succ,
        ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
        normSq_add_mul_add_normSq_sub_mul]
      have hzu : normSq (z ^ (2 ^ t)) = 1 := by
        simp [normSq_eq_norm_sq, norm_pow, hz]
      rw [hzu, one_mul, normSq_eq_norm_sq, normSq_eq_norm_sq, ih]
      rw [show (2 ^ (t + 1 + 1) : ℝ) = 2 ^ (t + 1) * 2 by
        rw [pow_succ]]
      ring

theorem norm_eval_rudinShapiroP_le (t : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroP t).eval z‖ ≤ sqrt (2 ^ (t + 1) : ℝ) := by
  have h := rudinShapiro_energy t hz
  have hsq : ‖(rudinShapiroP t).eval z‖ ^ 2 ≤ (2 ^ (t + 1) : ℝ) := by
    nlinarith [sq_nonneg ‖(rudinShapiroQ t).eval z‖]
  nlinarith [sq_sqrt (show 0 ≤ (2 ^ (t + 1) : ℝ) by positivity),
    sqrt_nonneg (2 ^ (t + 1) : ℝ)]

theorem norm_eval_rudinShapiroQ_le (t : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroQ t).eval z‖ ≤ sqrt (2 ^ (t + 1) : ℝ) := by
  have h := rudinShapiro_energy t hz
  have hsq : ‖(rudinShapiroQ t).eval z‖ ^ 2 ≤ (2 ^ (t + 1) : ℝ) := by
    nlinarith [sq_nonneg ‖(rudinShapiroP t).eval z‖]
  nlinarith [sq_sqrt (show 0 ≤ (2 ^ (t + 1) : ℝ) by positivity),
    sqrt_nonneg (2 ^ (t + 1) : ℝ)]

structure RudinShapiroCoeffFacts (t : ℕ) : Prop where
  p_sign : ∀ k < 2 ^ t, (rudinShapiroP t).coeff k = 1 ∨
    (rudinShapiroP t).coeff k = -1
  q_sign : ∀ k < 2 ^ t, (rudinShapiroQ t).coeff k = 1 ∨
    (rudinShapiroQ t).coeff k = -1
  p_zero : ∀ k, 2 ^ t ≤ k → (rudinShapiroP t).coeff k = 0
  q_zero : ∀ k, 2 ^ t ≤ k → (rudinShapiroQ t).coeff k = 0

theorem rudinShapiro_coeffFacts (t : ℕ) : RudinShapiroCoeffFacts t := by
  induction t with
  | zero =>
      constructor
      · intro k hk
        have : k = 0 := by omega
        subst k
        simp
      · intro k hk
        have : k = 0 := by omega
        subst k
        simp
      · intro k hk
        have : k ≠ 0 := by omega
        simp [coeff_one, this]
      · intro k hk
        have : k ≠ 0 := by omega
        simp [coeff_one, this]
  | succ t ih =>
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by
        simp [pow_succ, mul_two]
      constructor
      · intro k hk
        rw [rudinShapiroP_succ, coeff_add,
          coeff_X_pow_mul']
        by_cases hlow : k < 2 ^ t
        · rw [ite_eq_right (Nat.not_le.mpr hlow), add_zero]
          exact ih.p_sign k hlow
        · have hle : 2 ^ t ≤ k := Nat.le_of_not_gt hlow
          rw [ite_eq_left hle, ih.p_zero k hle, zero_add]
          have hrest : k - 2 ^ t < 2 ^ t := by omega
          exact ih.q_sign (k - 2 ^ t) hrest
      · intro k hk
        rw [rudinShapiroQ_succ, coeff_sub,
          coeff_X_pow_mul']
        by_cases hlow : k < 2 ^ t
        · rw [ite_eq_right (Nat.not_le.mpr hlow), sub_zero]
          exact ih.p_sign k hlow
        · have hle : 2 ^ t ≤ k := Nat.le_of_not_gt hlow
          rw [ite_eq_left hle, ih.p_zero k hle, zero_sub]
          have hrest : k - 2 ^ t < 2 ^ t := by omega
          rcases ih.q_sign (k - 2 ^ t) hrest with h | h
          · right
            rw [h]
          · left
            rw [h]
            simp
      · intro k hk
        rw [rudinShapiroP_succ, coeff_add,
          coeff_X_pow_mul']
        have hle : 2 ^ t ≤ k := by omega
        rw [ite_eq_left hle, ih.p_zero k hle, zero_add]
        apply ih.q_zero
        omega
      · intro k hk
        rw [rudinShapiroQ_succ, coeff_sub,
          coeff_X_pow_mul']
        have hle : 2 ^ t ≤ k := by omega
        rw [ite_eq_left hle, ih.p_zero k hle, zero_sub]
        rw [ih.q_zero]
        · simp
        · omega

theorem coeff_rudinShapiroP_eq_one_or_neg_one {t k : ℕ} (hk : k < 2 ^ t) :
    (rudinShapiroP t).coeff k = 1 ∨ (rudinShapiroP t).coeff k = -1 :=
  (rudinShapiro_coeffFacts t).p_sign k hk

theorem coeff_rudinShapiroQ_eq_one_or_neg_one {t k : ℕ} (hk : k < 2 ^ t) :
    (rudinShapiroQ t).coeff k = 1 ∨ (rudinShapiroQ t).coeff k = -1 :=
  (rudinShapiro_coeffFacts t).q_sign k hk

theorem coeff_rudinShapiroP_eq_zero {t k : ℕ} (hk : 2 ^ t ≤ k) :
    (rudinShapiroP t).coeff k = 0 :=
  (rudinShapiro_coeffFacts t).p_zero k hk

theorem coeff_rudinShapiroQ_eq_zero {t k : ℕ} (hk : 2 ^ t ≤ k) :
    (rudinShapiroQ t).coeff k = 0 :=
  (rudinShapiro_coeffFacts t).q_zero k hk

theorem natDegree_rudinShapiroP (t : ℕ) :
    (rudinShapiroP t).natDegree = 2 ^ t - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    apply coeff_rudinShapiroP_eq_zero
    have hpos : 0 < 2 ^ t := by positivity
    omega
  · have hpos : 0 < 2 ^ t := by positivity
    have hlt : 2 ^ t - 1 < 2 ^ t := by omega
    rcases coeff_rudinShapiroP_eq_one_or_neg_one hlt with h | h <;> simp [h]

theorem natDegree_rudinShapiroQ (t : ℕ) :
    (rudinShapiroQ t).natDegree = 2 ^ t - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    apply coeff_rudinShapiroQ_eq_zero
    have hpos : 0 < 2 ^ t := by positivity
    omega
  · have hpos : 0 < 2 ^ t := by positivity
    have hlt : 2 ^ t - 1 < 2 ^ t := by omega
    rcases coeff_rudinShapiroQ_eq_one_or_neg_one hlt with h | h <;> simp [h]

def polynomialPrefix (p : Polynomial ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range m, Polynomial.C (p.coeff k) * Polynomial.X ^ k

@[simp] theorem polynomialPrefix_zero (p : Polynomial ℂ) : polynomialPrefix p 0 = 0 := by
  simp [polynomialPrefix]

theorem coeff_polynomialPrefix (p : Polynomial ℂ) (m k : ℕ) :
    (polynomialPrefix p m).coeff k = if k < m then p.coeff k else 0 := by
  simp [polynomialPrefix, coeff_C_mul]

theorem coeff_rudinShapiroP_succ_of_lt {t k : ℕ} (hk : k < 2 ^ t) :
    (rudinShapiroP (t + 1)).coeff k = (rudinShapiroP t).coeff k := by
  rw [rudinShapiroP_succ, coeff_add, coeff_X_pow_mul',
    ite_eq_right (Nat.not_le.mpr hk), add_zero]

theorem coeff_rudinShapiroQ_succ_of_lt {t k : ℕ} (hk : k < 2 ^ t) :
    (rudinShapiroQ (t + 1)).coeff k = (rudinShapiroP t).coeff k := by
  rw [rudinShapiroQ_succ, coeff_sub, coeff_X_pow_mul',
    ite_eq_right (Nat.not_le.mpr hk), sub_zero]

@[simp] theorem coeff_rudinShapiroP_succ_add (t k : ℕ) :
    (rudinShapiroP (t + 1)).coeff (2 ^ t + k) = (rudinShapiroQ t).coeff k := by
  rw [rudinShapiroP_succ, coeff_add, coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_right _ _), coeff_rudinShapiroP_eq_zero]
  · simp
  · exact Nat.le_add_right _ _

@[simp] theorem coeff_rudinShapiroQ_succ_add (t k : ℕ) :
    (rudinShapiroQ (t + 1)).coeff (2 ^ t + k) = -(rudinShapiroQ t).coeff k := by
  rw [rudinShapiroQ_succ, coeff_sub, coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_right _ _), coeff_rudinShapiroP_eq_zero]
  · simp
  · exact Nat.le_add_right _ _

theorem polynomialPrefix_rudinShapiroP_succ_of_le {t m : ℕ} (hm : m ≤ 2 ^ t) :
    polynomialPrefix (rudinShapiroP (t + 1)) m =
      polynomialPrefix (rudinShapiroP t) m := by
  ext k
  rw [coeff_polynomialPrefix, coeff_polynomialPrefix]
  split_ifs with hk
  · exact coeff_rudinShapiroP_succ_of_lt (lt_of_lt_of_le hk hm)
  · rfl

theorem polynomialPrefix_rudinShapiroQ_succ_of_le {t m : ℕ} (hm : m ≤ 2 ^ t) :
    polynomialPrefix (rudinShapiroQ (t + 1)) m =
      polynomialPrefix (rudinShapiroP t) m := by
  ext k
  rw [coeff_polynomialPrefix, coeff_polynomialPrefix]
  split_ifs with hk
  · exact coeff_rudinShapiroQ_succ_of_lt (lt_of_lt_of_le hk hm)
  · rfl

theorem polynomialPrefix_rudinShapiroP_succ_add (t r : ℕ) :
    polynomialPrefix (rudinShapiroP (t + 1)) (2 ^ t + r) =
      rudinShapiroP t + Polynomial.X ^ (2 ^ t) * polynomialPrefix (rudinShapiroQ t) r := by
  ext k
  rw [coeff_polynomialPrefix, coeff_add, coeff_X_pow_mul',
    coeff_polynomialPrefix]
  by_cases hlow : k < 2 ^ t
  · have htotal : k < 2 ^ t + r := lt_of_lt_of_le hlow (Nat.le_add_right _ _)
    rw [ite_eq_left htotal, ite_eq_right (Nat.not_le.mpr hlow), add_zero]
    exact coeff_rudinShapiroP_succ_of_lt hlow
  · have hle : 2 ^ t ≤ k := Nat.le_of_not_gt hlow
    rw [ite_eq_left hle, coeff_rudinShapiroP_eq_zero hle, zero_add]
    by_cases htotal : k < 2 ^ t + r
    · have hrest : k - 2 ^ t < r := by omega
      rw [ite_eq_left htotal, ite_eq_left hrest]
      rw [← Nat.add_sub_of_le hle, coeff_rudinShapiroP_succ_add]
      simp
    · have hrest : ¬ k - 2 ^ t < r := by omega
      rw [ite_eq_right htotal, ite_eq_right hrest]

theorem polynomialPrefix_rudinShapiroQ_succ_add (t r : ℕ) :
    polynomialPrefix (rudinShapiroQ (t + 1)) (2 ^ t + r) =
      rudinShapiroP t - Polynomial.X ^ (2 ^ t) * polynomialPrefix (rudinShapiroQ t) r := by
  ext k
  rw [coeff_polynomialPrefix, coeff_sub, coeff_X_pow_mul',
    coeff_polynomialPrefix]
  by_cases hlow : k < 2 ^ t
  · have htotal : k < 2 ^ t + r := lt_of_lt_of_le hlow (Nat.le_add_right _ _)
    rw [ite_eq_left htotal, ite_eq_right (Nat.not_le.mpr hlow), sub_zero]
    exact coeff_rudinShapiroQ_succ_of_lt hlow
  · have hle : 2 ^ t ≤ k := Nat.le_of_not_gt hlow
    rw [ite_eq_left hle, coeff_rudinShapiroP_eq_zero hle, zero_sub]
    by_cases htotal : k < 2 ^ t + r
    · have hrest : k - 2 ^ t < r := by omega
      rw [ite_eq_left htotal, ite_eq_left hrest]
      rw [← Nat.add_sub_of_le hle, coeff_rudinShapiroQ_succ_add]
      simp
    · have hrest : ¬ k - 2 ^ t < r := by omega
      rw [ite_eq_right htotal, ite_eq_right hrest, neg_zero]

private lemma sqrt_two_mul_add_five_sqrt_le_five_sqrt_add
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    sqrt (2 * x) + 5 * sqrt y ≤ 5 * sqrt (x + y) := by
  have h2x : 0 ≤ 2 * x := by positivity
  have hxy : 0 ≤ x + y := by positivity
  have hs2x := sq_sqrt h2x
  have hsy := sq_sqrt hy
  have hsxy := sq_sqrt hxy
  have hn2x := sqrt_nonneg (2 * x)
  have hny := sqrt_nonneg y
  have hnxy := sqrt_nonneg (x + y)
  nlinarith [sq_nonneg (sqrt (2 * x) - sqrt y),
    sq_nonneg (sqrt (2 * x) + 5 * sqrt y - 5 * sqrt (x + y))]

theorem norm_eval_polynomialPrefix_rudinShapiro (t m : ℕ) {z : ℂ}
    (hm : m ≤ 2 ^ t) (hz : ‖z‖ = 1) :
    ‖(polynomialPrefix (rudinShapiroP t) m).eval z‖ ≤ 5 * sqrt m ∧
      ‖(polynomialPrefix (rudinShapiroQ t) m).eval z‖ ≤ 5 * sqrt m := by
  induction t generalizing m with
  | zero =>
      have hm' : m ≤ 1 := by simpa using hm
      interval_cases m <;> norm_num [polynomialPrefix, rudinShapiroP, rudinShapiroQ]
  | succ t ih =>
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by simp [pow_succ, mul_two]
      by_cases hlow : m ≤ 2 ^ t
      · rw [polynomialPrefix_rudinShapiroP_succ_of_le hlow,
          polynomialPrefix_rudinShapiroQ_succ_of_le hlow]
        exact ⟨(ih m hlow).1, (ih m hlow).1⟩
      · have hAm : 2 ^ t ≤ m := by omega
        let r := m - 2 ^ t
        have hm_eq : 2 ^ t + r = m := by
          dsimp [r]
          omega
        have hr : r ≤ 2 ^ t := by omega
        have hir := ih r hr
        have hfull := norm_eval_rudinShapiroP_le t hz
        have hcastpow : (2 ^ (t + 1) : ℝ) = 2 * (2 ^ t : ℝ) := by
          rw [pow_succ]
          ring
        have hsqrt : sqrt (2 ^ (t + 1) : ℝ) =
            sqrt (2 * (2 ^ t : ℝ)) := congrArg sqrt hcastpow
        have hsqrt_bound : sqrt (2 * (2 ^ t : ℝ)) + 5 * sqrt (r : ℝ) ≤
            5 * sqrt ((2 ^ t : ℝ) + r) := by
          apply sqrt_two_mul_add_five_sqrt_le_five_sqrt_add
          · positivity
          · positivity
          · exact_mod_cast hr
        constructor
        · rw [← hm_eq, polynomialPrefix_rudinShapiroP_succ_add,
            eval_add, eval_mul, eval_pow, eval_X]
          calc
            ‖(rudinShapiroP t).eval z + z ^ 2 ^ t *
                (polynomialPrefix (rudinShapiroQ t) r).eval z‖
                ≤ ‖(rudinShapiroP t).eval z‖ +
                    ‖z ^ 2 ^ t * (polynomialPrefix (rudinShapiroQ t) r).eval z‖ :=
              norm_add_le _ _
            _ = ‖(rudinShapiroP t).eval z‖ +
                ‖(polynomialPrefix (rudinShapiroQ t) r).eval z‖ := by
              rw [norm_mul, norm_pow, hz, one_pow, one_mul]
            _ ≤ sqrt (2 * (2 ^ t : ℝ)) + 5 * sqrt (r : ℝ) := by
              rw [← hsqrt]
              exact add_le_add hfull hir.2
            _ ≤ 5 * sqrt ((2 ^ t : ℝ) + r) := hsqrt_bound
            _ = 5 * sqrt ((2 ^ t + r : ℕ) : ℝ) := by norm_num
        · rw [← hm_eq, polynomialPrefix_rudinShapiroQ_succ_add,
            eval_sub, eval_mul, eval_pow, eval_X]
          calc
            ‖(rudinShapiroP t).eval z - z ^ 2 ^ t *
                (polynomialPrefix (rudinShapiroQ t) r).eval z‖
                ≤ ‖(rudinShapiroP t).eval z‖ +
                    ‖z ^ 2 ^ t * (polynomialPrefix (rudinShapiroQ t) r).eval z‖ :=
              norm_sub_le _ _
            _ = ‖(rudinShapiroP t).eval z‖ +
                ‖(polynomialPrefix (rudinShapiroQ t) r).eval z‖ := by
              rw [norm_mul, norm_pow, hz, one_pow, one_mul]
            _ ≤ sqrt (2 * (2 ^ t : ℝ)) + 5 * sqrt (r : ℝ) := by
              rw [← hsqrt]
              exact add_le_add hfull hir.2
            _ ≤ 5 * sqrt ((2 ^ t : ℝ) + r) := hsqrt_bound
            _ = 5 * sqrt ((2 ^ t + r : ℕ) : ℝ) := by norm_num

theorem norm_eval_polynomialPrefix_rudinShapiroP_le (t m : ℕ) {z : ℂ}
    (hm : m ≤ 2 ^ t) (hz : ‖z‖ = 1) :
    ‖(polynomialPrefix (rudinShapiroP t) m).eval z‖ ≤ 5 * sqrt m :=
  (norm_eval_polynomialPrefix_rudinShapiro t m hm hz).1

end

end

section

open scoped ComplexConjugate

noncomputable section

def evenT (t : ℕ) : ℕ := 2 ^ (t + 10)

def gammaNumerator (t : ℕ) : ℕ :=
  2 ^ (t + 11) + 2 ^ t - 1

structure EvenParameters (n t : ℕ) (γ : ℝ) : Prop where
  t_odd : Odd t
  gamma_pos : 0 < γ
  gamma_le : γ ≤ 1 / 2 ^ 40
  equation : γ * n = gammaNumerator t

def evenCPrime (t : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ t)).image (fun j => evenT t + j) ∪
    (Finset.range (2 ^ t)).image (fun j => 2 * evenT t + j)

def evenC (t : ℕ) : Finset ℕ :=
  (evenCPrime t).image (fun j => 2 * j)

def evenSPrime (n t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n) \ evenCPrime t

def evenS (n t : ℕ) : Finset ℕ :=
  (evenSPrime n t).image (fun j => 2 * j)

def cosineBlock (t : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ evenT t * rudinShapiroP t +
    Polynomial.X ^ (2 * evenT t) * rudinShapiroQ t

def deletedEvenBlock (t : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ evenT t * rudinShapiroP t +
    Polynomial.X ^ (2 * evenT t) * rudinShapiroP t

def evenRemainder (n t u : ℕ) : Polynomial ℂ :=
  polynomialPrefix (rudinShapiroP u) (n + 1) - deletedEvenBlock t

def evenCosine (t : ℕ) (θ : ℝ) : ℝ :=
  (cosineBlock t).eval (unitPoint (2 * θ)) |>.re

def evenSine (n t u : ℕ) (θ : ℝ) : ℝ :=
  (evenRemainder n t u).eval (unitPoint (2 * θ)) |>.im

lemma evenT_eq_pow_mul (t : ℕ) : evenT t = 2 ^ t * 2 ^ 10 := by
  simp [evenT, pow_add]

lemma two_mul_evenT (t : ℕ) : 2 * evenT t = 2 ^ (t + 11) := by
  simp [evenT, pow_succ']

lemma evenT_add_pow_le_two_mul_evenT (t : ℕ) :
    evenT t + 2 ^ t ≤ 2 * evenT t := by
  rw [evenT_eq_pow_mul]
  have hpos : 0 < 2 ^ t := by positivity
  nlinarith [show (2 ^ 10 : ℕ) = 1024 by norm_num]

lemma pow_le_evenT (t : ℕ) : 2 ^ t ≤ evenT t := by
  rw [evenT_eq_pow_mul]
  have hpos : 0 < 2 ^ t := by positivity
  nlinarith [show (2 ^ 10 : ℕ) = 1024 by norm_num]

lemma gammaNumerator_add_one (t : ℕ) :
    gammaNumerator t + 1 = 2 * evenT t + 2 ^ t := by
  have hp : 0 < 2 ^ (t + 11) := by positivity
  have hone : 1 ≤ 2 ^ (t + 11) := hp
  have hsum : 1 ≤ 2 ^ (t + 11) + 2 ^ t :=
    hone.trans (Nat.le_add_right _ _)
  rw [gammaNumerator, Nat.sub_add_cancel hsum, two_mul_evenT]

lemma EvenParameters.gamma_le_one {n t : ℕ} {γ : ℝ}
    (h : EvenParameters n t γ) : γ ≤ 1 := by
  calc
    γ ≤ 1 / (2 : ℝ) ^ 40 := h.gamma_le
    _ ≤ 1 := by norm_num

lemma EvenParameters.numerator_le_n {n t : ℕ} {γ : ℝ}
    (h : EvenParameters n t γ) : gammaNumerator t ≤ n := by
  have hnonneg : 0 ≤ (n : ℝ) := by positivity
  have hreal : (gammaNumerator t : ℝ) ≤ n := by
    rw [← h.equation]
    nlinarith [h.gamma_le_one]
  exact_mod_cast hreal

lemma EvenParameters.pow_t_add_eleven_le_n {n t : ℕ} {γ : ℝ}
    (h : EvenParameters n t γ) : 2 ^ (t + 11) ≤ n := by
  apply le_trans _ h.numerator_le_n
  rw [gammaNumerator]
  have hpos : 0 < 2 ^ t := by positivity
  omega

lemma EvenParameters.five_le_n {n t : ℕ} {γ : ℝ}
    (h : EvenParameters n t γ) : 5 ≤ n := by
  have hp := h.pow_t_add_eleven_le_n
  have hbase : 2 ^ 11 ≤ 2 ^ (t + 11) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at hbase
  omega

lemma EvenParameters.pow_t_add_five_le_n {n t : ℕ} {γ : ℝ}
    (h : EvenParameters n t γ) : 2 ^ (t + 5) ≤ n :=
  (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h.pow_t_add_eleven_le_n

lemma EvenParameters.blocks_fit {n t : ℕ} {γ : ℝ}
    (h : EvenParameters n t γ) :
    2 * evenT t + 2 ^ t ≤ n + 1 := by
  rw [← gammaNumerator_add_one]
  exact Nat.add_le_add_right h.numerator_le_n 1

@[simp] lemma mem_evenCPrime (t k : ℕ) :
    k ∈ evenCPrime t ↔
      (∃ j < 2 ^ t, k = evenT t + j) ∨
      ∃ j < 2 ^ t, k = 2 * evenT t + j := by
  simp [evenCPrime, eq_comm]

@[simp] lemma mem_evenC (t k : ℕ) :
    k ∈ evenC t ↔ ∃ j ∈ evenCPrime t, k = 2 * j := by
  simp [evenC, eq_comm]

@[simp] lemma mem_evenSPrime (n t k : ℕ) :
    k ∈ evenSPrime n t ↔ 1 ≤ k ∧ k ≤ n ∧ k ∉ evenCPrime t := by
  simp [evenSPrime, and_assoc]

@[simp] lemma mem_evenS (n t k : ℕ) :
    k ∈ evenS n t ↔ ∃ j ∈ evenSPrime n t, k = 2 * j := by
  simp [evenS, eq_comm]

lemma evenCPrime_subset_range {n t : ℕ}
    (hblock : 2 * evenT t + 2 ^ t ≤ n + 1) :
    evenCPrime t ⊆ Finset.range (n + 1) := by
  intro k hk
  rw [mem_evenCPrime] at hk
  simp only [Finset.mem_range]
  rcases hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have hsep := evenT_add_pow_le_two_mul_evenT t
    omega
  · omega

lemma evenC_disjoint_evenS (n t : ℕ) : Disjoint (evenC t) (evenS n t) := by
  rw [Finset.disjoint_left]
  intro k hkC hkS
  rw [mem_evenC] at hkC
  rw [mem_evenS] at hkS
  obtain ⟨a, ha, rfl⟩ := hkC
  obtain ⟨b, hb, hab⟩ := hkS
  have : a = b := by omega
  subst b
  exact (mem_evenSPrime n t a).mp hb |>.2.2 ha

lemma coeff_cosineBlock_first (t j : ℕ) (hj : j < 2 ^ t) :
    (cosineBlock t).coeff (evenT t + j) =
      (rudinShapiroP t).coeff j := by
  rw [cosineBlock, coeff_add,
    coeff_X_pow_mul', coeff_X_pow_mul']
  have hnot : ¬2 * evenT t ≤ evenT t + j := by
    have hsep := evenT_add_pow_le_two_mul_evenT t
    omega
  rw [ite_eq_left (Nat.le_add_right _ _), ite_eq_right hnot]
  simp

lemma coeff_cosineBlock_second (t j : ℕ) (hj : j < 2 ^ t) :
    (cosineBlock t).coeff (2 * evenT t + j) =
      (rudinShapiroQ t).coeff j := by
  rw [cosineBlock, coeff_add,
    coeff_X_pow_mul', coeff_X_pow_mul']
  have hfirst : evenT t ≤ 2 * evenT t + j := by omega
  rw [ite_eq_left hfirst, ite_eq_left (Nat.le_add_right _ _)]
  have hsub : 2 * evenT t + j - evenT t = evenT t + j := by omega
  rw [hsub, coeff_rudinShapiroP_eq_zero]
  · simp
  · exact (pow_le_evenT t).trans (Nat.le_add_right _ _)

lemma coeff_cosineBlock_eq_zero_of_outside (t k : ℕ)
    (hk : k ∉ evenCPrime t) :
    (cosineBlock t).coeff k = 0 := by
  rw [cosineBlock, coeff_add,
    coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hT : evenT t ≤ k
  · rw [ite_eq_left hT]
    by_cases h2T : 2 * evenT t ≤ k
    · rw [ite_eq_left h2T]
      have hq : 2 ^ t ≤ k - 2 * evenT t := by
        by_contra hq
        have hq' : k - 2 * evenT t < 2 ^ t := Nat.lt_of_not_ge hq
        apply hk
        rw [mem_evenCPrime]
        right
        exact ⟨k - 2 * evenT t, hq', (Nat.add_sub_of_le h2T).symm⟩
      have hp : 2 ^ t ≤ k - evenT t := by omega
      rw [coeff_rudinShapiroP_eq_zero hp, coeff_rudinShapiroQ_eq_zero hq,
        zero_add]
    · rw [ite_eq_right h2T, add_zero]
      apply coeff_rudinShapiroP_eq_zero
      by_contra hp
      have hp' : k - evenT t < 2 ^ t := Nat.lt_of_not_ge hp
      apply hk
      rw [mem_evenCPrime]
      left
      exact ⟨k - evenT t, hp', (Nat.add_sub_of_le hT).symm⟩
  · rw [ite_eq_right hT]
    have h2T : ¬2 * evenT t ≤ k := by omega
    rw [ite_eq_right h2T, zero_add]

theorem support_cosineBlock (t : ℕ) :
    (cosineBlock t).support = evenCPrime t := by
  ext k
  simp only [mem_support_iff, ne_eq, mem_evenCPrime]
  constructor
  · intro hk
    by_contra hout
    apply hk
    apply coeff_cosineBlock_eq_zero_of_outside t k
    rwa [mem_evenCPrime]
  · intro hk
    rcases hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [coeff_cosineBlock_first t j hj]
      rcases coeff_rudinShapiroP_eq_one_or_neg_one hj with h | h <;>
        rw [h] <;> norm_num
    · rw [coeff_cosineBlock_second t j hj]
      rcases coeff_rudinShapiroQ_eq_one_or_neg_one hj with h | h <;>
        rw [h] <;> norm_num

lemma coeff_deletedEvenBlock_first (t j : ℕ) (hj : j < 2 ^ t) :
    (deletedEvenBlock t).coeff (evenT t + j) =
      (rudinShapiroP t).coeff j := by
  rw [deletedEvenBlock, coeff_add,
    coeff_X_pow_mul', coeff_X_pow_mul']
  have hnot : ¬2 * evenT t ≤ evenT t + j := by
    have hsep := evenT_add_pow_le_two_mul_evenT t
    omega
  rw [ite_eq_left (Nat.le_add_right _ _), ite_eq_right hnot]
  simp

lemma coeff_deletedEvenBlock_second (t j : ℕ) (hj : j < 2 ^ t) :
    (deletedEvenBlock t).coeff (2 * evenT t + j) =
      (rudinShapiroP t).coeff j := by
  rw [deletedEvenBlock, coeff_add,
    coeff_X_pow_mul', coeff_X_pow_mul']
  have hfirst : evenT t ≤ 2 * evenT t + j := by omega
  rw [ite_eq_left hfirst, ite_eq_left (Nat.le_add_right _ _)]
  have hsub : 2 * evenT t + j - evenT t = evenT t + j := by omega
  rw [hsub, coeff_rudinShapiroP_eq_zero]
  · simp
  · exact (pow_le_evenT t).trans (Nat.le_add_right _ _)

lemma coeff_deletedEvenBlock_eq_zero_of_outside (t k : ℕ)
    (hk : k ∉ evenCPrime t) :
    (deletedEvenBlock t).coeff k = 0 := by
  rw [deletedEvenBlock, coeff_add,
    coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hT : evenT t ≤ k
  · rw [ite_eq_left hT]
    by_cases h2T : 2 * evenT t ≤ k
    · rw [ite_eq_left h2T]
      have hsecond : 2 ^ t ≤ k - 2 * evenT t := by
        by_contra hsecond
        apply hk
        rw [mem_evenCPrime]
        right
        exact ⟨k - 2 * evenT t, Nat.lt_of_not_ge hsecond,
          (Nat.add_sub_of_le h2T).symm⟩
      have hfirst : 2 ^ t ≤ k - evenT t := by omega
      rw [coeff_rudinShapiroP_eq_zero hfirst,
        coeff_rudinShapiroP_eq_zero hsecond, zero_add]
    · rw [ite_eq_right h2T, add_zero]
      apply coeff_rudinShapiroP_eq_zero
      by_contra hfirst
      apply hk
      rw [mem_evenCPrime]
      left
      exact ⟨k - evenT t, Nat.lt_of_not_ge hfirst,
        (Nat.add_sub_of_le hT).symm⟩
  · rw [ite_eq_right hT]
    have h2T : ¬2 * evenT t ≤ k := by omega
    rw [ite_eq_right h2T, zero_add]

lemma coeff_rudinShapiroP_stable {a b k : ℕ} (hab : a ≤ b) (hk : k < 2 ^ a) :
    (rudinShapiroP b).coeff k = (rudinShapiroP a).coeff k := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
      have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
      rw [coeff_rudinShapiroP_succ_of_lt (hk.trans_le hpow), ih]

lemma coeff_rudinShapiroQ_add_ten (t j : ℕ) (hj : j < 2 ^ t) :
    (rudinShapiroQ (t + 10)).coeff j = (rudinShapiroP t).coeff j := by
  have hpow : 2 ^ t ≤ 2 ^ (t + 9) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show t + 10 = (t + 9) + 1 by omega,
    coeff_rudinShapiroQ_succ_of_lt (hj.trans_le hpow)]
  exact coeff_rudinShapiroP_stable (by omega) hj

lemma coeff_rudinShapiroQ_add_eleven (t j : ℕ) (hj : j < 2 ^ t) :
    (rudinShapiroQ (t + 11)).coeff j = (rudinShapiroP t).coeff j := by
  have hpow : 2 ^ t ≤ 2 ^ (t + 10) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show t + 11 = (t + 10) + 1 by omega,
    coeff_rudinShapiroQ_succ_of_lt (hj.trans_le hpow)]
  exact coeff_rudinShapiroP_stable (by omega) hj

lemma coeff_rudinShapiroP_late_first_block {t u j : ℕ}
    (hu : t + 12 ≤ u) (hj : j < 2 ^ t) :
    (rudinShapiroP u).coeff (evenT t + j) =
      (rudinShapiroP t).coeff j := by
  have hindex : evenT t + j < 2 ^ (t + 11) := by
    rw [← two_mul_evenT]
    have hsep := evenT_add_pow_le_two_mul_evenT t
    omega
  calc
    (rudinShapiroP u).coeff (evenT t + j) =
        (rudinShapiroP (t + 11)).coeff (evenT t + j) :=
      coeff_rudinShapiroP_stable (by omega) hindex
    _ = (rudinShapiroQ (t + 10)).coeff j := by
      simpa [evenT] using coeff_rudinShapiroP_succ_add (t + 10) j
    _ = (rudinShapiroP t).coeff j := coeff_rudinShapiroQ_add_ten t j hj

lemma coeff_rudinShapiroP_late_second_block {t u j : ℕ}
    (hu : t + 12 ≤ u) (hj : j < 2 ^ t) :
    (rudinShapiroP u).coeff (2 * evenT t + j) =
      (rudinShapiroP t).coeff j := by
  have hindex : 2 * evenT t + j < 2 ^ (t + 12) := by
    have hsmall := pow_le_evenT t
    rw [show 2 ^ (t + 12) = 2 * evenT t + 2 * evenT t by
      simp [evenT, pow_add]
      ring]
    omega
  calc
    (rudinShapiroP u).coeff (2 * evenT t + j) =
        (rudinShapiroP (t + 12)).coeff (2 * evenT t + j) :=
      coeff_rudinShapiroP_stable hu hindex
    _ = (rudinShapiroQ (t + 11)).coeff j := by
      simpa [two_mul_evenT] using coeff_rudinShapiroP_succ_add (t + 11) j
    _ = (rudinShapiroP t).coeff j := coeff_rudinShapiroQ_add_eleven t j hj

lemma coeff_rudinShapiroP_late_eq_deleted {t u k : ℕ}
    (hu : t + 12 ≤ u) (hk : k ∈ evenCPrime t) :
    (rudinShapiroP u).coeff k = (deletedEvenBlock t).coeff k := by
  rw [mem_evenCPrime] at hk
  rcases hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [coeff_rudinShapiroP_late_first_block hu hj,
      coeff_deletedEvenBlock_first t j hj]
  · rw [coeff_rudinShapiroP_late_second_block hu hj,
      coeff_deletedEvenBlock_second t j hj]

lemma coeff_evenRemainder_of_mem_CPrime {n t u k : ℕ}
    (hu : t + 12 ≤ u) (hblock : 2 * evenT t + 2 ^ t ≤ n + 1)
    (hk : k ∈ evenCPrime t) :
    (evenRemainder n t u).coeff k = 0 := by
  have hkrange := evenCPrime_subset_range hblock hk
  simp only [Finset.mem_range] at hkrange
  rw [evenRemainder, coeff_sub,
    coeff_polynomialPrefix, ite_eq_left hkrange,
    coeff_rudinShapiroP_late_eq_deleted hu hk, sub_self]

lemma coeff_evenRemainder_sign_of_outside {n t u k : ℕ}
    (hprefix : n + 1 ≤ 2 ^ u) (hk : k < n + 1)
    (hkC : k ∉ evenCPrime t) :
    (evenRemainder n t u).coeff k = 1 ∨
      (evenRemainder n t u).coeff k = -1 := by
  rw [evenRemainder, coeff_sub,
    coeff_polynomialPrefix, ite_eq_left hk,
    coeff_deletedEvenBlock_eq_zero_of_outside t k hkC, sub_zero]
  exact coeff_rudinShapiroP_eq_one_or_neg_one (hk.trans_le hprefix)

theorem coeff_evenRemainder_sign_of_mem_evenSPrime {n t u k : ℕ}
    (hprefix : n + 1 ≤ 2 ^ u) (hk : k ∈ evenSPrime n t) :
    (evenRemainder n t u).coeff k = 1 ∨
      (evenRemainder n t u).coeff k = -1 := by
  rw [mem_evenSPrime] at hk
  exact coeff_evenRemainder_sign_of_outside hprefix (by omega) hk.2.2

theorem coeff_evenRemainder_eq_zero_on_CPrime {n t u k : ℕ}
    (hu : t + 12 ≤ u) (hblock : 2 * evenT t + 2 ^ t ≤ n + 1)
    (hk : k ∈ evenCPrime t) :
    (evenRemainder n t u).coeff k = 0 :=
  coeff_evenRemainder_of_mem_CPrime hu hblock hk

theorem evenCosine_eq (t : ℕ) (θ : ℝ) :
    evenCosine t θ =
      ((unitPoint (2 * θ)) ^ evenT t *
          (rudinShapiroP t).eval (unitPoint (2 * θ)) +
        (unitPoint (2 * θ)) ^ (2 * evenT t) *
          (rudinShapiroQ t).eval (unitPoint (2 * θ))).re := by
  simp [evenCosine, cosineBlock]

theorem evenSine_eq (n t u : ℕ) (θ : ℝ) :
    evenSine n t u θ =
      ((polynomialPrefix (rudinShapiroP u) (n + 1)).eval
          (unitPoint (2 * θ)) -
        (unitPoint (2 * θ)) ^ evenT t *
          (rudinShapiroP t).eval (unitPoint (2 * θ)) -
        (unitPoint (2 * θ)) ^ (2 * evenT t) *
          (rudinShapiroP t).eval (unitPoint (2 * θ))).im := by
  simp [evenSine, evenRemainder, deletedEvenBlock]
  ring

private lemma two_mul_sqrt_pow_le_sqrt_nat {n t : ℕ}
    (hscale : 2 ^ (t + 3) ≤ n) :
    2 * sqrt (2 ^ (t + 1) : ℝ) ≤ sqrt n := by
  have hcast : (2 ^ (t + 3) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hscale
  have hpow : (2 ^ (t + 3) : ℝ) = 4 * (2 ^ (t + 1) : ℝ) := by
    rw [show t + 3 = (t + 1) + 2 by omega, pow_add]
    ring
  have hA : 0 ≤ (2 ^ (t + 1) : ℝ) := by positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hsA := sq_sqrt hA
  have hsn := sq_sqrt hn
  have hsAn := sqrt_nonneg (2 ^ (t + 1) : ℝ)
  have hsnn := sqrt_nonneg (n : ℝ)
  rw [hpow] at hcast
  nlinarith

theorem abs_evenCosine_le_sqrt (n t : ℕ)
    (hscale : 2 ^ (t + 3) ≤ n) (θ : ℝ) :
    |evenCosine t θ| ≤ sqrt n := by
  let z := unitPoint (2 * θ)
  have hz : ‖z‖ = 1 := norm_unitPoint _
  have hP := norm_eval_rudinShapiroP_le t hz
  have hQ := norm_eval_rudinShapiroQ_le t hz
  rw [evenCosine_eq]
  change |(z ^ evenT t * (rudinShapiroP t).eval z +
      z ^ (2 * evenT t) * (rudinShapiroQ t).eval z).re| ≤ _
  calc
    |(z ^ evenT t * (rudinShapiroP t).eval z +
        z ^ (2 * evenT t) * (rudinShapiroQ t).eval z).re| ≤
        ‖z ^ evenT t * (rudinShapiroP t).eval z +
          z ^ (2 * evenT t) * (rudinShapiroQ t).eval z‖ :=
      abs_re_le_norm _
    _ ≤ ‖z ^ evenT t * (rudinShapiroP t).eval z‖ +
        ‖z ^ (2 * evenT t) * (rudinShapiroQ t).eval z‖ := norm_add_le _ _
    _ = ‖(rudinShapiroP t).eval z‖ + ‖(rudinShapiroQ t).eval z‖ := by
      simp [norm_mul, norm_pow, hz]
    _ ≤ 2 * sqrt (2 ^ (t + 1) : ℝ) := by linarith
    _ ≤ sqrt n := two_mul_sqrt_pow_le_sqrt_nat hscale

private lemma sqrt_succ_le_eleven_tenths_sqrt {n : ℕ} (hn : 5 ≤ n) :
    sqrt ((n + 1 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * sqrt n := by
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hn1 : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have hs0 := sq_sqrt hn0
  have hs1 := sq_sqrt hn1
  have hs0n := sqrt_nonneg (n : ℝ)
  have hs1n := sqrt_nonneg ((n + 1 : ℕ) : ℝ)
  have hncast : (5 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num only [Nat.cast_add, Nat.cast_one] at hs1
  by_contra hnot
  have hlt : ((11 / 10 : ℝ) * sqrt n) ^ 2 <
      sqrt ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (sq_lt_sq₀ (by positivity) hs1n).2 (lt_of_not_ge hnot)
  norm_num only [Nat.cast_add, Nat.cast_one] at hlt
  have hlt' : (121 / 100 : ℝ) * n < n + 1 := by
    nlinarith [hlt, hs0, hs1]
  nlinarith

private lemma two_mul_sqrt_pow_le_half_sqrt_nat {n t : ℕ}
    (hscale : 2 ^ (t + 5) ≤ n) :
    2 * sqrt (2 ^ (t + 1) : ℝ) ≤ (1 / 2 : ℝ) * sqrt n := by
  have hcast : (2 ^ (t + 5) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hscale
  have hpow : (2 ^ (t + 5) : ℝ) = 16 * (2 ^ (t + 1) : ℝ) := by
    rw [show t + 5 = (t + 1) + 4 by omega, pow_add]
    ring
  have hA : 0 ≤ (2 ^ (t + 1) : ℝ) := by positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hsA := sq_sqrt hA
  have hsn := sq_sqrt hn
  have hsAn := sqrt_nonneg (2 ^ (t + 1) : ℝ)
  have hsnn := sqrt_nonneg (n : ℝ)
  rw [hpow] at hcast
  nlinarith

theorem abs_evenSine_le_six_sqrt (n t u : ℕ)
    (hprefix : n + 1 ≤ 2 ^ u) (hn : 5 ≤ n)
    (hscale : 2 ^ (t + 5) ≤ n) (θ : ℝ) :
    |evenSine n t u θ| ≤ 6 * sqrt n := by
  let z := unitPoint (2 * θ)
  have hz : ‖z‖ = 1 := norm_unitPoint _
  have hpref := norm_eval_polynomialPrefix_rudinShapiroP_le u (n + 1) hprefix hz
  have hP := norm_eval_rudinShapiroP_le t hz
  rw [evenSine_eq]
  change |((polynomialPrefix (rudinShapiroP u) (n + 1)).eval z -
      z ^ evenT t * (rudinShapiroP t).eval z -
      z ^ (2 * evenT t) * (rudinShapiroP t).eval z).im| ≤ _
  calc
    |((polynomialPrefix (rudinShapiroP u) (n + 1)).eval z -
        z ^ evenT t * (rudinShapiroP t).eval z -
        z ^ (2 * evenT t) * (rudinShapiroP t).eval z).im| ≤
        ‖(polynomialPrefix (rudinShapiroP u) (n + 1)).eval z -
          z ^ evenT t * (rudinShapiroP t).eval z -
          z ^ (2 * evenT t) * (rudinShapiroP t).eval z‖ :=
      abs_im_le_norm _
    _ ≤ ‖(polynomialPrefix (rudinShapiroP u) (n + 1)).eval z‖ +
          ‖z ^ evenT t * (rudinShapiroP t).eval z‖ +
          ‖z ^ (2 * evenT t) * (rudinShapiroP t).eval z‖ := by
      calc
        _ ≤ ‖(polynomialPrefix (rudinShapiroP u) (n + 1)).eval z -
              z ^ evenT t * (rudinShapiroP t).eval z‖ +
              ‖z ^ (2 * evenT t) * (rudinShapiroP t).eval z‖ := norm_sub_le _ _
        _ ≤ _ := by
          gcongr
          exact norm_sub_le _ _
    _ = ‖(polynomialPrefix (rudinShapiroP u) (n + 1)).eval z‖ +
          2 * ‖(rudinShapiroP t).eval z‖ := by
      simp [norm_mul, norm_pow, hz]
      ring
    _ ≤ 5 * sqrt ((n + 1 : ℕ) : ℝ) +
          2 * sqrt (2 ^ (t + 1) : ℝ) := by
      exact add_le_add hpref (mul_le_mul_of_nonneg_left hP (by norm_num))
    _ ≤ 5 * ((11 / 10 : ℝ) * sqrt n) +
          (1 / 2 : ℝ) * sqrt n := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (sqrt_succ_le_eleven_tenths_sqrt hn) (by norm_num))
        (two_mul_sqrt_pow_le_half_sqrt_nat hscale)
    _ = 6 * sqrt n := by ring

theorem abs_evenCosine_le_sqrt_of_parameters {n t : ℕ} {γ : ℝ}
    (h : EvenParameters n t γ) (θ : ℝ) :
    |evenCosine t θ| ≤ sqrt n := by
  apply abs_evenCosine_le_sqrt n t
  exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
    h.pow_t_add_five_le_n

theorem abs_evenSine_le_six_sqrt_of_parameters {n t u : ℕ} {γ : ℝ}
    (h : EvenParameters n t γ) (hprefix : n + 1 ≤ 2 ^ u)
    (θ : ℝ) :
    |evenSine n t u θ| ≤ 6 * sqrt n :=
  abs_evenSine_le_six_sqrt n t u hprefix h.five_le_n
    h.pow_t_add_five_le_n θ

end

end

section

namespace Interpolation


theorem exists_iteratedDeriv_eq_zero_of_strictMono :
    ∀ (k : ℕ) (g : ℝ → ℝ) (x : Fin (k + 1) → ℝ),
      ContDiff ℝ k g → StrictMono x → (∀ i, g (x i) = 0) →
      ∃ z ∈ Set.Icc (x 0) (x (Fin.last k)), iteratedDeriv k g z = 0 := by
  intro k
  induction k with
  | zero =>
      intro g x _hg _hx hzero
      refine ⟨x 0, ⟨le_rfl, ?_⟩, ?_⟩
      · simp
      · simpa using hzero 0
  | succ k ih =>
      intro g x hg hx hzero
      have hrolle (i : Fin (k + 1)) :
          ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv g c = 0 := by
        apply exists_deriv_eq_zero
        · exact hx Fin.castSucc_lt_succ
        · exact hg.continuous.continuousOn
        · rw [hzero i.castSucc, hzero i.succ]
      let c : Fin (k + 1) → ℝ := fun i ↦ Classical.choose (hrolle i)
      have hc_mem (i : Fin (k + 1)) :
          c i ∈ Set.Ioo (x i.castSucc) (x i.succ) :=
        (Classical.choose_spec (hrolle i)).1
      have hc_zero (i : Fin (k + 1)) : deriv g (c i) = 0 :=
        (Classical.choose_spec (hrolle i)).2
      have hc_mono : StrictMono c := by
        intro i j hij
        have hij' : i.succ ≤ j.castSucc := by
          apply Fin.mk_le_mk.mpr
          omega
        exact (hc_mem i).2.trans ((hx.monotone hij').trans_lt (hc_mem j).1)
      have hderiv : ContDiff ℝ k (deriv g) := hg.deriv'
      obtain ⟨z, hz, hz0⟩ := ih (deriv g) c hderiv hc_mono hc_zero
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · exact (hc_mem 0).1.le.trans hz.1
      · exact hz.2.trans (hc_mem (Fin.last k)).2.le
      · simpa only [iteratedDeriv_succ'] using hz0

noncomputable def derivativeWeight (k : ℕ) (y : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) : ℝ :=
  (k.factorial : ℝ) /
    ∏ i ∈ (Finset.univ.erase j), (y j - y i)

theorem eval_iterate_derivative_interpolate_top (k : ℕ)
    (y : Fin (k + 1) → ℝ) (v : Fin (k + 1) → ℝ) (hy : Function.Injective y)
    (x : ℝ) :
    ((derivative^[k])
      (Lagrange.interpolate Finset.univ y v)).eval x =
      ∑ i, derivativeWeight k y i * v i := by
  rw [Lagrange.iterate_derivative_interpolate v hy.injOn (by simp)]
  simp [derivativeWeight, Finset.mul_sum, div_eq_mul_inv, mul_comm]
  simp [eval_finsetSum, mul_left_comm]

theorem iteratedDeriv_polynomial_eval (k : ℕ) (P : Polynomial ℝ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ P.eval t) x =
      ((derivative^[k]) P).eval x := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ']
      have hfun : deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t := by
        funext t
        exact P.deriv
      rw [hfun, ih]
      rw [Function.iterate_succ_apply']
      exact congrArg (Polynomial.eval x)
        ((Function.Commute.self_iterate
          (derivative : Polynomial ℝ → Polynomial ℝ) k) P).symm

theorem howell_derivative_approximation (k : ℕ) (f : ℝ → ℝ)
    (y : Fin (k + 1) → ℝ) (x Δ M : ℝ)
    (hf : ContDiff ℝ (k + 1) f) (hy : StrictMono y)
    (_hDelta : 0 ≤ Δ) (hM : 0 ≤ M)
    (hyx : ∀ i, |y i - x| ≤ Δ)
    (hderiv : ∀ t, |iteratedDeriv (k + 1) f t| ≤ M) :
    |iteratedDeriv k f x -
      ∑ i, derivativeWeight k y i * f (y i)| ≤ Δ * M := by
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ y (fun i ↦ f (y i))
  let g : ℝ → ℝ := fun t ↦ f t - P.eval t
  have hP : ContDiff ℝ (k + 1) (fun t ↦ P.eval t) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial n a =>
        simp only [eval_monomial]
        fun_prop
  have hg : ContDiff ℝ k g := by
    apply ContDiff.sub (hf.of_le (by norm_num)) (hP.of_le (by norm_num))
  have hzero : ∀ i, g (y i) = 0 := by
    intro i
    have hPi : P.eval (y i) = f (y i) := by
      dsimp only [P]
      exact Lagrange.eval_interpolate_at_node _ hy.injective.injOn (Finset.mem_univ i)
    dsimp only [g]
    rw [hPi, sub_self]
  obtain ⟨z, hz, hz0⟩ :=
    exists_iteratedDeriv_eq_zero_of_strictMono k g y hg hy hzero
  have hPAt : ContDiffAt ℝ k (fun t ↦ P.eval t) z := (hP.of_le (by norm_num)).contDiffAt
  have hfAt : ContDiffAt ℝ k f z := (hf.of_le (by norm_num)).contDiffAt
  have hzEq : iteratedDeriv k f z =
      ∑ i, derivativeWeight k y i * f (y i) := by
    change iteratedDeriv k (f - fun t ↦ P.eval t) z = 0 at hz0
    rw [iteratedDeriv_sub hfAt hPAt, iteratedDeriv_polynomial_eval,
      eval_iterate_derivative_interpolate_top k y (fun i ↦ f (y i)) hy.injective z] at hz0
    linarith
  have hzDist : |z - x| ≤ Δ := by
    have hleft := (abs_le.mp (hyx (0 : Fin (k + 1)))).1
    have hright := (abs_le.mp (hyx (Fin.last k))).2
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2]
  have hdiff : Differentiable ℝ (iteratedDeriv k f) :=
    hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
  have hmean :
      |iteratedDeriv k f x - iteratedDeriv k f z| ≤ M * |x - z| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := iteratedDeriv k f) (x := z) (y := x)
      (fun t _ ↦ hdiff.differentiableAt)
      (fun t _ ↦ by
        rw [← iteratedDeriv_succ]
        simpa only [norm_eq_abs] using hderiv t)
      convex_univ (Set.mem_univ z) (Set.mem_univ x)
    simpa only [norm_eq_abs] using h
  rw [← hzEq]
  calc
    |iteratedDeriv k f x - iteratedDeriv k f z| ≤ M * |x - z| := hmean
    _ = M * |z - x| := by rw [abs_sub_comm]
    _ ≤ M * Δ := mul_le_mul_of_nonneg_left hzDist hM
    _ = Δ * M := mul_comm _ _

theorem pow_le_abs_prod_of_separated (k : ℕ) (y : Fin (k + 1) → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta)
    (hsep : ∀ i j, i ≠ j → eta ≤ |y i - y j|)
    (j : Fin (k + 1)) :
    eta ^ k ≤ |∏ i ∈ (Finset.univ.erase j), (y j - y i)| := by
  classical
  rw [Finset.abs_prod]
  have hcard : (Finset.univ.erase j).card = k := by simp
  calc
    eta ^ k = eta ^ (Finset.univ.erase j).card := congrArg (eta ^ ·) hcard.symm
    _ = ∏ _i ∈ (Finset.univ.erase j), eta := by simp
    _ ≤ ∏ i ∈ (Finset.univ.erase j), |y j - y i| := by
      apply Finset.prod_le_prod₀ (fun _i _hi ↦ heta)
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simpa only [abs_sub_comm] using hsep i j hij

theorem abs_derivativeWeight_le (k : ℕ) (y : Fin (k + 1) → ℝ) (eta : ℝ)
    (heta : 0 < eta)
    (hsep : ∀ i j, i ≠ j → eta ≤ |y i - y j|)
    (j : Fin (k + 1)) :
    |derivativeWeight k y j| ≤ (k.factorial : ℝ) / eta ^ k := by
  rw [derivativeWeight, abs_div, abs_of_nonneg (Nat.cast_nonneg _)]
  have hprod := pow_le_abs_prod_of_separated k y eta heta.le hsep j
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod

theorem abs_sum_le_card_mul {n : ℕ} (u : Fin n → ℝ) (A : ℝ)
    (hA : ∀ i, |u i| ≤ A) :
    |∑ i, u i| ≤ n * A := by
  calc
    |∑ i, u i| ≤ ∑ i, |u i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, A := sum_le_sum fun i _ ↦ hA i
    _ = n * A := by simp [nsmul_eq_mul]

theorem abs_lagrange_sum_le (k : ℕ) (y : Fin (k + 1) → ℝ) (eta ε : ℝ)
    (heta : 0 < eta) (_hepsilon : 0 ≤ ε)
    (hsep : ∀ i j, i ≠ j → eta ≤ |y i - y j|)
    (v : Fin (k + 1) → ℝ) (hv : ∀ i, |v i| ≤ ε) :
    |∑ i, derivativeWeight k y i * v i| ≤
      (k + 1) * ((k.factorial : ℝ) / eta ^ k * ε) := by
  have h := abs_sum_le_card_mul
    (fun i ↦ derivativeWeight k y i * v i)
    ((k.factorial : ℝ) / eta ^ k * ε) (fun i ↦ by
      rw [abs_mul]
      exact mul_le_mul
        (abs_derivativeWeight_le k y eta heta hsep i) (hv i)
        (abs_nonneg _) (by positivity))
  simpa [Nat.cast_add, Nat.cast_one] using h

theorem howell_bound_of_approximation (k : ℕ) (y : Fin (k + 1) → ℝ)
    (eta ε remainder d : ℝ)
    (heta : 0 < eta) (hε : 0 ≤ ε) (_hremainder : 0 ≤ remainder)
    (hsep : ∀ i j, i ≠ j → eta ≤ |y i - y j|)
    (v : Fin (k + 1) → ℝ) (hv : ∀ i, |v i| ≤ ε)
    (happrox : |d - ∑ i, derivativeWeight k y i * v i| ≤ remainder) :
    |d| ≤ remainder + (k + 1) * ((k.factorial : ℝ) / eta ^ k * ε) := by
  have hsum := abs_lagrange_sum_le k y eta ε heta hε hsep v hv
  calc
    |d| = |(d - ∑ i, derivativeWeight k y i * v i) +
        ∑ i, derivativeWeight k y i * v i| := by ring_nf
    _ ≤ |d - ∑ i, derivativeWeight k y i * v i| +
        |∑ i, derivativeWeight k y i * v i| := abs_add_le _ _
    _ ≤ remainder + (k + 1) * ((k.factorial : ℝ) / eta ^ k * ε) :=
      add_le_add happrox hsum

theorem howell_lt_quarter (k : ℕ) (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3)
    (y : Fin (k + 1) → ℝ) (eta d : ℝ)
    (heta : 0 < eta) (hetaSmall : eta < (1 : ℝ) / 2048)
    (hsep : ∀ i j, i ≠ j → eta ≤ |y i - y j|)
    (v : Fin (k + 1) → ℝ) (hv : ∀ i, |v i| ≤ eta ^ 3 / 128)
    (happrox : |d - ∑ i, derivativeWeight k y i * v i| ≤ 126 * eta) :
    |d| < 1 / 4 := by
  have hetaPow : 0 ≤ eta ^ 3 / 128 := by positivity
  have hbound := howell_bound_of_approximation k y eta (eta ^ 3 / 128)
    (126 * eta) d heta hetaPow (by positivity) hsep v hv happrox
  have hetaOne : eta < 1 := by
    calc
      eta < (1 : ℝ) / 2048 := hetaSmall
      _ < 1 := by norm_num
  have hetaLeOne : eta ≤ 1 := hetaOne.le
  have hetaSqLeOne : eta ^ 2 ≤ 1 := by nlinarith [sq_nonneg eta]
  have hinterp :
      (k + 1 : ℝ) * ((k.factorial : ℝ) / eta ^ k * (eta ^ 3 / 128)) ≤ 3 / 16 := by
    interval_cases k <;> norm_num at hk₁ hk₃ ⊢
    · field_simp [ne_of_gt heta]
      nlinarith [sq_nonneg eta]
    · field_simp [ne_of_gt heta]
      nlinarith
    · field_simp [ne_of_gt heta]
      norm_num
  have hrem : 126 * eta < 1 / 16 := by
    norm_num at hetaSmall ⊢
    nlinarith
  nlinarith

theorem howell_lt_quarter_of_nodes (k : ℕ) (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3)
    (f : ℝ → ℝ) (y : Fin (k + 1) → ℝ) (x eta : ℝ)
    (hf : ContDiff ℝ (k + 1) f) (hy : StrictMono y)
    (heta : 0 < eta) (hetaSmall : eta < (1 : ℝ) / 2048)
    (hsep : ∀ i j, i ≠ j → eta ≤ |y i - y j|)
    (hyx : ∀ i, |y i - x| ≤ 7 * eta)
    (hvalue : ∀ i, |f (y i)| ≤ eta ^ 3 / 128)
    (hderiv : ∀ t, |iteratedDeriv (k + 1) f t| ≤ 18) :
    |iteratedDeriv k f x| < 1 / 4 := by
  have happrox' := howell_derivative_approximation k f y x (7 * eta) 18 hf hy
    (by positivity) (by norm_num) hyx hderiv
  have happrox :
      |iteratedDeriv k f x -
        ∑ i, derivativeWeight k y i * f (y i)| ≤ 126 * eta := by
    convert happrox' using 1
    ring
  exact howell_lt_quarter k hk₁ hk₃ y eta (iteratedDeriv k f x) heta hetaSmall
    hsep (fun i ↦ f (y i)) hvalue happrox

end Interpolation

end

section

namespace Intervals

open Set

noncomputable def gridPoint (n k : ℕ) : ℝ := (k : ℝ) * π / n

noncomputable def gridCell (n k : ℕ) : Set ℝ :=
  Icc (gridPoint n k) (gridPoint n (k + 1))

def indexBlock (start length : ℕ) : Finset ℕ :=
  (Finset.range length).image (start + ·)

@[simp] theorem mem_indexBlock {start length i : ℕ} :
    i ∈ indexBlock start length ↔ start ≤ i ∧ i < start + length := by
  constructor
  · simp only [indexBlock, Finset.mem_image, Finset.mem_range]
    rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hsi, hi⟩
    simp only [indexBlock, Finset.mem_image, Finset.mem_range]
    exact ⟨i - start, by omega, by omega⟩

@[simp] theorem card_indexBlock (start length : ℕ) :
    (indexBlock start length).card = length := by
  rw [indexBlock, Finset.card_image_of_injective]
  · simp
  · exact fun _ _ h ↦ Nat.add_left_cancel h

theorem gridPoint_zero (n : ℕ) : gridPoint n 0 = 0 := by
  simp [gridPoint]

theorem gridPoint_add (n k l : ℕ) :
    gridPoint n (k + l) = gridPoint n k + gridPoint n l := by
  simp only [gridPoint, Nat.cast_add]
  ring

theorem gridPoint_succ (n k : ℕ) :
    gridPoint n (k + 1) = gridPoint n k + π / n := by
  rw [gridPoint_add]
  simp [gridPoint]

theorem gridPoint_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (gridPoint n) := by
  intro i j hij
  simp only [gridPoint]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi : 0 < π / (n : ℝ) := div_pos pi_pos hn'
  simpa [mul_div_assoc] using (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hpi)

theorem gridPoint_mono {n : ℕ} (hn : 0 < n) :
    Monotone (gridPoint n) := (gridPoint_strictMono hn).monotone

def negInterval (I : ℝ × ℝ) : ℝ × ℝ := (-I.2, -I.1)

noncomputable def piMinusInterval (I : ℝ × ℝ) : ℝ × ℝ :=
  (π - I.2, π - I.1)

noncomputable def piPlusInterval (I : ℝ × ℝ) : ℝ × ℝ :=
  (π + I.1, π + I.2)

@[simp] theorem mem_Icc_negInterval {a b x : ℝ} :
    x ∈ Icc a b ↔ -x ∈ Icc (negInterval (a, b)).1 (negInterval (a, b)).2 := by
  change (a ≤ x ∧ x ≤ b) ↔ (-b ≤ -x ∧ -x ≤ -a)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

@[simp] theorem mem_Icc_piMinusInterval {a b x : ℝ} :
    x ∈ Icc a b ↔
      π - x ∈ Icc (piMinusInterval (a, b)).1 (piMinusInterval (a, b)).2 := by
  change (a ≤ x ∧ x ≤ b) ↔
    (π - b ≤ π - x ∧ π - x ≤ π - a)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

@[simp] theorem mem_Icc_piPlusInterval {a b x : ℝ} :
    x ∈ Icc a b ↔
      π + x ∈ Icc (piPlusInterval (a, b)).1 (piPlusInterval (a, b)).2 := by
  simp [piPlusInterval]

def changeIndices (N : ℕ) (bad : ℕ → Prop) [DecidablePred bad] : Finset ℕ :=
  (Finset.range N).filter fun i ↦ i + 1 < N ∧ ¬ (bad i ↔ bad (i + 1))

def runStarts (N : ℕ) (bad : ℕ → Prop) [DecidablePred bad] : Finset ℕ :=
  (Finset.range N).filter fun i ↦ bad i ∧ (i = 0 ∨ ¬ bad (i - 1))

@[simp] theorem mem_changeIndices {N i : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] :
    i ∈ changeIndices N bad ↔ i + 1 < N ∧ ¬ (bad i ↔ bad (i + 1)) := by
  simp [changeIndices]
  omega

@[simp] theorem mem_runStarts {N i : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] :
    i ∈ runStarts N bad ↔
      i < N ∧ bad i ∧ (i = 0 ∨ ¬ bad (i - 1)) := by
  simp [runStarts]

def IsMaximalBadRun (N : ℕ) (bad : ℕ → Prop) (a b : ℕ) : Prop :=
  a ≤ b ∧ b < N ∧
    (∀ i ∈ Finset.range N, a ≤ i → i ≤ b → bad i) ∧
    (a = 0 ∨ ¬ bad (a - 1)) ∧
    (b + 1 = N ∨ ¬ bad (b + 1))

instance instDecidableIsMaximalBadRun (N : ℕ) (bad : ℕ → Prop)
    [DecidablePred bad] (a b : ℕ) : Decidable (IsMaximalBadRun N bad a b) := by
  unfold IsMaximalBadRun
  infer_instance

def maximalBadRuns (N : ℕ) (bad : ℕ → Prop) [DecidablePred bad] :
    Finset (ℕ × ℕ) :=
  ((Finset.range N).product (Finset.range N)).filter fun I ↦
    IsMaximalBadRun N bad I.1 I.2

theorem IsMaximalBadRun.eq_of_start_eq {N a b c d : ℕ} {bad : ℕ → Prop}
    (h₁ : IsMaximalBadRun N bad a b) (h₂ : IsMaximalBadRun N bad c d)
    (hac : a = c) : (a, b) = (c, d) := by
  subst c
  congr 1
  apply le_antisymm
  · by_contra hnot
    have hdb : d < b := Nat.lt_of_not_ge hnot
    have hbad : bad (d + 1) :=
      h₁.2.2.1 (d + 1) (Finset.mem_range.2 (lt_of_le_of_lt hdb h₁.2.1))
        (Nat.le_succ_of_le h₂.1) hdb
    rcases h₂.2.2.2.2 with heq | hnbad
    · have hNb : N ≤ b := by omega
      exact (Nat.not_le_of_gt h₁.2.1) hNb
    · exact hnbad hbad
  · by_contra hnot
    have hbd : b < d := Nat.lt_of_not_ge hnot
    have hbad : bad (b + 1) :=
      h₂.2.2.1 (b + 1) (Finset.mem_range.2 (lt_of_le_of_lt hbd h₂.2.1))
        (Nat.le_succ_of_le h₁.1) hbd
    rcases h₁.2.2.2.2 with heq | hnbad
    · have hNd : N ≤ d := by omega
      exact (Nat.not_le_of_gt h₂.2.1) hNd
    · exact hnbad hbad

@[simp] theorem mem_maximalBadRuns {N a b : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] :
    (a, b) ∈ maximalBadRuns N bad ↔ IsMaximalBadRun N bad a b := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (h.1.trans_lt h.2.1), Finset.mem_range.mpr h.2.1⟩, h⟩

theorem exists_runStart_le {N i : ℕ} {bad : ℕ → Prop} [DecidablePred bad]
    (hiN : i < N) (hi : bad i) :
    ∃ a, a ≤ i ∧ a ∈ runStarts N bad ∧
      ∀ j, a ≤ j → j ≤ i → bad j := by
  induction i with
  | zero =>
      refine ⟨0, le_rfl, ?_, ?_⟩
      · rw [mem_runStarts]
        exact ⟨hiN, hi, Or.inl rfl⟩
      · intro j hj₀ hj₁
        have : j = 0 := by omega
        simpa [this] using hi
  | succ i ih =>
      by_cases hprev : bad i
      · obtain ⟨a, hai, hastart, harun⟩ := ih (by omega) hprev
        refine ⟨a, by omega, hastart, ?_⟩
        intro j haj hji
        by_cases hj : j = i + 1
        · simpa [hj] using hi
        · exact harun j haj (by omega)
      · refine ⟨i + 1, le_rfl, ?_, ?_⟩
        · rw [mem_runStarts]
          refine ⟨hiN, hi, Or.inr ?_⟩
          change ¬ bad i
          exact hprev
        · intro j hj₀ hj₁
          have : j = i + 1 := by omega
          simpa [this] using hi

theorem exists_maximalBadRun_containing {N i : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] (hiN : i < N) (hi : bad i) :
    ∃ a b, IsMaximalBadRun N bad a b ∧ a ≤ i ∧ i ≤ b := by
  obtain ⟨a, hai, hastart, harun⟩ := exists_runStart_le hiN hi
  let P : ℕ → Prop := fun b ↦
    b < N ∧ ∀ j ∈ Finset.range N, a ≤ j → j ≤ b → bad j
  let _ : DecidablePred P := fun _ ↦ inferInstance
  have hi_bound : i ≤ N - 1 := by omega
  have hPi : P i := by
    refine ⟨hiN, ?_⟩
    intro j hjN haj hji
    exact harun j haj hji
  let b := Nat.findGreatest P (N - 1)
  have hib : i ≤ b := by
    exact Nat.le_findGreatest hi_bound hPi
  have hPb : P b := by
    exact Nat.findGreatest_spec hi_bound hPi
  have hright : b + 1 = N ∨ ¬ bad (b + 1) := by
    by_cases heq : b + 1 = N
    · exact Or.inl heq
    · right
      intro hbad
      have hsuccN : b + 1 < N := by omega
      have hsuccBound : b + 1 ≤ N - 1 := by omega
      have hPsucc : P (b + 1) := by
        refine ⟨hsuccN, ?_⟩
        intro j hjN haj hjb
        by_cases hj : j = b + 1
        · simpa [hj] using hbad
        · exact hPb.2 j hjN haj (by omega)
      exact (Nat.findGreatest_is_greatest (P := P) (n := N - 1)
        (k := b + 1) (Nat.lt_succ_self b) hsuccBound) hPsucc
  refine ⟨a, b, ?_, hai, hib⟩
  refine ⟨hai.trans hib, hPb.1, hPb.2, ?_, hright⟩
  exact (mem_runStarts.mp hastart).2.2

theorem exists_mem_maximalBadRuns_containing {N i : ℕ} {bad : ℕ → Prop}
    [DecidablePred bad] (hiN : i < N) (hi : bad i) :
    ∃ I ∈ maximalBadRuns N bad, I.1 ≤ i ∧ i ≤ I.2 := by
  obtain ⟨a, b, hab, hai, hib⟩ := exists_maximalBadRun_containing hiN hi
  exact ⟨(a, b), mem_maximalBadRuns.mpr hab, hai, hib⟩

theorem exists_level_between {f : ℝ → ℝ} (hf : Continuous f)
    {x y level : ℝ} (hxy : x ≤ y)
    (hcross : (f x < level ∧ level ≤ f y) ∨
      (f y < level ∧ level ≤ f x)) :
    ∃ u ∈ Icc x y, f u = level := by
  rcases hcross with h | h
  · rcases intermediate_value_Icc hxy hf.continuousOn ⟨h.1.le, h.2⟩ with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rcases intermediate_value_Icc' hxy hf.continuousOn ⟨h.1.le, h.2⟩ with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

theorem exists_abs_level_between {f : ℝ → ℝ} (hf : Continuous f)
    {x y level : ℝ} (hxy : x ≤ y)
    (hcross : (|f x| < level ∧ level ≤ |f y|) ∨
      (|f y| < level ∧ level ≤ |f x|)) :
    ∃ u ∈ Icc x y, |f u| = level :=
  exists_level_between hf.abs hxy hcross

end Intervals

end

open Intervals


section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace GaussianWalk

noncomputable def rademacherMeasure : Measure ℝ :=
  bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩

noncomputable instance instIsProbabilityMeasureRademacher :
    IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure
  infer_instance

theorem integral_id_rademacherMeasure :
    ∫ x, x ∂rademacherMeasure = 0 := by
  rw [rademacherMeasure, integral_bernoulliMeasure]
  norm_num

theorem ae_mem_Icc_rademacherMeasure :
    ∀ᵐ x ∂rademacherMeasure, x ∈ Icc (-1 : ℝ) 1 := by
  rw [rademacherMeasure, bernoulliMeasure_def]
  simp only [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff measurableSet_Icc).2 (by norm_num)
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff measurableSet_Icc).2 (by norm_num)

theorem hasSubgaussianMGF_id_rademacherMeasure :
    HasSubgaussianMGF id 1 rademacherMeasure := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := rademacherMeasure) (X := id) measurable_id.aemeasurable
    ae_mem_Icc_rademacherMeasure integral_id_rademacherMeasure
  have hc : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2) = (1 : ℝ≥0) := by
    norm_num
  rw [hc] at h
  exact h

theorem ae_abs_eq_one_rademacherMeasure :
    ∀ᵐ x ∂rademacherMeasure, |x| = 1 := by
  have hmeas : MeasurableSet {x : ℝ | |x| = 1} :=
    measurable_abs (measurableSet_singleton 1)
  rw [rademacherMeasure, bernoulliMeasure_def]
  simp only [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff hmeas).2 (by norm_num)
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff hmeas).2 (by norm_num)

noncomputable def rademacherLaw (iota : Type*) [Fintype iota] :
    Measure (iota → ℝ) :=
  Measure.pi fun _ : iota ↦ rademacherMeasure

noncomputable instance instIsProbabilityMeasureRademacherProduct
    (iota : Type*) [Fintype iota] :
    IsProbabilityMeasure (rademacherLaw iota) := by
  unfold rademacherLaw
  infer_instance

theorem iIndepFun_rademacherLaw
    (iota : Type*) [Fintype iota] :
    iIndepFun (fun i : iota ↦ fun ω : iota → ℝ ↦ ω i)
      (rademacherLaw iota) := by
  unfold rademacherLaw
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

theorem ae_forall_abs_eq_one_rademacherLaw
    (iota : Type*) [Fintype iota] :
    ∀ᵐ ω ∂rademacherLaw iota, ∀ i, |ω i| = 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (μ := fun _ : iota ↦ rademacherMeasure) i)
    |>.quasiMeasurePreserving.tendsto_ae ae_abs_eq_one_rademacherMeasure

theorem hasSubgaussianMGF_rademacherCoord
    (iota : Type*) [Fintype iota] (i : iota) :
    HasSubgaussianMGF (fun ω : iota → ℝ ↦ ω i) 1
      (rademacherLaw iota) := by
  refine HasSubgaussianMGF.of_map (μ := rademacherLaw iota) (X := id)
    (Y := fun ω : iota → ℝ ↦ ω i)
    (measurable_pi_apply i).aemeasurable ?_
  have hmap : (rademacherLaw iota).map (fun ω : iota → ℝ ↦ ω i) =
      rademacherMeasure := by
    unfold rademacherLaw
    exact (measurePreserving_eval (μ := fun _ : iota ↦ rademacherMeasure) i).map_eq
  rw [hmap]
  exact hasSubgaussianMGF_id_rademacherMeasure

theorem iIndepFun_weightedRademacher
    (iota : Type*) [Fintype iota] (a : iota → ℝ) :
    iIndepFun (fun i : iota ↦ fun ω : iota → ℝ ↦ a i * ω i)
      (rademacherLaw iota) := by
  have h := (iIndepFun_rademacherLaw iota).comp
    (fun i x ↦ a i * x) (fun i ↦ measurable_const.mul measurable_id)
  simpa [Function.comp_def] using h

theorem hasSubgaussianMGF_weightedRademacherSum
    (iota : Type*) [Fintype iota] (a : iota → ℝ) :
    HasSubgaussianMGF
      (fun ω : iota → ℝ ↦ ∑ i, a i * ω i)
      (∑ i, ⟨a i ^ 2, sq_nonneg (a i)⟩)
      (rademacherLaw iota) := by
  apply HasSubgaussianMGF.sum_of_iIndepFun
    (iIndepFun_weightedRademacher iota a) (s := Finset.univ)
  intro i hi
  have h := (hasSubgaussianMGF_rademacherCoord iota i).const_mul (a i)
  have hc : (⟨a i ^ 2, sq_nonneg (a i)⟩ : ℝ≥0) * 1 =
      ⟨a i ^ 2, sq_nonneg (a i)⟩ := mul_one _
  exact hc ▸ h

def partialSum {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, Y i ω

@[simp]
theorem partialSum_zero {Ω : Type*} (Y : ℕ → Ω → ℝ) :
    partialSum Y 0 = 0 := by
  funext ω
  simp [partialSum]

end GaussianWalk

end

open GaussianWalk


section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Martingale

structure HasConditionalGaussianMGF
    {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [StandardBorelSpace Ω]
    (X : Ω → ℝ) (variance : Ω → ℝ≥0)
    (mu : Measure Ω := by volume_tac) [IsFiniteMeasure mu] : Prop where
  integrable_exp_mul :
    ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) mu
  mgf_eq :
    ∀ᵐ ω ∂(mu.trim hm), ∀ t : ℝ,
      mgf X (condExpKernel mu m ω) t =
        exp (variance ω * t ^ 2 / 2)

def partialSum {Ω : Type*} (increment : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, increment i ω

@[simp]
theorem partialSum_zero {Ω : Type*} (increment : ℕ → Ω → ℝ) :
    partialSum increment 0 = 0 := by
  funext ω
  simp [partialSum]

end Martingale

end

section

namespace ProjectionWalk


noncomputable section

variable {I K : Type*} [Fintype I]

abbrev WalkSpace (I : Type*) [Fintype I] := EuclideanSpace ℝ I

def constraintSpan (w : K → WalkSpace I) : Submodule ℝ (WalkSpace I) :=
  Submodule.span ℝ (Set.range w)

def incrementSubspace (w : K → WalkSpace I) : Submodule ℝ (WalkSpace I) :=
  (constraintSpan w)ᗮ

theorem normal_mem_constraintSpan (w : K → WalkSpace I) (k : K) :
    w k ∈ constraintSpan w :=
  Submodule.subset_span (Set.mem_range_self k)

theorem mem_incrementSubspace_iff (w : K → WalkSpace I) (x : WalkSpace I) :
    x ∈ incrementSubspace w ↔ ∀ k, inner ℝ (w k) x = 0 := by
  constructor
  · intro hx k
    exact (Submodule.mem_orthogonal (constraintSpan w) x).1 hx
      (w k) (normal_mem_constraintSpan w k)
  · intro hx
    rw [incrementSubspace, Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        exact hx k
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul a y _ hy => rw [inner_smul_left, hy, mul_zero]

variable [Fintype K]

theorem finrank_constraintSpan_le_card (w : K → WalkSpace I) :
    Module.finrank ℝ (constraintSpan w) ≤ Fintype.card K :=
  finrank_range_le_card w

omit [Fintype K] in

theorem finrank_constraintSpan_add_incrementSubspace (w : K → WalkSpace I) :
    Module.finrank ℝ (constraintSpan w) +
      Module.finrank ℝ (incrementSubspace w) = Fintype.card I := by
  calc
    Module.finrank ℝ (constraintSpan w) +
        Module.finrank ℝ (incrementSubspace w) =
        Module.finrank ℝ (WalkSpace I) := by
      exact Submodule.finrank_add_finrank_orthogonal (constraintSpan w)
    _ = Fintype.card I := finrank_euclideanSpace

theorem card_sub_card_le_finrank_incrementSubspace (w : K → WalkSpace I) :
    Fintype.card I - Fintype.card K ≤
      Module.finrank ℝ (incrementSubspace w) := by
  have hrank := finrank_constraintSpan_le_card w
  have hsum := finrank_constraintSpan_add_incrementSubspace w
  omega

variable {J : Type*} [DecidableEq I]

def coordinateNormal (i : I) : WalkSpace I :=
  EuclideanSpace.single i 1

@[simp]
theorem inner_coordinateNormal (i : I) (x : WalkSpace I) :
    inner ℝ (coordinateNormal i) x = x i := by
  rw [coordinateNormal, EuclideanSpace.inner_single_left]
  norm_num

def tightNormalFamily (v : J → WalkSpace I) (coordinates : Finset I)
    (discrepancies : Finset J) :
    Sum coordinates discrepancies → WalkSpace I
  | Sum.inl i => coordinateNormal i.1
  | Sum.inr j => v j.1

def tightIncrementSubspace (v : J → WalkSpace I) (coordinates : Finset I)
    (discrepancies : Finset J) : Submodule ℝ (WalkSpace I) :=
  incrementSubspace (tightNormalFamily v coordinates discrepancies)

theorem mem_tightIncrementSubspace_iff
    (v : J → WalkSpace I) (coordinates : Finset I)
    (discrepancies : Finset J) (x : WalkSpace I) :
    x ∈ tightIncrementSubspace v coordinates discrepancies ↔
      (∀ i ∈ coordinates, x i = 0) ∧
      (∀ j ∈ discrepancies, inner ℝ (v j) x = 0) := by
  rw [tightIncrementSubspace, mem_incrementSubspace_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [tightNormalFamily, inner_coordinateNormal] using
        h (Sum.inl ⟨i, hi⟩)
    · intro j hj
      simpa [tightNormalFamily] using h (Sum.inr ⟨j, hj⟩)
  · rintro ⟨hcoord, hdisc⟩ k
    cases k with
    | inl i =>
        simpa [tightNormalFamily, inner_coordinateNormal] using hcoord i.1 i.2
    | inr j =>
        simpa [tightNormalFamily] using hdisc j.1 j.2

theorem card_sub_tight_card_le_finrank
    (v : J → WalkSpace I) (coordinates : Finset I)
    (discrepancies : Finset J) :
    Fintype.card I - (coordinates.card + discrepancies.card) ≤
      Module.finrank ℝ (tightIncrementSubspace v coordinates discrepancies) := by
  have h := card_sub_card_le_finrank_incrementSubspace
    (tightNormalFamily v coordinates discrepancies)
  rw [card_sum, card_coe, card_coe] at h
  exact h

end

end ProjectionWalk

end

open ProjectionWalk


section


noncomputable section

namespace Discrepancy

variable {I J : Type*} [Fintype I] [Fintype J]

def dot (x v : I → ℝ) : ℝ := ∑ i, x i * v i

theorem dot_sub_left (x y v : I → ℝ) :
    dot (x - y) v = dot x v - dot y v := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

def InCube (x : I → ℝ) : Prop := ∀ i, |x i| ≤ 1

def IsSign (x : I → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

def l2Norm (v : I → ℝ) : ℝ := sqrt (∑ i, (v i) ^ 2)

def toWalkSpace (x : I → ℝ) : WalkSpace I :=
  WithLp.toLp 2 x

@[simp] theorem toWalkSpace_apply (x : I → ℝ) (i : I) :
    toWalkSpace x i = x i := rfl

theorem norm_toWalkSpace (v : I → ℝ) : ‖toWalkSpace v‖ = l2Norm v := by
  rw [EuclideanSpace.norm_eq]
  simp only [toWalkSpace_apply, norm_eq_abs, sq_abs, l2Norm]

theorem l2Norm_eq_zero_iff (v : I → ℝ) : l2Norm v = 0 ↔ v = 0 := by
  rw [← norm_toWalkSpace, norm_eq_zero]
  constructor
  · intro h
    funext i
    have hi := congrArg (fun x : WalkSpace I ↦ x i) h
    simpa [toWalkSpace] using hi
  · rintro rfl
    rfl

theorem dot_eq_zero_of_l2Norm_eq_zero (x v : I → ℝ)
    (hv : l2Norm v = 0) : dot x v = 0 := by
  rw [(l2Norm_eq_zero_iff v).mp hv]
  simp [dot]

def fixedCoordinates [DecidableEq I] (x : I → ℝ) : Finset I :=
  Finset.univ.filter fun i ↦ |x i| = 1

def dotOn (F : Finset I) (x v : I → ℝ) : ℝ :=
  ∑ i ∈ F, x i * v i

def restrict (F : Finset I) (x : I → ℝ) : F → ℝ := fun i ↦ x i

def restrictOutside [DecidableEq I] (F : Finset I) (x : I → ℝ) :
    ↥(Fᶜ : Finset I) → ℝ := fun i ↦ x i

def glue [DecidableEq I] (F : Finset I) (xF : F → ℝ)
    (xOutside : ↥(Fᶜ : Finset I) → ℝ) : I → ℝ :=
  fun i ↦ if hi : i ∈ F then xF ⟨i, hi⟩ else xOutside ⟨i, by simp [hi]⟩

section Glue

variable [DecidableEq I] (F : Finset I)

@[simp] theorem glue_apply_mem (xF : F → ℝ)
    (xOutside : ↥(Fᶜ : Finset I) → ℝ) {i : I} (hi : i ∈ F) :
    glue F xF xOutside i = xF ⟨i, hi⟩ := by
  simp [glue, hi]

@[simp] theorem glue_apply_not_mem (xF : F → ℝ)
    (xOutside : ↥(Fᶜ : Finset I) → ℝ) {i : I} (hi : i ∉ F) :
    glue F xF xOutside i = xOutside ⟨i, by simp [hi]⟩ := by
  simp [glue, hi]

@[simp] theorem restrict_glue (xF : F → ℝ)
    (xOutside : ↥(Fᶜ : Finset I) → ℝ) :
    restrict F (glue F xF xOutside) = xF := by
  funext i
  simp [restrict]

@[simp] theorem restrictOutside_glue (xF : F → ℝ)
    (xOutside : ↥(Fᶜ : Finset I) → ℝ) :
    restrictOutside F (glue F xF xOutside) = xOutside := by
  funext i
  have hi : (i : I) ∉ F := Finset.mem_compl.mp i.property
  change glue F xF xOutside i = xOutside i
  rw [glue_apply_not_mem F xF xOutside hi]

@[simp] theorem glue_restrict (x : I → ℝ) :
    glue F (restrict F x) (restrictOutside F x) = x := by
  funext i
  by_cases hi : i ∈ F <;> simp [glue, restrict, restrictOutside, hi]

theorem isSign_glue {xF : F → ℝ} {xOutside : ↥(Fᶜ : Finset I) → ℝ}
    (hF : IsSign xF) (hOutside : IsSign xOutside) :
    IsSign (glue F xF xOutside) := by
  intro i
  by_cases hi : i ∈ F
  · simpa [glue, hi] using hF ⟨i, hi⟩
  · simpa [glue, hi] using hOutside ⟨i, Finset.mem_compl.mpr hi⟩

end Glue

section RestrictedDot

variable [DecidableEq I]

theorem dot_eq_dotOn_add_dotOn_compl (F : Finset I) (x v : I → ℝ) :
    dot x v = dotOn F x v + dotOn Fᶜ x v := by
  simpa only [dot, dotOn] using
    (F.sum_add_sum_compl (fun i ↦ x i * v i)).symm

theorem dot_glue (F : Finset I) (xF : F → ℝ)
    (xOutside : ↥(Fᶜ : Finset I) → ℝ) (v : I → ℝ) :
    dot (glue F xF xOutside) v =
      dot xF (restrict F v) + dot xOutside (restrictOutside F v) := by
  rw [dot_eq_dotOn_add_dotOn_compl F]
  congr 1
  · rw [dotOn, dot, ← sum_attach]
    simp [glue, restrict]
  · rw [dotOn, dot, ← sum_attach]
    apply sum_congr rfl
    intro i _
    have hi : (i : I) ∉ F := Finset.mem_compl.mp i.property
    simp [glue, restrictOutside, hi]

theorem dot_restrict_add_outside (F : Finset I) (x v : I → ℝ) :
    dot x v = dot (restrict F x) (restrict F v) +
      dot (restrictOutside F x) (restrictOutside F v) := by
  simpa using dot_glue F (restrict F x) (restrictOutside F x) v

end RestrictedDot

def HasPartialColoring [DecidableEq I]
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) : Prop :=
  ∃ x : I → ℝ,
    InCube x ∧
      Fintype.card I ≤ 2 * (fixedCoordinates x).card ∧
      ∀ j, |dot (x - x₀) (v j)| ≤ c j * l2Norm (v j)

def PartialColoringPrinciple (I J : Type*)
    [Fintype I] [Fintype J] [DecidableEq I] : Prop :=
  ∀ (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ),
    InCube x₀ →
      (∀ j, 0 ≤ c j) →
      (∑ j, Real.exp (-(c j) ^ 2 / 16)) ≤ (Fintype.card I : ℝ) / 16 →
      HasPartialColoring v x₀ c

def HasFullColoring
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ) : Prop :=
  ∃ x : I → ℝ, IsSign x ∧
    ∀ j,
      |dot (x - x₀) (v j)| ≤
        (c j + 30) * sqrt (Fintype.card I) * ‖v j‖

def partialParameter (c : J → ℝ) : J → ℝ := fun j ↦ 2 * c j / 7

theorem partialParameter_nonneg {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ∀ j, 0 ≤ partialParameter c j := by
  intro j
  simp only [partialParameter]
  exact div_nonneg (mul_nonneg (by norm_num) (hc j)) (by norm_num)

theorem partialParameter_exponent (c : J → ℝ) (j : J) :
    -((partialParameter c j) ^ 2) / 16 = -(c j) ^ 2 / 196 := by
  simp only [partialParameter]
  ring

theorem partialParameter_budget {c : J → ℝ}
    (hbudget : (∑ j, Real.exp (-(c j) ^ 2 / 196)) ≤
      (Fintype.card I : ℝ) / 16) :
    (∑ j, Real.exp (-((partialParameter c j) ^ 2) / 16)) ≤
      (Fintype.card I : ℝ) / 16 := by
  simpa only [partialParameter_exponent] using hbudget

theorem partialColoring_step [DecidableEq I]
    (hLM : PartialColoringPrinciple I J)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (hx₀ : InCube x₀) (hc : ∀ j, 0 ≤ c j)
    (hbudget : (∑ j, Real.exp (-(c j) ^ 2 / 196)) ≤
      (Fintype.card I : ℝ) / 16) :
    HasPartialColoring v x₀ (partialParameter c) := by
  exact hLM v x₀ (partialParameter c) hx₀
    (partialParameter_nonneg hc) (partialParameter_budget hbudget)

theorem induction_constant_inequality (d : ℕ) (c : ℝ)
    (hd : 900 < d) (hc : 0 ≤ c) :
    2 * c / 7 * sqrt d +
        (sqrt (c ^ 2 + 196 * log ((d : ℝ) / (d / 2 : ℕ))) + 30) *
          sqrt (d / 2 : ℕ) ≤
      (c + 30) * sqrt d := by
  have he_pos_nat : 0 < d / 2 := by omega
  have he_ge_nat : 450 ≤ d / 2 := by omega
  have hd_le_nat : d ≤ 2 * (d / 2) + 1 := by omega
  have he_pos : 0 < ((d / 2 : ℕ) : ℝ) := by exact_mod_cast he_pos_nat
  have he_ge : (450 : ℝ) ≤ (d / 2 : ℕ) := by exact_mod_cast he_ge_nat
  have hd_le : (d : ℝ) ≤ 2 * (d / 2 : ℕ) + 1 := by exact_mod_cast hd_le_nat
  have hd_pos_nat : 0 < d := by omega
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hratio_pos : 0 < (d : ℝ) / (d / 2 : ℕ) := div_pos hd_pos he_pos
  have hratio_le : (d : ℝ) / (d / 2 : ℕ) ≤ (901 : ℝ) / 450 := by
    rw [div_le_iff₀ he_pos]
    nlinarith
  have hlog_aux : log ((901 : ℝ) / 450) ≤ log 2 + 1 / 900 := by
    rw [show (901 : ℝ) / 450 = 2 * (901 / 900) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    gcongr
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 901 / 900 by norm_num)
    norm_num at h ⊢
    exact h
  have hlog : log ((d : ℝ) / (d / 2 : ℕ)) ≤ (36 : ℝ) / 49 := by
    calc
      log ((d : ℝ) / (d / 2 : ℕ))
          ≤ log ((901 : ℝ) / 450) := Real.log_le_log hratio_pos hratio_le
      _ ≤ log 2 + 1 / 900 := hlog_aux
      _ ≤ (36 : ℝ) / 49 := by
        have h := log_two_lt_d9.le
        norm_num at h ⊢
        linarith
  have ha :
      sqrt (c ^ 2 + 196 * log ((d : ℝ) / (d / 2 : ℕ))) ≤ c + 12 := by
    rw [sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have he_le_nat : 2 * (d / 2) ≤ d := by omega
  have he_le : 2 * ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast he_le_nat
  have hsqrt : sqrt (d / 2 : ℕ) ≤ (71 : ℝ) / 100 * sqrt d := by
    rw [sqrt_le_iff]
    constructor
    · positivity
    · have hsqd := sq_sqrt hd_pos.le
      nlinarith
  calc
    2 * c / 7 * sqrt d +
          (sqrt (c ^ 2 + 196 * log ((d : ℝ) / (d / 2 : ℕ))) + 30) *
            sqrt (d / 2 : ℕ)
        ≤ 2 * c / 7 * sqrt d + (c + 42) * sqrt (d / 2 : ℕ) := by
          exact add_le_add_right
            (mul_le_mul_of_nonneg_right (by linarith [ha]) (sqrt_nonneg _)) _
    _ ≤ 2 * c / 7 * sqrt d +
          (c + 42) * ((71 : ℝ) / 100 * sqrt d) := by
          exact add_le_add_right (mul_le_mul_of_nonneg_left hsqrt (by linarith)) _
    _ = (2 * c / 7 + (c + 42) * ((71 : ℝ) / 100)) * sqrt d := by ring
    _ ≤ (c + 30) * sqrt d := by
          apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
          nlinarith

@[simp] theorem dot_zero_left (v : I → ℝ) : dot 0 v = 0 := by
  simp [dot]

@[simp] theorem dot_zero_right (x : I → ℝ) : dot x 0 = 0 := by
  simp [dot]

theorem abs_dot_le_sum_abs_mul (x v : I → ℝ) :
    |dot x v| ≤ ∑ i, |x i| * |v i| := by
  rw [dot]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun i _ ↦ by rw [abs_mul]

theorem abs_dot_le_card_mul_norm_of_abs_le
    {x v : I → ℝ} {a : ℝ} (ha : 0 ≤ a) (hx : ∀ i, |x i| ≤ a) :
    |dot x v| ≤ Fintype.card I * a * ‖v‖ := by
  calc
    |dot x v| ≤ ∑ i, |x i| * |v i| := abs_dot_le_sum_abs_mul x v
    _ ≤ ∑ _i : I, a * ‖v‖ := by
      refine sum_le_sum fun i _ ↦ mul_le_mul (hx i) (norm_le_pi_norm v i)
        (abs_nonneg _) ha
    _ = Fintype.card I * a * ‖v‖ := by simp [mul_assoc]

theorem sum_sq_le_card_mul_norm_sq (v : I → ℝ) :
    (∑ i, (v i) ^ 2) ≤ Fintype.card I * ‖v‖ ^ 2 := by
  calc
    (∑ i, (v i) ^ 2) ≤ ∑ _i : I, ‖v‖ ^ 2 := by
      refine sum_le_sum fun i _ ↦ ?_
      have hvi : |v i| ≤ ‖v‖ := by
        simpa only [norm_eq_abs] using norm_le_pi_norm v i
      rw [← sq_abs]
      nlinarith [abs_nonneg (v i), norm_nonneg v,
        mul_nonneg (sub_nonneg.mpr hvi) (add_nonneg (norm_nonneg v) (abs_nonneg (v i)))]
    _ = Fintype.card I * ‖v‖ ^ 2 := by simp

theorem l2Norm_le_sqrt_card_mul_norm (v : I → ℝ) :
    l2Norm v ≤ sqrt (Fintype.card I) * ‖v‖ := by
  have hsum_nonneg : 0 ≤ ∑ i, (v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
  have hnorm_nonneg : 0 ≤ ‖v‖ := norm_nonneg _
  rw [l2Norm, ← sqrt_sq hnorm_nonneg, ← sqrt_mul hcard_nonneg]
  exact sqrt_le_sqrt (sum_sq_le_card_mul_norm_sq v)

def nearestSign (x : I → ℝ) : I → ℝ :=
  fun i ↦ if 0 ≤ x i then 1 else -1

theorem nearestSign_isSign (x : I → ℝ) : IsSign (nearestSign x) := by
  intro i
  simp only [nearestSign]
  split_ifs <;> simp

theorem abs_nearestSign_sub_le_one {x : I → ℝ} (hx : InCube x) (i : I) :
    |nearestSign x i - x i| ≤ 1 := by
  have hxi := hx i
  simp only [abs_le] at hxi
  simp only [nearestSign]
  split_ifs with h
  · rw [abs_of_nonneg]
    · linarith
    · linarith
  · rw [abs_of_nonpos]
    · linarith
    · linarith

theorem nearestSign_dot_sub_le_card_mul_norm
    {x : I → ℝ} (hx : InCube x) (v : I → ℝ) :
    |dot (nearestSign x - x) v| ≤ Fintype.card I * ‖v‖ := by
  change |dot (fun i ↦ nearestSign x i - x i) v| ≤ Fintype.card I * ‖v‖
  simpa using abs_dot_le_card_mul_norm_of_abs_le (v := v) (a := 1)
    (by norm_num) (abs_nearestSign_sub_le_one hx)

theorem card_le_900_le_thirty_mul_sqrt_card
    (hcard : Fintype.card I ≤ 900) :
    (Fintype.card I : ℝ) ≤ 30 * sqrt (Fintype.card I) := by
  have h0 : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
  have hsqrt : sqrt (Fintype.card I) ≤ 30 := by
    rw [sqrt_le_iff]
    constructor
    · norm_num
    · norm_num
      exact_mod_cast hcard
  nlinarith [sq_sqrt h0, sqrt_nonneg (Fintype.card I)]

theorem hasFullColoring_of_card_le_900
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (hx₀ : InCube x₀) (hc : ∀ j, 0 ≤ c j)
    (hcard : Fintype.card I ≤ 900) :
    HasFullColoring v x₀ c := by
  refine ⟨nearestSign x₀, nearestSign_isSign x₀, ?_⟩
  intro j
  have hround := nearestSign_dot_sub_le_card_mul_norm hx₀ (v j)
  have hdim := card_le_900_le_thirty_mul_sqrt_card (I := I) hcard
  calc
    |dot (nearestSign x₀ - x₀) (v j)|
        ≤ Fintype.card I * ‖v j‖ := hround
    _ ≤ 30 * sqrt (Fintype.card I) * ‖v j‖ := by
      exact mul_le_mul_of_nonneg_right hdim (norm_nonneg _)
    _ ≤ (c j + 30) * sqrt (Fintype.card I) * ‖v j‖ := by
      gcongr
      linarith [hc j]

end Discrepancy

end
end

open Discrepancy


section


noncomputable section

namespace Discrepancy

universe uI uJ

variable {I : Type uI} {J : Type uJ} [Fintype I] [Fintype J]

def nextParameter (d : ℕ) (c : J → ℝ) : J → ℝ :=
  fun j ↦ sqrt (c j ^ 2 + 196 * log ((d : ℝ) / (d / 2 : ℕ)))

omit [Fintype J] in
theorem nextParameter_nonneg (d : ℕ) (c : J → ℝ) :
    ∀ j, 0 ≤ nextParameter d c j := fun _ ↦ sqrt_nonneg _

theorem half_pos {d : ℕ} (hd : 900 < d) : 0 < d / 2 := by omega

theorem half_lt {d : ℕ} (hd : 900 < d) : d / 2 < d := by omega

theorem half_ratio_one_le {d : ℕ} (hd : 900 < d) :
    (1 : ℝ) ≤ (d : ℝ) / (d / 2 : ℕ) := by
  have hq : 0 < ((d / 2 : ℕ) : ℝ) := by exact_mod_cast half_pos hd
  rw [le_div_iff₀ hq]
  norm_num
  exact_mod_cast (show d / 2 ≤ d by omega)

omit [Fintype J] in
theorem nextParameter_sq {d : ℕ} (hd : 900 < d) (c : J → ℝ) (j : J) :
    nextParameter d c j ^ 2 =
      c j ^ 2 + 196 * log ((d : ℝ) / (d / 2 : ℕ)) := by
  rw [nextParameter, sq_sqrt]
  have hlog : 0 ≤ log ((d : ℝ) / (d / 2 : ℕ)) :=
    log_nonneg (half_ratio_one_le hd)
  positivity

omit [Fintype J] in
theorem nextParameter_exp_identity {d : ℕ} (hd : 900 < d)
    (c : J → ℝ) (j : J) :
    Real.exp (-(nextParameter d c j) ^ 2 / 196) =
      Real.exp (-(c j) ^ 2 / 196) * ((d / 2 : ℕ) : ℝ) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hqR : (0 : ℝ) < (d / 2 : ℕ) := by exact_mod_cast half_pos hd
  rw [nextParameter_sq hd]
  rw [show -(c j ^ 2 + 196 * log ((d : ℝ) / (d / 2 : ℕ))) / 196 =
      -(c j) ^ 2 / 196 - log ((d : ℝ) / (d / 2 : ℕ)) by ring]
  rw [Real.exp_sub, exp_log (div_pos hdR hqR)]
  field_simp

theorem nextParameter_budget {d : ℕ} (hd : 900 < d) (c : J → ℝ)
    (hbudget : (∑ j, Real.exp (-(c j) ^ 2 / 196)) ≤ (d : ℝ) / 16) :
    (∑ j, Real.exp (-(nextParameter d c j) ^ 2 / 196)) ≤
      ((d / 2 : ℕ) : ℝ) / 16 := by
  simp_rw [nextParameter_exp_identity hd]
  simp_rw [mul_div_assoc]
  rw [← Finset.sum_mul]
  have hfactor : 0 ≤ (((d / 2 : ℕ) : ℝ) / d) := by positivity
  calc
    (∑ j, Real.exp (-(c j) ^ 2 / 196)) * (((d / 2 : ℕ) : ℝ) / d)
        ≤ ((d : ℝ) / 16) * (((d / 2 : ℕ) : ℝ) / d) := by
          exact mul_le_mul_of_nonneg_right hbudget hfactor
    _ = ((d / 2 : ℕ) : ℝ) / 16 := by
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      field_simp

def padVector [DecidableEq I] (F : Finset I) (q : ℕ) (v : I → ℝ) :
    Sum ↥(Fᶜ : Finset I) (Fin (q - Fᶜ.card)) → ℝ
  | Sum.inl i => v i
  | Sum.inr _ => 0

def padPoint [DecidableEq I] (F : Finset I) (q : ℕ) (x : I → ℝ) :
    Sum ↥(Fᶜ : Finset I) (Fin (q - Fᶜ.card)) → ℝ
  | Sum.inl i => x i
  | Sum.inr _ => 0

theorem inCube_padPoint [DecidableEq I] (F : Finset I) (q : ℕ)
    {x : I → ℝ} (hx : InCube x) : InCube (padPoint F q x) := by
  intro i
  cases i with
  | inl i => simpa [padPoint] using hx i
  | inr i => simp [padPoint]

theorem norm_padVector_le [DecidableEq I] (F : Finset I) (q : ℕ)
    (v : I → ℝ) : ‖padVector F q v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  cases i with
  | inl i => simpa [padVector] using norm_le_pi_norm v i
  | inr i => simp [padVector]

theorem card_pad [DecidableEq I] (F : Finset I) (q : ℕ)
    (hcard : Fᶜ.card ≤ q) :
    Fintype.card (Sum ↥(Fᶜ : Finset I) (Fin (q - Fᶜ.card))) = q := by
  rw [card_sum, card_coe, card_fin,
    Nat.add_sub_of_le hcard]

theorem dot_pad_sub [DecidableEq I] (F : Finset I) (q : ℕ)
    (y : Sum ↥(Fᶜ : Finset I) (Fin (q - Fᶜ.card)) → ℝ)
    (x v : I → ℝ) :
    dot (y - padPoint F q x) (padVector F q v) =
      dot (fun i : ↥(Fᶜ : Finset I) ↦ y (Sum.inl i) - x i)
        (restrictOutside F v) := by
  simp [dot, padPoint, padVector, restrictOutside]

theorem fixed_restrict_isSign [DecidableEq I] (x : I → ℝ) :
    IsSign (restrict (fixedCoordinates x) x) := by
  intro i
  have hi : |x i| = 1 := by
    simpa [fixedCoordinates] using i.property
  simpa [restrict] using (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hi

theorem card_compl_fixed_le_half [DecidableEq I] {x : I → ℝ}
    (hfixed : Fintype.card I ≤ 2 * (fixedCoordinates x).card) :
    (fixedCoordinates x)ᶜ.card ≤ Fintype.card I / 2 := by
  rw [Finset.card_compl]
  omega

theorem hasFullColoring_of_partialColoringPrinciple
    (hLM : ∀ (K : Type uI) [Fintype K] [DecidableEq K],
      PartialColoringPrinciple K J)
    (v : J → I → ℝ) (x₀ : I → ℝ) (c : J → ℝ)
    (hx₀ : InCube x₀) (hc : ∀ j, 0 ≤ c j)
    (hbudget : (∑ j, Real.exp (-(c j) ^ 2 / 196)) ≤
      (Fintype.card I : ℝ) / 16) :
    HasFullColoring v x₀ c := by
  classical
  generalize hdcard : Fintype.card I = d at hbudget ⊢
  induction d using Nat.strong_induction_on generalizing I c with
  | h d ih =>
      by_cases hdsmall : d ≤ 900
      · exact hasFullColoring_of_card_le_900 v x₀ c hx₀ hc
          (hdcard.trans_le hdsmall)
      · have hdlarge : 900 < d := by omega
        have hbudgetI :
            (∑ j, Real.exp (-(c j) ^ 2 / 196)) ≤
              (Fintype.card I : ℝ) / 16 := by simpa [hdcard] using hbudget
        obtain ⟨x, hxCube, hxFixed, hxError⟩ :=
          partialColoring_step (hLM I) v x₀ c hx₀ hc hbudgetI
        let F : Finset I := fixedCoordinates x
        let q : ℕ := d / 2
        have hFcard : Fᶜ.card ≤ q := by
          dsimp only [F, q]
          have hhalf := card_compl_fixed_le_half hxFixed
          simpa [hdcard] using hhalf
        let K := Sum ↥(Fᶜ : Finset I) (Fin (q - Fᶜ.card))
        let vK : J → K → ℝ := fun j ↦ padVector F q (v j)
        let xK : K → ℝ := padPoint F q x
        have hcardK : Fintype.card K = q := by
          exact card_pad F q hFcard
        have hq_lt : q < d := by
          dsimp only [q]
          exact half_lt hdlarge
        have hxK : InCube xK := inCube_padPoint F q hxCube
        have hbudgetK :
            (∑ j, Real.exp (-(nextParameter d c j) ^ 2 / 196)) ≤
              (Fintype.card K : ℝ) / 16 := by
          rw [hcardK]
          exact nextParameter_budget hdlarge c hbudget
        have hrecursive : HasFullColoring vK xK (nextParameter d c) := by
          apply ih q hq_lt (I := K) vK xK (nextParameter d c) hxK
            (nextParameter_nonneg d c) hcardK
          simpa [hcardK] using hbudgetK
        obtain ⟨yK, hyKSign, hyKError⟩ := hrecursive
        let yOutside : ↥(Fᶜ : Finset I) → ℝ := fun i ↦ yK (Sum.inl i)
        let y : I → ℝ := glue F (restrict F x) yOutside
        have hyOutsideSign : IsSign yOutside := fun i ↦ hyKSign (Sum.inl i)
        have hySign : IsSign y := by
          exact isSign_glue F (fixed_restrict_isSign x) hyOutsideSign
        refine ⟨y, hySign, ?_⟩
        intro j
        have hpartial :
            |dot (x - x₀) (v j)| ≤
              (2 * c j / 7 * sqrt d) * ‖v j‖ := by
          calc
            |dot (x - x₀) (v j)|
                ≤ partialParameter c j * l2Norm (v j) := hxError j
            _ ≤ partialParameter c j *
                (sqrt (Fintype.card I) * ‖v j‖) := by
                  exact mul_le_mul_of_nonneg_left
                    (l2Norm_le_sqrt_card_mul_norm (v j))
                    (partialParameter_nonneg hc j)
            _ = (2 * c j / 7 * sqrt d) * ‖v j‖ := by
                  simp [partialParameter, hdcard]
                  ring
        have hvKnorm : ‖vK j‖ ≤ ‖v j‖ := norm_padVector_le F q (v j)
        have hrecursiveError :
            |dot (yK - xK) (vK j)| ≤
              ((nextParameter d c j + 30) * sqrt q) * ‖v j‖ := by
          calc
            |dot (yK - xK) (vK j)|
                ≤ (nextParameter d c j + 30) *
                    sqrt (Fintype.card K) * ‖vK j‖ := hyKError j
            _ = ((nextParameter d c j + 30) * sqrt q) * ‖vK j‖ := by
                  rw [hcardK]
            _ ≤ ((nextParameter d c j + 30) * sqrt q) * ‖v j‖ := by
                  exact mul_le_mul_of_nonneg_left hvKnorm
                    (mul_nonneg (by linarith [nextParameter_nonneg d c j])
                      (sqrt_nonneg _))
        have hyxDot :
            dot (y - x) (v j) = dot (yK - xK) (vK j) := by
          calc
            dot (y - x) (v j) =
                dot (yOutside - restrictOutside F x) (restrictOutside F (v j)) := by
              change dot (glue F (restrict F x) yOutside - x) (v j) = _
              rw [dot_sub_left, dot_glue, dot_restrict_add_outside F x,
                dot_sub_left]
              ring
            _ = dot (yK - xK) (vK j) := by
              symm
              exact dot_pad_sub F q yK x (v j)
        have hyx :
            |dot (y - x) (v j)| ≤
              ((nextParameter d c j + 30) * sqrt q) * ‖v j‖ := by
          rw [hyxDot]
          exact hrecursiveError
        have hsplit :
            dot (y - x₀) (v j) = dot (x - x₀) (v j) + dot (y - x) (v j) := by
          rw [dot_sub_left, dot_sub_left, dot_sub_left]
          ring
        rw [hsplit]
        calc
          |dot (x - x₀) (v j) + dot (y - x) (v j)|
              ≤ |dot (x - x₀) (v j)| + |dot (y - x) (v j)| := abs_add_le _ _
          _ ≤ (2 * c j / 7 * sqrt d) * ‖v j‖ +
                ((nextParameter d c j + 30) * sqrt q) * ‖v j‖ :=
              add_le_add hpartial hyx
          _ = (2 * c j / 7 * sqrt d +
                (nextParameter d c j + 30) * sqrt q) * ‖v j‖ := by ring
          _ ≤ ((c j + 30) * sqrt d) * ‖v j‖ := by
              exact mul_le_mul_of_nonneg_right
                (by simpa [nextParameter, q] using
                  induction_constant_inequality d (c j) hdlarge (hc j))
                (norm_nonneg _)
          _ = (c j + 30) * sqrt (Fintype.card I) * ‖v j‖ := by
              rw [hdcard]

end Discrepancy

end
end

section

namespace KernelClaims

open scoped Interval
open Real Set MeasureTheory intervalIntegral

private lemma hasDerivAt_neg_cos_div (ω : ℝ) (hω : ω ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -cos (ω * y) / ω)
      (sin (ω * x)) x := by
  simpa [hω] using ((hasDerivAt_const_mul ω).cos.neg.div_const ω)

theorem abs_integral_mul_sin_le_of_deriv_nonneg
    {h h' : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hn : 0 < n) (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x)
    (hcont : ContinuousOn h' (Icc a b))
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ h' x)
    (hcos : cos ((2 * (n : ℝ)) * b) = cos ((2 * (n : ℝ)) * a)) :
    |∫ x in a..b, h x * sin ((2 * (n : ℝ)) * x)| ≤
      |h b - h a| / n := by
  let ω : ℝ := 2 * (n : ℝ)
  have hω : ω ≠ 0 := by
    dsimp [ω]
    positivity
  let v : ℝ → ℝ := fun x ↦ -cos (ω * x) / ω
  have hvderiv : ∀ x ∈ Icc a b, HasDerivAt v (sin (ω * x)) x := by
    intro x hx
    exact hasDerivAt_neg_cos_div ω hω x
  have hh'int : IntervalIntegrable h' volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hv'int : IntervalIntegrable (fun x ↦ sin (ω * x)) volume a b :=
    (continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hderivU : ∀ x ∈ uIcc a b, HasDerivAt h (h' x) x := by
    simpa [uIcc_of_le hab] using hderiv
  have hvderivU : ∀ x ∈ uIcc a b, HasDerivAt v (sin (ω * x)) x := by
    simpa [uIcc_of_le hab] using hvderiv
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) hderivU hvderivU hh'int hv'int
  have hhprime : (∫ x in a..b, h' x) = h b - h a := by
    exact integral_eq_sub_of_hasDerivAt hderivU hh'int
  have hdiff_nonneg : 0 ≤ h b - h a := by
    rw [← hhprime]
    exact intervalIntegral.integral_nonneg hab hnonneg
  have hv_bound (x : ℝ) : |v x| ≤ 1 / ω := by
    dsimp [v]
    rw [abs_div, abs_neg, abs_of_pos (show 0 < ω by positivity)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)
  have hj_bound : |∫ x in a..b, h' x * v x| ≤ (h b - h a) / ω := by
    calc
      |∫ x in a..b, h' x * v x| ≤ ∫ x in a..b, |h' x * v x| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, h' x * (1 / ω) := by
        refine integral_mono_on hab ?_ ?_ ?_
        · exact (hh'int.mul_continuousOn
            (show ContinuousOn v (uIcc a b) from by
              simpa [uIcc_of_le hab] using
                ((continuous_cos.comp
                  (continuous_const.mul continuous_id)).neg.div_const _).continuousOn)).abs
        · exact hh'int.mul_const _
        · intro x hx
          rw [abs_mul, abs_of_nonneg (hnonneg x hx)]
          exact mul_le_mul_of_nonneg_left (hv_bound x) (hnonneg x hx)
      _ = (h b - h a) / ω := by
        rw [intervalIntegral.integral_mul_const, hhprime]
        ring
  have hboundary :
      h b * v b - h a * v a =
        (cos (ω * a) * (h a - h b)) / ω := by
    dsimp [v, ω] at hcos ⊢
    rw [hcos]
    ring
  change |∫ x in a..b, h x * sin (ω * x)| ≤ |h b - h a| / n
  rw [hparts, hboundary]
  have hboundary_abs :
      |cos (ω * a) * (h a - h b) / ω| ≤
        (h b - h a) / ω := by
    rw [abs_div, abs_mul, abs_sub_comm, abs_of_nonneg hdiff_nonneg,
      abs_of_pos (show 0 < ω by positivity)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hdiff_nonneg (abs_cos_le_one _)) (by positivity)
  calc
    |cos (ω * a) * (h a - h b) / ω -
        ∫ x in a..b, h' x * v x| ≤
        |cos (ω * a) * (h a - h b) / ω| +
          |∫ x in a..b, h' x * v x| := abs_sub _ _
    _ ≤ (h b - h a) / ω + (h b - h a) / ω :=
      add_le_add hboundary_abs hj_bound
    _ = |h b - h a| / n := by
      rw [abs_of_nonneg hdiff_nonneg]
      dsimp [ω]
      field_simp
      ring

theorem abs_integral_mul_sin_le_of_deriv_nonpos
    {h h' : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hn : 0 < n) (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x)
    (hcont : ContinuousOn h' (Icc a b))
    (hnonpos : ∀ x ∈ Icc a b, h' x ≤ 0)
    (hcos : cos ((2 * (n : ℝ)) * b) = cos ((2 * (n : ℝ)) * a)) :
    |∫ x in a..b, h x * sin ((2 * (n : ℝ)) * x)| ≤
      |h b - h a| / n := by
  have h := abs_integral_mul_sin_le_of_deriv_nonneg
    (h := fun x ↦ -h x) (h' := fun x ↦ -h' x) hn hab
    (fun x hx ↦ (hderiv x hx).neg) hcont.neg
    (fun x hx ↦ neg_nonneg.mpr (hnonpos x hx)) hcos
  simpa only [neg_mul, intervalIntegral.integral_neg, abs_neg, neg_sub_neg,
    abs_sub_comm] using h

theorem sum_interval_error_le_of_monotone_endpoints
    {m : ℕ} {A B E : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hlocal : ∀ k < m, E k ≤ (B k - A k) / n)
    (hchain : ∀ k < m, B k ≤ A (k + 1)) :
    ∑ k ∈ Finset.range m, E k ≤ (A m - A 0) / n := by
  calc
    ∑ k ∈ Finset.range m, E k ≤
        ∑ k ∈ Finset.range m, (B k - A k) / n := by
      exact sum_le_sum fun k hk ↦ hlocal k (Finset.mem_range.mp hk)
    _ ≤ ∑ k ∈ Finset.range m, (A (k + 1) - A k) / n := by
      refine sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right ?_ (by positivity)
      exact sub_le_sub_right (hchain k (Finset.mem_range.mp hk)) _
    _ = (A m - A 0) / n := by
      rw [← sum_div]
      congr 1
      simpa using sum_range_sub A m

theorem normalized_kernel_bounds {value main error : ℝ}
    (hvalue : value = main + error)
    (hmain_lower : 4 / 3 ≤ |main|)
    (hmain_upper : |main| ≤ 4)
    (herror : |error| ≤ 2 / 3) :
    2 / 3 ≤ |value| ∧ |value| ≤ 5 := by
  subst value
  constructor
  · have hreverse : |main| ≤ |main + error| + |error| := by
      calc
        |main| = |(main + error) - error| := by ring_nf
        _ ≤ |main + error| + |error| := abs_sub _ _
    linarith
  · have hforward : |main + error| ≤ |main| + |error| :=
      abs_add_le main error
    linarith

end KernelClaims

end

open KernelClaims


section

namespace Rounding


noncomputable section

def oddFrequency (j : ℕ) : ℕ := 2 * j + 1

def oddSineSum (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, a j * sin ((oddFrequency j : ℝ) * θ)

def oddExponentialDerivative (l n : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, (a j : ℂ) *
    (((oddFrequency j : ℝ) : ℂ) * Complex.I) ^ l *
      Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) * Complex.I)

def oddSineDerivative (l n : ℕ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  (oddExponentialDerivative l n a θ).im

@[simp]
theorem oddSineDerivative_zero (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    oddSineDerivative 0 n a θ = oddSineSum n a θ := by
  classical
  simp only [oddSineDerivative, oddExponentialDerivative, oddSineSum, pow_zero,
    mul_one]
  change imLm
    (∑ j ∈ Finset.range n, (a j : ℂ) *
      Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) * Complex.I)) = _
  rw [map_sum imLm]
  apply sum_congr rfl
  intro j hj
  change ((a j : ℂ) *
    Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) * Complex.I)).im = _
  rw [mul_im]
  simp [Complex.exp_im]

theorem abs_oddSineDerivative_le (l n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    |oddSineDerivative l n a θ| ≤
      ∑ j ∈ Finset.range n, |a j| * (oddFrequency j : ℝ) ^ l := by
  classical
  calc
    |oddSineDerivative l n a θ| ≤ ‖oddExponentialDerivative l n a θ‖ :=
      abs_im_le_norm _
    _ ≤ ∑ j ∈ Finset.range n,
        ‖(a j : ℂ) *
          ((((oddFrequency j : ℝ) : ℂ) * Complex.I) ^ l) *
          Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ := by
      exact norm_sum_le _ _
    _ = ∑ j ∈ Finset.range n, |a j| * (oddFrequency j : ℝ) ^ l := by
      apply sum_congr rfl
      intro j hj
      rw [norm_mul, norm_mul, norm_pow]
      have hexp :
          ‖Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
        norm_exp_ofReal_mul_I _
      have hfreq : 0 ≤ (oddFrequency j : ℝ) := by positivity
      have hnormFreq : ‖((oddFrequency j : ℝ) : ℂ)‖ = (oddFrequency j : ℝ) :=
        Complex.norm_of_nonneg hfreq
      rw [hexp, mul_one, Complex.norm_mul, hnormFreq, norm_I, mul_one,
        Complex.norm_real, norm_eq_abs]

theorem oddFrequency_le_two_mul {n j : ℕ} (hj : j ∈ Finset.range n) :
    oddFrequency j ≤ 2 * n := by
  simp only [Finset.mem_range] at hj
  simp only [oddFrequency]
  omega

theorem abs_oddSineDerivative_le_card_mul (l n : ℕ) (a : ℕ → ℝ) (A : ℝ)
    (hA : ∀ j < n, |a j| ≤ A) (hA0 : 0 ≤ A) (θ : ℝ) :
    |oddSineDerivative l n a θ| ≤
      n * A * (2 * n : ℝ) ^ l := by
  refine (abs_oddSineDerivative_le l n a θ).trans ?_
  calc
    (∑ j ∈ Finset.range n, |a j| * (oddFrequency j : ℝ) ^ l) ≤
        ∑ _j ∈ Finset.range n, A * (2 * n : ℝ) ^ l := by
      apply sum_le_sum
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      have hfreq : (oddFrequency j : ℝ) ≤ (2 * n : ℝ) := by
        exact_mod_cast oddFrequency_le_two_mul hj
      exact mul_le_mul (hA j hj')
        (pow_le_pow_left₀ (by positivity) hfreq l) (by positivity) hA0
    _ = n * A * (2 * n : ℝ) ^ l := by
      simp [mul_assoc]

theorem hasSum_oddExponentialDerivative_taylor (n : ℕ) (a : ℕ → ℝ)
    (x h : ℝ) :
    HasSum (fun l : ℕ => oddExponentialDerivative l n a x * (h : ℂ) ^ l / l.factorial)
      (oddExponentialDerivative 0 n a (x + h)) := by
  classical
  have hj (j : ℕ) :
      HasSum
        (fun l : ℕ =>
          ((a j : ℂ) *
            Complex.exp ((((oddFrequency j : ℝ) * x : ℝ) : ℂ) * Complex.I)) *
            (((((oddFrequency j : ℝ) : ℂ) * Complex.I) * (h : ℂ)) ^ l /
              l.factorial))
        ((a j : ℂ) *
          Complex.exp ((((oddFrequency j : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((oddFrequency j : ℝ) : ℂ) * Complex.I * (h : ℂ))) := by
    let z : ℂ := (((oddFrequency j : ℝ) : ℂ) * Complex.I) * (h : ℂ)
    let c : ℂ := (a j : ℂ) *
      Complex.exp ((((oddFrequency j : ℝ) * x : ℝ) : ℂ) * Complex.I)
    have hz : HasSum (fun l : ℕ => z ^ l / l.factorial) (Complex.exp z) :=
      Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp z
    simpa only [z, c] using hz.mul_left c
  have hsum := hasSum_sum (s := Finset.range n) (fun j _ => hj j)
  convert hsum using 1
  · funext l
    simp only [oddExponentialDerivative, Finset.sum_mul, sum_div]
    apply sum_congr rfl
    intro j hjmem
    rw [mul_pow]
    ring
  · simp only [oddExponentialDerivative, pow_zero, mul_one]
    apply sum_congr rfl
    intro j hjmem
    rw [show ((((oddFrequency j : ℝ) * (x + h) : ℝ) : ℂ) * Complex.I) =
        ((((oddFrequency j : ℝ) * x : ℝ) : ℂ) * Complex.I) +
          (((oddFrequency j : ℝ) : ℂ) * Complex.I * (h : ℂ)) by
            push_cast; ring]
    rw [Complex.exp_add]
    ring

theorem hasSum_oddSineDerivative_taylor (n : ℕ) (a : ℕ → ℝ) (x h : ℝ) :
    HasSum (fun l : ℕ => oddSineDerivative l n a x * h ^ l / l.factorial)
      (oddSineDerivative 0 n a (x + h)) := by
  have him := Complex.hasSum_im (hasSum_oddExponentialDerivative_taylor n a x h)
  convert him using 1
  · funext l
    change (oddExponentialDerivative l n a x).im * h ^ l / l.factorial =
      (oddExponentialDerivative l n a x * (h : ℂ) ^ l / l.factorial).im
    have hcomponents : ((h : ℂ) ^ l).re = h ^ l ∧ ((h : ℂ) ^ l).im = 0 := by
      induction l with
      | zero => simp
      | succ l ih =>
          rw [pow_succ, pow_succ, mul_re, mul_im]
          simp [ih.1, ih.2]
    have hpow : (h : ℂ) ^ l = ((h ^ l : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hcomponents.1, hcomponents.2]
    rw [hpow]
    rw [Complex.div_im, Complex.normSq_natCast]
    have hfac : (l.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac, Nat.factorial_ne_zero]
    rw [mul_im, mul_re]
    norm_num
    apply Or.inl
    rw [hcomponents.2, hcomponents.1]
    ring
  · rfl

theorem affine_le_thirty_five_mul_factorial {l : ℕ} (hl : 2 ≤ l) :
    65 + 2 * l ≤ 35 * l.factorial := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
      by_cases hl2 : l = 2
      · subst l
        norm_num
      · have hl3 : 3 ≤ l := by omega
        have hlprev : 2 ≤ l - 1 := by omega
        have hih := ih (l - 1) (by omega) hlprev
        have hfac : 1 ≤ (l - 1).factorial := Nat.factorial_pos _
        have hthree : 3 * (l - 1).factorial ≤ l * (l - 1).factorial :=
          Nat.mul_le_mul_right _ hl3
        rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ]
        calc
          65 + 2 * ((l - 1) + 1) = (65 + 2 * (l - 1)) + 2 := by omega
          _ ≤ 35 * (l - 1).factorial + 2 := Nat.add_le_add_right hih 2
          _ ≤ 35 * (3 * (l - 1).factorial) := by omega
          _ ≤ 35 * (l * (l - 1).factorial) := Nat.mul_le_mul_left 35 hthree
          _ = 35 * ((l - 1 + 1) * (l - 1).factorial) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]

theorem affine_le_sixty_seven_mul_factorial (l : ℕ) :
    65 + 2 * l ≤ 67 * l.factorial := by
  by_cases hl : l < 2
  · interval_cases l <;> norm_num
  · exact (affine_le_thirty_five_mul_factorial (l := l) (by omega)).trans
      (Nat.mul_le_mul_right l.factorial (by norm_num))

theorem summable_affine_factorial {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable (fun l : ℕ => (65 + 2 * l : ℝ) * q ^ l / l.factorial) := by
  have habs : |q| < 1 := by simpa [abs_of_nonneg hq0]
  have hgeo0 : Summable (fun l : ℕ => q ^ l) :=
    summable_geometric_of_norm_lt_one (by simpa [norm_eq_abs] using habs)
  have hgeom : Summable (fun l : ℕ => (67 : ℝ) * q ^ l) := hgeo0.mul_left 67
  apply Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) hgeom
  have hcoef : (65 + 2 * l : ℝ) ≤ 67 * l.factorial := by
    exact_mod_cast affine_le_sixty_seven_mul_factorial l
  have hfact : (0 : ℝ) < l.factorial := by positivity
  calc
    (65 + 2 * l : ℝ) * q ^ l / l.factorial ≤
        (67 * l.factorial) * q ^ l / l.factorial := by gcongr
    _ = 67 * q ^ l := by field_simp

theorem tsum_affine_factorial_le_seventy_two {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 11 / 112) :
    (∑' l : ℕ, (65 + 2 * l : ℝ) * q ^ l / l.factorial) ≤ 72 := by
  have hq1 : q < 1 := by linarith
  have hs := summable_affine_factorial hq0 hq1
  rw [← hs.sum_add_tsum_nat_add 2]
  have habs : |q| < 1 := by simpa [abs_of_nonneg hq0]
  have hgeo0 : Summable (fun l : ℕ => q ^ l) :=
    summable_geometric_of_norm_lt_one (by simpa [norm_eq_abs] using habs)
  have htailGeom : Summable (fun k : ℕ => (35 : ℝ) * q ^ (k + 2)) :=
    (hgeo0.mul_left (35 * q ^ 2)).congr
      (fun k => by rw [pow_add]; ring)
  have htail : (∑' k : ℕ,
      (65 + 2 * ((k + 2 : ℕ) : ℝ)) * q ^ (k + 2) / (k + 2).factorial) ≤
      ∑' k : ℕ, (35 : ℝ) * q ^ (k + 2) := by
    have hsTail : Summable (fun k : ℕ =>
        (65 + 2 * ((k + 2 : ℕ) : ℝ)) * q ^ (k + 2) / (k + 2).factorial) := by
      simpa only using (summable_nat_add_iff 2).2 hs
    apply Summable.tsum_le_tsum
    · intro k
      have hcoef : (65 + 2 * ((k + 2 : ℕ) : ℝ)) ≤ 35 * (k + 2).factorial := by
        exact_mod_cast affine_le_thirty_five_mul_factorial (l := k + 2) (by omega)
      have hfact : (0 : ℝ) < (k + 2).factorial := by positivity
      calc
        (65 + 2 * ((k + 2 : ℕ) : ℝ)) * q ^ (k + 2) / (k + 2).factorial ≤
            (35 * (k + 2).factorial) * q ^ (k + 2) / (k + 2).factorial := by
          gcongr
        _ = 35 * q ^ (k + 2) := by field_simp
    · exact hsTail
    · exact htailGeom
  calc
    (∑ l ∈ Finset.range 2, (65 + 2 * l : ℝ) * q ^ l / l.factorial) +
        ∑' k : ℕ, (65 + 2 * ((k + 2 : ℕ) : ℝ)) * q ^ (k + 2) /
          (k + 2).factorial ≤
        65 + 67 * q + ∑' k : ℕ, (35 : ℝ) * q ^ (k + 2) := by
      convert add_le_add_left htail (65 + 67 * q) using 1 <;>
        norm_num [sum_range_succ] <;> ring
    _ = 65 + 67 * q + 35 * q ^ 2 / (1 - q) := by
      rw [show (∑' k : ℕ, (35 : ℝ) * q ^ (k + 2)) =
          35 * q ^ 2 * ∑' k : ℕ, q ^ k by
            rw [← tsum_mul_left]
            apply tsum_congr
            intro k
            rw [pow_add]
            ring,
        tsum_geometric_of_norm_lt_one (by simpa [norm_eq_abs] using habs)]
      field_simp
    _ ≤ 72 := by
      have hmono : 0 ≤ ((11 / 112 : ℝ) - q) *
          (74 - 32 * ((11 / 112 : ℝ) + q)) := by
        apply mul_nonneg
        · linarith
        · nlinarith
      have hdiv : 35 * q ^ 2 / (1 - q) ≤ 72 - (65 + 67 * q) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith

theorem abs_oddSineSum_le_seventy_two_sqrt
    {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) (x θ : ℝ)
    (hnear : |θ - x| ≤ π / (64 * n))
    (hdisc : ∀ l : ℕ,
      |oddSineDerivative l n a x| ≤
        (65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l) :
    |oddSineSum n a θ| ≤ 72 * sqrt n := by
  let h : ℝ := θ - x
  have hθ : x + h = θ := by dsimp [h]; ring
  have hq0 : 0 ≤ |h| * (2 * n : ℝ) := mul_nonneg (abs_nonneg _) (by positivity)
  have hpi : π < 22 / 7 := by
    exact lt_of_lt_of_le Real.pi_lt_d20 (by norm_num)
  have hq : |h| * (2 * n : ℝ) ≤ 11 / 112 := by
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    have hnear' : |h| ≤ π / (64 * n) := hnear
    calc
      |h| * (2 * n : ℝ) ≤ (π / (64 * n)) * (2 * n) := by
        gcongr
      _ = π / 32 := by field_simp; ring
      _ ≤ 11 / 112 := by linarith
  have htaylor := hasSum_oddSineDerivative_taylor n a x h
  let q : ℝ := |h| * (2 * n : ℝ)
  have hqdef : q = |h| * (2 * n : ℝ) := rfl
  have haff : Summable
      (fun l : ℕ => (65 + 2 * l : ℝ) * q ^ l / l.factorial) :=
    summable_affine_factorial (q := q) (hqdef ▸ hq0)
      (lt_of_le_of_lt (hqdef ▸ hq) (by norm_num : (11 / 112 : ℝ) < 1))
  have hbSummable : Summable (fun l : ℕ =>
      ((65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l) *
        |h| ^ l / l.factorial) := by
    refine (haff.mul_left (sqrt n)).congr (fun l => ?_)
    rw [hqdef, mul_pow]
    ring
  have hTaylorBound := htaylor.norm_le_of_bounded hbSummable.hasSum (fun l => by
    have hfacabs : |(l.factorial : ℝ)| = (l.factorial : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [norm_eq_abs, abs_div, abs_mul, abs_pow, hfacabs]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hdisc l) (by positivity)) (by positivity))
  rw [norm_eq_abs, oddSineDerivative_zero, hθ] at hTaylorBound
  calc
    |oddSineSum n a θ| ≤ ∑' l : ℕ,
        ((65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l) *
          |h| ^ l / l.factorial := hTaylorBound
    _ = sqrt n *
        (∑' l : ℕ, (65 + 2 * l : ℝ) * q ^ l / l.factorial) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro l
      rw [hqdef]
      rw [mul_pow]
      ring
    _ ≤ sqrt n * 72 := by
      exact mul_le_mul_of_nonneg_left
        (tsum_affine_factorial_le_seventy_two (q := q) (hqdef ▸ hq0) (hqdef ▸ hq))
        (sqrt_nonneg n)
    _ = 72 * sqrt n := by ring

end

end Rounding

end

open Rounding


section

namespace OddSine

open scoped Interval
open Set

noncomputable section

def K : ℝ := 2 ^ 7

@[simp] theorem K_eq : K = 128 := by norm_num [K]

abbrev RealInterval := ℝ × ℝ

def InInterval (I : RealInterval) (θ : ℝ) : Prop :=
  θ ∈ Icc I.1 I.2

structure IntervalFamily (n : ℕ) where
  base : Finset RealInterval
  ordered : ∀ I ∈ base, I.1 ≤ I.2

  nondegenerate : ∀ I ∈ base, I.1 < I.2
  in_first_quadrant : ∀ I ∈ base, 0 ≤ I.1 ∧ I.2 ≤ π / 2
  grid_endpoints : ∀ I ∈ base, ∃ a b : ℤ,
    I.1 = (a : ℝ) * π / n ∧ I.2 = (b : ℝ) * π / n
  short : ∀ I ∈ base, I.2 - I.1 ≤ 6 * π / n
  separated : Set.Pairwise ((↑base : Set RealInterval))
    (fun I J ↦ ∀ x ∈ Icc I.1 I.2, ∀ y ∈ Icc J.1 J.2,
      π / n ≤ |x - y|)
  away_from_axes : ∀ I ∈ base,
    100 * π / n ≤ I.1 ∧ I.2 ≤ π / 2 - 100 * π / n

def IsDangerous {n : ℕ} (F : IntervalFamily n) (θ : ℝ) : Prop :=
  ∃ I ∈ F.base,
    InInterval I θ ∨ InInterval I (-θ) ∨
      InInterval I (π - θ) ∨ InInterval I (θ - π)

def firstVector {n : ℕ} (F : IntervalFamily n) (j : Fin n) :
    ↥F.base → ℝ :=
  fun I ↦ 4 * K * sqrt n *
    ∫ θ in I.1.1..I.1.2,
      sin ((oddFrequency j : ℝ) * θ)

theorem norm_firstVector_le {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) (j : Fin n) :
    ‖firstVector F j‖ ≤
      24 * K * π * sqrt n / n := by
  rw [pi_norm_le_iff_of_nonneg]
  · intro I
    rw [norm_eq_abs]
    simp only [firstVector, abs_mul]
    have hintegral :
        ‖∫ θ in I.1.1..I.1.2,
            sin ((oddFrequency j : ℝ) * θ)‖ ≤
          I.1.2 - I.1.1 := by
      have h := norm_integral_le_of_norm_le_const
        (a := I.1.1) (b := I.1.2) (C := (1 : ℝ))
        (f := fun θ : ℝ ↦
          sin ((oddFrequency j : ℝ) * θ))
        (fun θ hθ ↦ by
          simpa [norm_eq_abs] using
            abs_sin_le_one
              ((oddFrequency j : ℝ) * θ))
      simpa [abs_of_nonneg (sub_nonneg.2 (F.ordered I I.2))] using h
    have hwidth := F.short I I.2
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hK : (0 : ℝ) ≤ K := by norm_num [K]
    have hcoefficient : 0 ≤ 4 * K * sqrt n := by positivity
    calc
      |4| * |K| * |sqrt ↑n| *
          |∫ θ in I.1.1..I.1.2,
            sin ((oddFrequency ↑j : ℝ) * θ)| ≤
          (4 * K * sqrt n) * (I.1.2 - I.1.1) := by
            rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
              abs_of_nonneg (by norm_num [K] : (0 : ℝ) ≤ K),
              abs_of_nonneg (sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_left hintegral hcoefficient
      _ ≤ (4 * K * sqrt n) * (6 * π / n) := by
            exact mul_le_mul_of_nonneg_left hwidth hcoefficient
      _ = 24 * K * π * sqrt n / n := by ring
  · have hK : (0 : ℝ) ≤ K := by norm_num [K]
    positivity

def fourierTarget {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (j : ℕ) : ℝ :=
  if _hj : j < n then
    ∑ I : ↥F.base,
      α I * (4 * K * sqrt n *
        ∫ θ in I.1.1..I.1.2,
          sin ((oddFrequency j : ℝ) * θ))
  else 0

theorem fourierTarget_eq_dot {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (j : Fin n) :
    fourierTarget F α j = dot α (firstVector F j) := by
  simp [fourierTarget, firstVector, dot, j.isLt]

def targetSine {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) (θ : ℝ) : ℝ :=
  oddSineSum n (fourierTarget F α) θ

structure FirstColoringAdmissible {n : ℕ}
    (F : IntervalFamily n) (c : Fin n → ℝ) : Prop where
  parameter_nonneg : ∀ j, 0 ≤ c j
  budget : (∑ j, Real.exp (-(c j) ^ 2 / 196)) ≤
    (Fintype.card ↥F.base : ℝ) / 16
  unit_error : ∀ j,
    (c j + 30) * sqrt (Fintype.card ↥F.base) *
      ‖firstVector F j‖ ≤ 1

theorem firstColoringAdmissible_of_numeric {n : ℕ} (hn : 0 < n)
    (F : IntervalFamily n) (c : Fin n → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hbudget : (∑ j, Real.exp (-(c j) ^ 2 / 196)) ≤
      (Fintype.card ↥F.base : ℝ) / 16)
    (hscalar : ∀ j,
      (c j + 30) * sqrt (Fintype.card ↥F.base) *
        (24 * K * π * sqrt n / n) ≤ 1) :
    FirstColoringAdmissible F c := by
  refine ⟨hc, hbudget, ?_⟩
  intro j
  have hleft : 0 ≤
      (c j + 30) * sqrt (Fintype.card ↥F.base) :=
    mul_nonneg (by linarith [hc j]) (sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (norm_firstVector_le hn F j) hleft).trans
    (hscalar j)

theorem exists_intervalColoring {n : ℕ} (F : IntervalFamily n)
    (c : Fin n → ℝ) (hc : FirstColoringAdmissible F c)
    (hLM : ∀ (I : Type) [Fintype I] [DecidableEq I],
      PartialColoringPrinciple I (Fin n)) :
    ∃ α : ↥F.base → ℝ,
      Discrepancy.IsSign α ∧ ∀ j < n, |fourierTarget F α j| ≤ 1 := by
  classical
  have hzero : InCube (0 : ↥F.base → ℝ) := by
    intro I
    simp
  obtain ⟨α, hα, herror⟩ :=
    hasFullColoring_of_partialColoringPrinciple hLM
      (firstVector F) (0 : ↥F.base → ℝ) c hzero
      hc.parameter_nonneg hc.budget
  refine ⟨α, hα, ?_⟩
  intro j hj
  let jf : Fin n := ⟨j, hj⟩
  rw [fourierTarget_eq_dot F α jf]
  simpa [jf] using (herror jf).trans (hc.unit_error jf)

structure KernelCertificate {n : ℕ} (F : IntervalFamily n)
    (α : ↥F.base → ℝ) where
  main : ℝ → ℝ
  error : ℝ → ℝ
  decomposition : ∀ θ,
    targetSine F α θ =
      (K * sqrt n) * (main θ + error θ)
  main_lower : ∀ θ, IsDangerous F θ → 4 / 3 ≤ |main θ|
  main_upper : ∀ θ, |main θ| ≤ 4
  error_bound : ∀ θ, |error θ| ≤ 2 / 3

theorem targetSine_kernel_bounds {n : ℕ} (_hn : 0 < n)
    (F : IntervalFamily n) (α : ↥F.base → ℝ)
    (hkernel : KernelCertificate F α) :
    (∀ θ, IsDangerous F θ →
      (2 * K / 3) * sqrt n ≤ |targetSine F α θ|) ∧
    (∀ θ, |targetSine F α θ| ≤ 5 * K * sqrt n) := by
  constructor
  · intro θ hθ
    have hnormalized := normalized_kernel_bounds
      (value := hkernel.main θ + hkernel.error θ)
      (main := hkernel.main θ) (error := hkernel.error θ)
      (hvalue := (rfl : hkernel.main θ + hkernel.error θ =
        hkernel.main θ + hkernel.error θ))
      (hmain_lower := hkernel.main_lower θ hθ)
      (hmain_upper := hkernel.main_upper θ)
      (herror := hkernel.error_bound θ)
    rw [hkernel.decomposition θ, abs_mul]
    have hK : 0 ≤ K := by norm_num [K]
    have hfactor : 0 ≤ K * sqrt n := mul_nonneg hK
      (sqrt_nonneg _)
    rw [abs_of_nonneg hfactor]
    calc
      (2 * K / 3) * sqrt n = (K * sqrt n) * (2 / 3) := by ring
      _ ≤ (K * sqrt n) * |hkernel.main θ + hkernel.error θ| :=
        mul_le_mul_of_nonneg_left hnormalized.1 hfactor
  · intro θ
    have hnormalized : |hkernel.main θ + hkernel.error θ| ≤ 5 := by
      calc
        |hkernel.main θ + hkernel.error θ| ≤
            |hkernel.main θ| + |hkernel.error θ| := abs_add_le _ _
        _ ≤ 4 + 2 / 3 :=
          add_le_add (hkernel.main_upper θ) (hkernel.error_bound θ)
        _ ≤ 5 := by norm_num
    rw [hkernel.decomposition θ, abs_mul]
    have hK : 0 ≤ K := by norm_num [K]
    have hfactor : 0 ≤ K * sqrt n := mul_nonneg hK
      (sqrt_nonneg _)
    rw [abs_of_nonneg hfactor]
    calc
      (K * sqrt n) * |hkernel.main θ + hkernel.error θ|
          ≤ (K * sqrt n) * 5 :=
        mul_le_mul_of_nonneg_left hnormalized hfactor
      _ = 5 * K * sqrt n := by ring

def derivativeVector (n l : ℕ) (θ : ℝ) : Fin n → ℝ :=
  fun j ↦
    ((((((oddFrequency j : ℝ) : ℂ) * Complex.I) ^ l) *
      Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I))).im

structure RoundingSetup (n : ℕ) (G : Type) [Fintype G] where
  point : G → ℝ
  parameter : G × Fin n → ℝ
  parameter_nonneg : ∀ q, 0 ≤ parameter q
  budget : (∑ q, Real.exp (-(parameter q) ^ 2 / 196)) ≤ (n : ℝ) / 16
  parameter_bound : ∀ g l, parameter (g, l) + 30 ≤ 65 + 2 * (l : ℕ)
  cover : ∀ (a : ℕ → ℝ) (θ : ℝ), ∃ g θ',
    |θ' - point g| ≤ π / (64 * n) ∧
      |oddSineSum n a θ| =
        |oddSineSum n a θ'|

theorem oddSineDerivative_eq_dot (n l : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    oddSineDerivative l n a θ =
      dot (fun j : Fin n ↦ a j)
        (derivativeVector n l θ) := by
  classical
  simp only [oddSineDerivative,
    oddExponentialDerivative,
    derivativeVector, dot]
  change imLm
      (∑ j ∈ Finset.range n, (a j : ℂ) *
        (((oddFrequency j : ℝ) : ℂ) * Complex.I) ^ l *
          Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) *
            Complex.I)) = _
  rw [map_sum imLm]
  change (∑ j ∈ Finset.range n,
    ((a j : ℂ) *
      (((oddFrequency j : ℝ) : ℂ) * Complex.I) ^ l *
        Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) *
          Complex.I)).im) = _
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ((a j : ℂ) *
      (((oddFrequency j : ℝ) : ℂ) * Complex.I) ^ l *
        Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) *
          Complex.I)).im) n]
  apply sum_congr rfl
  intro j hj
  rw [mul_assoc, mul_im]
  simp

theorem norm_derivativeVector_le {n l : ℕ} (θ : ℝ) :
    ‖derivativeVector n l θ‖ ≤ (2 * n : ℝ) ^ l := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [norm_eq_abs]
  have him := abs_im_le_norm
    ((((((oddFrequency j : ℝ) : ℂ) * Complex.I) ^ l) *
      Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I)))
  change |((((((oddFrequency j : ℝ) : ℂ) * Complex.I) ^ l) *
      Complex.exp ((((oddFrequency j : ℝ) * θ : ℝ) : ℂ) *
        Complex.I))).im| ≤ _
  refine him.trans ?_
  simp only [norm_mul, norm_pow, norm_I, mul_one,
      norm_exp_ofReal_mul_I]
  rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfreq : (oddFrequency j : ℝ) ≤ 2 * n := by
    exact_mod_cast oddFrequency_le_two_mul
      (Finset.mem_range.2 j.isLt)
  exact pow_le_pow_left₀ (by positivity) hfreq l

theorem oddSineSum_sub (n : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    oddSineSum n (a - b) θ =
      oddSineSum n a θ -
        oddSineSum n b θ := by
  classical
  simp only [oddSineSum, Pi.sub_apply, sub_mul,
    sum_sub_distrib]

theorem oddSineSum_neg (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    oddSineSum n a (-θ) =
      -oddSineSum n a θ := by
  classical
  simp [oddSineSum, mul_neg]

theorem oddSineSum_pi_sub (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    oddSineSum n a (π - θ) =
      oddSineSum n a θ := by
  classical
  simp only [oddSineSum]
  apply sum_congr rfl
  intro j hj
  congr 1
  rw [mul_sub]
  have hrewrite :
      (oddFrequency j : ℝ) * π -
          (oddFrequency j : ℝ) * θ =
        (oddFrequency j : ℕ) * π -
          (oddFrequency j : ℝ) * θ := by
    norm_num
  rw [hrewrite, Real.sin_nat_mul_pi_sub]
  simp [oddFrequency, pow_add]

theorem oddSineSum_add_pi (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    oddSineSum n a (θ + π) =
      -oddSineSum n a θ := by
  classical
  simp only [oddSineSum, mul_add]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  rw [show (oddFrequency j : ℝ) * θ +
      (oddFrequency j : ℝ) * π =
      (oddFrequency j : ℝ) * θ +
        (oddFrequency j : ℕ) * π by norm_num,
    Real.sin_add_nat_mul_pi]
  simp [oddFrequency, pow_add]

theorem exists_firstQuadrant_abs_oddSineSum_eq
    (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    ∃ θ' ∈ Icc 0 (π / 2),
      |oddSineSum n a θ| =
        |oddSineSum n a θ'| := by
  let x := toIcoMod pi_pos 0 θ
  have hxmem : x ∈ Ico (0 : ℝ) π := by
    simpa [x] using toIcoMod_mem_Ico pi_pos 0 θ
  have hperiodic : Function.Periodic
      (fun y : ℝ ↦ |oddSineSum n a y|) π := by
    intro y
    change |oddSineSum n a (y + π)| =
      |oddSineSum n a y|
    rw [oddSineSum_add_pi n a y, abs_neg]
  have hreduce : |oddSineSum n a θ| =
      |oddSineSum n a x| := by
    have heq := toIcoMod_add_toIcoDiv_zsmul pi_pos 0 θ
    rw [← heq]
    exact hperiodic.zsmul (toIcoDiv pi_pos 0 θ) x
  by_cases hx : x ≤ π / 2
  · exact ⟨x, ⟨show (0 : ℝ) ≤ x from hxmem.1, hx⟩, hreduce⟩
  · refine ⟨π - x, ?_, ?_⟩
    · constructor
      · linarith [hxmem.2]
      · linarith
    · rw [hreduce, oddSineSum_pi_sub]

theorem exists_rounding {n : ℕ} (hn : 0 < n) {G : Type} [Fintype G]
    [DecidableEq G] (setup : RoundingSetup n G) (hat : ℕ → ℝ)
    (hhat : ∀ j < n, |hat j| ≤ 1)
    (hLM : ∀ (I : Type) [Fintype I] [DecidableEq I],
      PartialColoringPrinciple I (G × Fin n)) :
    ∃ eps : ℕ → ℝ, (∀ j, eps j = 1 ∨ eps j = -1) ∧
      ∀ θ,
        |oddSineSum n eps θ -
          oddSineSum n hat θ| ≤
          72 * sqrt n := by
  classical
  let x₀ : Fin n → ℝ := fun j ↦ hat j
  let v : G × Fin n → Fin n → ℝ :=
    fun q ↦ derivativeVector n q.2 (setup.point q.1)
  have hx₀ : InCube x₀ := by
    intro j
    exact hhat j j.isLt
  have hbudget : (∑ q, Real.exp (-(setup.parameter q) ^ 2 / 196)) ≤
      (Fintype.card (Fin n) : ℝ) / 16 := by
    simpa using setup.budget
  obtain ⟨epsFin, hepsSign, hepsDisc⟩ :=
    hasFullColoring_of_partialColoringPrinciple
      hLM v x₀ setup.parameter
      hx₀ setup.parameter_nonneg hbudget
  let eps : ℕ → ℝ := fun j ↦ if hj : j < n then epsFin ⟨j, hj⟩ else 1
  refine ⟨eps, ?_, ?_⟩
  · intro j
    by_cases hj : j < n
    · simpa [eps, hj] using hepsSign ⟨j, hj⟩
    · simp [eps, hj]
  · intro θ
    let a : ℕ → ℝ := eps - hat
    obtain ⟨g, θ', hnear, habs⟩ := setup.cover a θ
    have hdisc : ∀ l : ℕ,
        |oddSineDerivative l n a (setup.point g)| ≤
          (65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l := by
      intro l
      by_cases hl : l < n
      · let lf : Fin n := ⟨l, hl⟩
        have hfull := hepsDisc (g, lf)
        have hdot : dot (epsFin - x₀) (v (g, lf)) =
            oddSineDerivative l n a (setup.point g) := by
          rw [oddSineDerivative_eq_dot]
          apply congrArg (fun z : Fin n → ℝ ↦
            dot z (derivativeVector n l (setup.point g)))
          funext j
          simp [a, eps, x₀, j.isLt]
        rw [← hdot]
        calc
          |dot (epsFin - x₀) (v (g, lf))| ≤
              (setup.parameter (g, lf) + 30) * sqrt n *
                ‖v (g, lf)‖ := by simpa [v] using hfull
          _ ≤ (65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_right (setup.parameter_bound g lf)
                (sqrt_nonneg _)
            · simpa [v, lf] using
                (norm_derivativeVector_le (n := n) (l := l) (setup.point g))
            · exact norm_nonneg _
            · exact mul_nonneg (by linarith [setup.parameter_nonneg (g, lf)])
                (sqrt_nonneg _)
      · have hcoeff : ∀ j < n, |a j| ≤ 2 := by
          intro j hj
          have heps : |eps j| = 1 := by
            rcases (show eps j = 1 ∨ eps j = -1 by
              simp only [eps, dite_eq_left hj]
              exact hepsSign ⟨j, hj⟩) with h | h <;> simp [h]
          calc
            |a j| = |eps j - hat j| := rfl
            _ ≤ |eps j| + |hat j| := abs_sub _ _
            _ ≤ 2 := by linarith [hhat j hj]
        have htrivial :=
          abs_oddSineDerivative_le_card_mul l n a 2 hcoeff
          (by norm_num) (setup.point g)
        have hsqrt : 1 ≤ sqrt n := by
          rw [one_le_sqrt]
          exact_mod_cast hn
        have hln : n ≤ l := Nat.le_of_not_gt hl
        calc
          |oddSineDerivative l n a (setup.point g)| ≤
              n * 2 * (2 * n : ℝ) ^ l := htrivial
          _ ≤ (65 + 2 * l) * sqrt n * (2 * n : ℝ) ^ l := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : (n : ℝ) ≤ l := by exact_mod_cast hln
            nlinarith
    have hround := abs_oddSineSum_le_seventy_two_sqrt hn a
      (setup.point g) θ' hnear hdisc
    rw [← oddSineSum_sub] at ⊢
    rw [habs]
    exact hround

end

end OddSine

end

open OddSine



end Erdos228
