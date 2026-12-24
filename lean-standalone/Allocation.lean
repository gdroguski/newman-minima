module

public import Waves

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Seed Filter Finset Real ZMod

/-- A finite load problem. All labels and grid positions are integers. -/
def Allocation : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty J] (a : J → I → ℤ)
    (g : I → ℤ) (b : J → ℕ) (K : ℝ), Free a → (∀ i, dot (a i) g ≠ 0) →
    (∀ i, 0 < b i) → 0 < K → 2*K*size (fun i => (↑|dot (a i) g|:ℝ)) b < 1 →
    ∀ B : ℕ, 0 < B → ∃ (L P H : ℕ) (Y : Fin H → I → ℤ) (m : J → Fin H → ℤ),
      B ∣ L ∧ 0 < L ∧ 0 < P ∧ (P:ℝ)*(K*L) < H ∧ Slots a g (modulus b L) P Y m

variable {I J : Type} [Fintype I] [Fintype J]

lemma aggregate_bounds {e : ℝ} (ep : 0 < e) (es : e ≤ 1/100)
    {c : J → ℝ} (en : 1-e ≤ energy c) (eu : energy c ≤ 1)
    (f : J → ℝ)
    (bounds : ∀ i, (1-6*e)*c i^2 ≤ 4*f i ∧ 4*f i ≤ (1-2*e)*c i^2) :
    1-7*e ≤ 2*∑ i,f i ∧ 2*(∑ i,f i) < 1 := by
  have l := sum_le_sum (s:=univ) (fun i _ => (bounds i).1)
  have h := sum_le_sum (s:=univ) (fun i _ => (bounds i).2)
  rw [← mul_sum,← mul_sum] at l h
  unfold energy at en eu
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left en (by linarith : 0 ≤ 1-6*e)]
  · nlinarith [mul_le_mul_of_nonneg_left eu (by linarith : 0 ≤ 1-2*e)]

lemma amp_size {e τ n c w : ℝ} {a : ℂ} (ep : 0 < e) (es : e ≤ 1/100)
    (big : 16*e ≤ τ) (np : 0 < n) (wp : 0 < w) (amp : ‖a‖^2 * n = 1)
    (d : (1-6*e)*c^2 ≤ 4*(n*w) ∧ 4*(n*w) ≤ (1-2*e)*c^2) :
    Real.sqrt w ≤ ‖(c:ℂ)/2 * a‖ ∧ ‖(c:ℂ)/2 * a‖ ≤ (1+τ)*Real.sqrt w := by
  have num : 4*n*‖(c:ℂ)/2*a‖^2 = c^2 := by
    rw [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
        mul_pow,div_pow,sq_abs]
    linear_combination c^2*amp
  have gain : 1 ≤ (1+τ)^2*(1-6*e) := by
    have pos : 0 ≤ 1-6*e := by linarith
    have g : 1+32*e ≤ (1+τ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right g pos,
      mul_nonneg ep.le (show 0 ≤ 26-192*e by linarith)]
  have tau : 0 < τ := by linarith
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
    rw [Real.sq_sqrt wp.le]
    apply le_of_mul_le_mul_left _ (show 0 < 4*n by positivity)
    linarith only [num,d.2,mul_nonneg ep.le (sq_nonneg c)]
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt wp.le]
    apply le_of_mul_le_mul_left _ (show 0 < 4*n by positivity)
    linarith only [num,mul_le_mul_of_nonneg_left d.1 (sq_nonneg (1+τ)),
      mul_le_mul_of_nonneg_right gain (sq_nonneg c)]
