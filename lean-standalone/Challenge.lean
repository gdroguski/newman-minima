module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Newman polynomials with nearly maximal minimum modulus

These statements accompany the manuscript of Grzegorz Roguski on the
Rudolfer and Hayman problem recorded as Hayman–Lingham 7.33.
The support is chosen before the point of the circle. The degree
multiplier can depend on the target accuracy. The five-term theorem
has a separate proof by cancellation and finite differences.

The placeholders in this statement file are for Comparator.
The independent Solution module proves all twelve statements without
importing this file.
-/

public section
namespace NewmanMinima
open Filter
open scoped Topology

/-- For each fixed target below 1, every sufficiently large exact length has a single support with the claimed bound on the entire circle and degree at most a constant times the length. -/
theorem linear_degree (x : ℝ) (hx : x < 1) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card = n ∧
      (∀ j ∈ S, j ≤ C*n) ∧ ∀ z : ℂ, ‖z‖ = 1 → x*Real.sqrt n ≤ ‖∑ j ∈ S, z^j‖ := by
  sorry

/-- The largest unit-circle minimum of an n-term Newman polynomial divided by the square root of n tends to 1. -/
theorem newman_limit :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r} /
        Real.sqrt n) atTop (𝓝 1) := by
  sorry

/-- For each positive error, obtain the uniform lower bound at every sufficiently large prescribed term count. -/
theorem exact_length (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Finset ℕ, A.card = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → (1-ε)*Real.sqrt n ≤ ‖∑ j ∈ A, z^j‖ := by
  sorry

/-- A degree budget allows every fixed lower constant below 1 eventually exactly when its ratio to the term count tends to infinity. No monotonicity is required. -/
theorem degree_criterion (D : ℕ → ℕ) :
    (∀ c : ℝ, c < 1 → ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card=n ∧
      (∀ j ∈ S, j ≤ D n) ∧ ∀ z : ℂ, ‖z‖=1 → c*Real.sqrt n ≤ ‖∑ j ∈ S,z^j‖)
    ↔ Tendsto (fun n : ℕ => (D n:ℝ) / n) atTop atTop := by
  sorry

/-- The finite obstruction to high density for a pointwise lower bound. This implication also appears in the work of Zhong and Chen. -/
theorem finite_obstruction (n d : ℕ) (S : Finset ℕ) (c : ℝ) :
    0 < n → S.card = n → (∀ j ∈ S, j ≤ d) → 0 ≤ c →
    (∀ z : ℂ, ‖z‖ = 1 → c*Real.sqrt n ≤ ‖∑ j ∈ S, z^j‖) →
      (n:ℝ) - 1 ≤ d * (1-c^2) := by
  sorry

/-- The constants giving an eventual lower bound for the optimum are precisely those strictly below 1. -/
theorem optimal_constant (c : ℝ) :
    (∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ sSup {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r}) ↔ c < 1 := by
  sorry

/-- The integer and real-frequency problems have the same maximum, attained in both formulations at every length. -/
theorem same_maximum (n : ℕ) :
    ∃ m : ℝ, IsGreatest {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r} m ∧
      IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} m := by
  sorry

/-- The optimum for distinct real frequencies over the real phase parameter has the same normalized limit. -/
theorem real_frequency_limit :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} /
        Real.sqrt n) atTop (𝓝 1) := by
  sorry

/-- Every set of five distinct nonnegative exponents admits a witness at a root of unity where two terms cancel. -/
theorem five_witness (a : Fin 5 → ℕ) (ha : Function.Injective a) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(a j)‖ ≤ 1 ∧
      ∃ i j : Fin 5, a j < a i ∧ z^(a i - a j) = -1 ∧ z^(2*(a i - a j)) = 1 := by
  sorry

/-- The maximum of the unit-circle minima at length five is one. -/
theorem five_maximum :
    IsGreatest {m : ℝ | ∃ a : Fin 5 → ℕ, Function.Injective a ∧
      IsLeast {r : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(a j)‖ = r} m} 1 := by
  sorry

/-- The maximum over distinct real frequencies at length five of their infimum over all real phases is one. -/
theorem five_real :
    IsGreatest {m : ℝ | ∃ a : Fin 5 → ℝ, Function.Injective a ∧
      (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = m} 1 := by
  sorry

/-- The known five-term example has minimum one, attained only at minus one. -/
theorem five_example (z : ℂ) (hz : ‖z‖ = 1) :
    1 ≤ ‖1 + z + z^2 + z^6 + z^9‖ ∧
      (‖1 + z + z^2 + z^6 + z^9‖ = 1 ↔ z = -1) := by
  sorry

end NewmanMinima
