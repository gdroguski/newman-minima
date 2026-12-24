module

public import ArcOptimum
public import Endpoint

@[expose] public section

/-! All inputs, including the continuous wave estimate, are discharged. -/
namespace NewmanGeneral.Sharp
open Filter Real
open scoped Topology

theorem normalized_limit :
    Tendsto (fun n : ℕ => mu n / Real.sqrt n) atTop (𝓝 1) :=
  FiniteWave.sharp_limit Osc.arc_bounds

/-- Raw unit-circle statement. The support may depend on n but is chosen before z. -/
theorem newman_limit :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r} /
        Real.sqrt n) atTop (𝓝 1) := by
  simp_rw [Osc.natural_optimum]
  exact normalized_limit

theorem exact_length (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Finset ℕ, A.card = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → (1-ε)*Real.sqrt n ≤ ‖∑ j ∈ A, z^j‖ :=
  FiniteWave.sharp_supports Osc.arc_bounds ε he

theorem optimal_constant (c : ℝ) :
    (∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ mu n) ↔ c < 1 :=
  FiniteWave.sharp_iff Osc.arc_bounds c

theorem real_frequency_limit :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} /
        Real.sqrt n) atTop (𝓝 1) :=
  FiniteWave.sharp_real Osc.arc_bounds

theorem degree_criterion (D : ℕ → ℕ) :
    (∀ c : ℝ, c < 1 → ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card=n ∧
      (∀ j ∈ S, j ≤ D n) ∧ ∀ z : ℂ, ‖z‖=1 → c*Real.sqrt n ≤ ‖∑ j ∈ S,z^j‖)
    ↔ Tendsto (fun n : ℕ => (D n:ℝ) / n) atTop atTop :=
  FiniteWave.sharp_degree Osc.arc_bounds D

#check Osc.arc_bounds
#check Osc.natural_optimum
#check normalized_limit
#check newman_limit
#check exact_length
#check optimal_constant
#check real_frequency_limit
#check degree_criterion
#print axioms Osc.arc_bounds
#print axioms normalized_limit
#print axioms newman_limit
#print axioms exact_length
#print axioms optimal_constant
#print axioms real_frequency_limit
#print axioms degree_criterion
end NewmanGeneral.Sharp
