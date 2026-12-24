module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! Independent statements. Every definition is a proposition in ordinary Mathlib notation. -/
namespace NewmanMinima.Challenge
open Filter
open scoped Topology

def linear_degree : Prop := ∀ x : ℝ, x < 1 →
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card = n ∧
      (∀ j ∈ S, j ≤ C*n) ∧ ∀ z : ℂ, ‖z‖ = 1 → x*Real.sqrt n ≤ ‖∑ j ∈ S, z^j‖

def newman_limit : Prop :=
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r} /
        Real.sqrt n) atTop (𝓝 1)

def exact_length : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Finset ℕ, A.card = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → (1-ε)*Real.sqrt n ≤ ‖∑ j ∈ A, z^j‖

def degree_criterion : Prop := ∀ D : ℕ → ℕ,
    (∀ c : ℝ, c < 1 → ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card=n ∧
      (∀ j ∈ S, j ≤ D n) ∧ ∀ z : ℂ, ‖z‖=1 → c*Real.sqrt n ≤ ‖∑ j ∈ S,z^j‖)
    ↔ Tendsto (fun n : ℕ => (D n:ℝ) / n) atTop atTop

def finite_obstruction : Prop := ∀ (n d : ℕ) (S : Finset ℕ) (c : ℝ),
    0 < n → S.card = n → (∀ j ∈ S, j ≤ d) → 0 ≤ c →
    (∀ z : ℂ, ‖z‖ = 1 → c*Real.sqrt n ≤ ‖∑ j ∈ S, z^j‖) →
      (n:ℝ) - 1 ≤ d * (1-c^2)

def optimal_constant : Prop := ∀ c : ℝ,
    (∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ sSup {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r}) ↔ c < 1

def same_maximum : Prop := ∀ n : ℕ,
    ∃ m : ℝ, IsGreatest {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r} m ∧
      IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} m

def real_frequency_limit : Prop :=
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} /
        Real.sqrt n) atTop (𝓝 1)

def five_witness : Prop := ∀ a : Fin 5 → ℕ, Function.Injective a →
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(a j)‖ ≤ 1 ∧
      ∃ i j : Fin 5, a j < a i ∧ z^(a i - a j) = -1 ∧ z^(2*(a i - a j)) = 1

def five_maximum : Prop :=
    IsGreatest {m : ℝ | ∃ a : Fin 5 → ℕ, Function.Injective a ∧
      IsLeast {r : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(a j)‖ = r} m} 1

def five_real : Prop :=
    IsGreatest {m : ℝ | ∃ a : Fin 5 → ℝ, Function.Injective a ∧
      (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = m} 1

def five_example : Prop := ∀ z : ℂ, ‖z‖ = 1 →
    1 ≤ ‖1 + z + z^2 + z^6 + z^9‖ ∧
      (‖1 + z + z^2 + z^6 + z^9‖ = 1 ↔ z = -1)

end NewmanMinima.Challenge
