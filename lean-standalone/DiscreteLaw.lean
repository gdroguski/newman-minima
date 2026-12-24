module

public import BiasScales

@[expose] public section
namespace NewmanGeneral
open Real Finset

/-- Scalar matrix rounding, later discharged using the included discrepancy theorem. -/
def ColorLaw : Prop := ∀ (J : Type) [Fintype J] (s : Finset ℕ) (g : ℕ → J → ℝ)
  (x : ℕ → ℝ) (L : ℝ), 0 ≤ L → (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) →
  (∀ i ∈ s, ∀ j, |g i j| ≤ 1) →
  (Fintype.card J : ℝ)*Real.exp (-L^2/196) ≤ (s.card:ℝ)/16 →
  ∃ y : ℕ → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ i ∉ s, y i = 0) ∧
    ∀ j, |∑ i ∈ s, (y i-x i)*g i j| ≤ (L+30)*Real.sqrt s.card

end NewmanGeneral
