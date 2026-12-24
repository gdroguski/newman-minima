module

public import ArcBounds
public import Packing
public import DegreeEnd

@[expose] public section

namespace NewmanGeneral.FiniteWave
open Filter Real
open scoped Topology

theorem sharp_limit (arc : ArcBounds) :
    Tendsto (fun n : ℕ => mu n / Real.sqrt n) atTop (𝓝 1) :=
  leading_constant (from_arcs (join_of_bounds arc))

theorem sharp_supports (arc : ArcBounds) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Finset ℕ, A.card = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → (1-ε)*Real.sqrt n ≤ ‖∑ j ∈ A, z^j‖ :=
  exact_cardinality (from_arcs (join_of_bounds arc)) ε he

theorem sharp_iff (arc : ArcBounds) (c : ℝ) :
    (∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ mu n) ↔ c < 1 :=
  optimal_iff (from_arcs (join_of_bounds arc)) c

theorem sharp_real (arc : ArcBounds) :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} /
        Real.sqrt n) atTop (𝓝 1) :=
  real_constant (from_arcs (join_of_bounds arc))

theorem sharp_degree (arc : ArcBounds) (D : ℕ → ℕ) :
    Saturates D ↔ Tendsto (fun n : ℕ => (D n:ℝ) / n) atTop atTop :=
  degree_iff (from_arcs (join_of_bounds arc)) D

#print Allocation
#print ArcBounds
#print localized
#print exterior
#check allocation
#check sharp_limit
#check sharp_iff
#check sharp_supports
#check sharp_real
#check sharp_degree
#print axioms sharp_limit
#print axioms sharp_supports
#print axioms sharp_iff
#print axioms sharp_real
#print axioms sharp_degree
end NewmanGeneral.FiniteWave
