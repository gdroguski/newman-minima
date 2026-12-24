module

public import Endpoints
public import FlatSigns

@[expose] public section

/-! No hypotheses on auxiliary constructions in the final statements. -/
noncomputable section
namespace NewmanGeneral
open Filter Real Topology

theorem sign_theorem : FlatLittlewood := finite_signs_imply_flat OMA.bbmst
theorem windows_verified : Windows := construct_windows sign_theorem

/-- Sharp order by number of terms, simultaneously at all sufficiently large lengths. -/
theorem newman_sqrt :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ mu n ∧ mu n ≤ Real.sqrt n :=
  sqrt_order windows_verified

theorem newman_exponent : exponent = 1/2 := sharp_exponent windows_verified

theorem newman_limit : Tendsto (fun n : ℕ => Real.log (mu n)/Real.log n) atTop (𝓝 (1/2 : ℝ)) :=
  newman_exponent ▸ exponent_limit

/-- A direct formulation with no project notation. -/
theorem exact_length :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ a : Fin n → ℕ, Function.Injective a ∧
        ∀ z : ℂ, ‖z‖ = 1 → c*Real.sqrt n ≤ ‖∑ j, z^(a j)‖ := by
  obtain ⟨c,cp,h⟩ := newman_sqrt
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact ⟨c,cp,N,fun n hn => poly_for_length (hN n hn).1⟩

/-- Real formulation of Hayman–Lingham 7.33. The same constant works
for every sufficiently large number of terms. -/
theorem hayman_square_root :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ a : Fin n → ℕ, Function.Injective a ∧
        ∀ z : ℂ, ‖z‖ = 1 → c*Real.sqrt n ≤ ‖∑ j, z^(a j)‖) ∧
      (∀ a : Fin n → ℝ, Function.Injective a →
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I*(a j:ℂ)*t)‖)^2 ≤ (n:ℝ)-3) ∧
      IsGreatest {m : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I*(a j:ℂ)*t)‖) = m} (mu n) ∧
      c * Real.sqrt n ≤ mu n ∧ mu n ≤ Real.sqrt n := by
  obtain ⟨c,cp,h⟩ := newman_sqrt
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨c,cp,max 5 N,?_⟩
  intro n hn
  have b := hN n (by omega)
  refine ⟨poly_for_length b.1,real_ceiling (by omega),?_,b⟩
  change IsGreatest {m : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧ realMin a = m} (mu n)
  simp only [real_eq];exact mu_spec n

#print axioms OMA.bbmst
#print axioms sign_theorem
#print axioms windows_verified
#print axioms newman_sqrt
#print axioms newman_exponent
#print axioms newman_limit
#print axioms exact_length
#print axioms hayman_square_root
#check exact_length
#check newman_sqrt
#check newman_limit
#check hayman_square_root
#print mu
#print Optimal
#print floorVal
#print height
#print E
end NewmanGeneral
