module

public import SquareRoot

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Filter Finset Real Topology

/-- The explicit lower constant from the large-degree part of the sign proof. -/
theorem signed_eventual :
    ∀ᶠ m : ℕ in atTop, ∃ f : ℕ → ℝ, (∀ i ≤ m, f i = 1 ∨ f i = -1) ∧
      ∀ z : ℂ, ‖z‖=1 →
        (1/2^163)*Real.sqrt m ≤ ‖meanPoly f (range (m+1)) z‖ ∧
        ‖meanPoly f (range (m+1)) z‖ ≤ 2^13 * Real.sqrt m := by
  filter_upwards [Erdos228.eventually_flat_of_eventually_centered
    Erdos228.eventuallyCenteredPaired] with m hm
  obtain ⟨P,⟨degree,sign⟩,bound⟩ := hm
  let f (i : ℕ) := (P.coeff i).re
  refine ⟨f,?_,?_⟩
  · intro i hi
    rcases sign i hi with e|e <;> simp [f,e]
  · intro z hz
    have eq : meanPoly f (range (m+1)) z = P.eval z := by
      rw [Polynomial.eval_eq_sum_range' (n:=m+1) (by
        rw [Polynomial.natDegree_eq_of_degree_eq_some degree];omega)]
      unfold meanPoly
      apply sum_congr rfl
      intro i hi
      have l := Nat.le_of_lt_succ (mem_range.mp hi)
      rcases sign i l with e|e <;> simp [f,e]
    rw [eq]; exact bound z hz

theorem explicit_sqrt :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n / 2^167 ≤ mu n := by
  filter_upwards [eventually_windows (by norm_num) (by norm_num) signed_eventual,
    eventually_gt_atTop 0] with n hw hn
  have b := window_bound (by positivity) hw
  convert b using 1
  ring

theorem explicit_polynomial :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ a : Fin n → ℕ, Function.Injective a ∧
      ∀ z : ℂ, ‖z‖ = 1 → Real.sqrt n / 2^167 ≤ ‖∑ j, z^(a j)‖ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp explicit_sqrt
  exact ⟨N,fun n h => poly_for_length (hN n h)⟩

#print axioms explicit_sqrt
#print axioms explicit_polynomial
#check explicit_sqrt
#check explicit_polynomial
end NewmanGeneral
