module

public import Bridge

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Filter Real Topology

/-- Conversion between the finite-index version used by the sign theorem
and the shifted range used in the Newman construction. -/
theorem finite_signs_imply_flat
    (input : ∃ δ Δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ ε : Fin (n+1) → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ z : ℂ, ‖z‖ = 1 →
          δ * Real.sqrt n ≤ ‖∑ i, (ε i:ℂ)*z^i.val‖ ∧
          ‖∑ i, (ε i:ℂ)*z^i.val‖ ≤ Δ * Real.sqrt n) : FlatLittlewood := by
  obtain ⟨δ,Δ,dp,lt,h⟩ := input
  refine ⟨δ,Δ,dp,dp.trans lt,?_⟩
  intro n hn
  obtain ⟨ε,sg,bd⟩ := h n hn
  let f (i : ℕ) : ℝ := if hi : i < n+1 then (ε ⟨i,hi⟩:ℝ) else 0
  refine ⟨f,?_,?_⟩
  · intro i hi
    have e : i < n+1 := by omega
    unfold f
    rw [dite_eq_left e]
    rcases sg ⟨i,e⟩ with r|r <;> simp [r]
  · intro z hz
    rw [← Fin.sum_univ_eq_sum_range (fun i => (f i:ℂ)*z^i)]
    have ev (i : Fin (n+1)) : (↑(f i.val):ℂ) = ε i := by
      unfold f;rw [dite_eq_left i.isLt]; simp
    simpa only [ev] using bd z hz

theorem poly_for_length {n : ℕ} {r : ℝ} (h : r ≤ mu n) :
    ∃ a : Fin n → ℕ, Function.Injective a ∧ ∀ z : ℂ, ‖z‖ = 1 → r ≤ ‖∑ j, z^(a j)‖ := by
  obtain ⟨v,hv,m⟩ := (mu_spec n).1
  obtain ⟨g,ig,b⟩ := integer_dominates v hv
  refine ⟨g,ig,?_⟩
  intro z hz
  rw [← m] at h
  exact h.trans (b.trans ((circle_min g).2 ⟨z,hz,rfl⟩))

end NewmanGeneral
