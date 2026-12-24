module

public import DegreeLimit
public import Constant

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Filter Real

theorem degree_iff (h : OrientedSynthesis) (D : ℕ → ℕ) :
    Saturates D ↔ Tendsto (fun n : ℕ => (D n:ℝ) / n) atTop atTop :=
  ⟨unbounded_density D,sufficient_density colorLaw h D⟩

theorem unconditional_linear {x : ℝ} (h : x < Real.sqrt 2 / (2:ℝ)^164) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card = n ∧
       (∀ i ∈ S, i ≤ C*n) ∧ ∀ z : ℂ, ‖z‖=1 → x*Real.sqrt n ≤ ‖∑ j ∈ S,z^j‖ :=
  linear_lower (by decide : 0 < 1) (by positivity)
    (by have u : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
        rw [div_le_iff₀ (by positivity)]; linarith) signed_blocks h

#print Saturates
#check degree_iff
#check unconditional_linear
#print axioms degree_iff
#print axioms unconditional_linear
end NewmanGeneral
