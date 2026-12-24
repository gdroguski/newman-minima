module

public import Normalized
public import Synthesis

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Filter Real Topology

/-- The remaining hypothesis is printed below. It is not introduced as an axiom. -/
theorem leading_constant (h : OrientedSynthesis) :
    Tendsto (fun n : ℕ => mu n / Real.sqrt n) atTop (𝓝 1) :=
  limit_given_sparse_waves (wave_family h)

theorem exact_cardinality (h : OrientedSynthesis) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Finset ℕ, A.card = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → (1-ε)*Real.sqrt n ≤ ‖∑ j ∈ A, z^j‖ :=
  exact_length_near_one (wave_family h) he

theorem real_constant (h : OrientedSynthesis) :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} /
        Real.sqrt n) atTop (𝓝 1) :=
  limit_plain (wave_family h)

/-- No constant at least one is a valid eventual lower constant. -/
theorem strict_upper {n : ℕ} (hn : 5 ≤ n) : mu n < Real.sqrt n := by
  have b := optimum_ceiling hn (mu_spec n)
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)),Real.sqrt_nonneg (n:ℝ),mu_nonneg n]

theorem optimal_iff (h : OrientedSynthesis) (c : ℝ) :
    (∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ mu n) ↔ c < 1 := by
  constructor
  · intro l
    obtain ⟨n,lo,hn⟩ := (l.and (eventually_ge_atTop 5)).exists
    by_contra! e
    exact (strict_upper hn).not_ge ((le_mul_of_one_le_left (Real.sqrt_nonneg (n:ℝ)) e).trans lo)
  · intro hc
    filter_upwards [(tendsto_order.mp (leading_constant h)).1 c hc, eventually_gt_atTop 0]
      with n h hn
    exact ((lt_div_iff₀ (by positivity)).mp h).le

#print OrientedSynthesis
#print Seed.Good
#check leading_constant
#check real_constant
#check exact_cardinality
#check optimal_iff
#check unconditional_lower
#check strict_upper
#print axioms leading_constant
#print axioms real_constant
#print axioms exact_cardinality
#print axioms strict_upper
#print axioms optimal_iff
end NewmanGeneral
