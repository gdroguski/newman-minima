module

public import Statements
public import SharpNewman
public import Five.Extras

@[expose] public section

/-! Public results. Each type is checked again against the separate statement file. -/
namespace NewmanMinima
open NewmanGeneral
open Filter
open scoped Topology

theorem linear_degree (x : ℝ) (hx : x < 1) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card = n ∧
      (∀ j ∈ S, j ≤ C*n) ∧ ∀ z : ℂ, ‖z‖ = 1 → x*Real.sqrt n ≤ ‖∑ j ∈ S, z^j‖ := by
  have synthesis := FiniteWave.from_arcs (FiniteWave.join_of_bounds Osc.arc_bounds)
  let c := (max 0 x+1)/2
  have ml : max 0 x < 1 := max_lt zero_lt_one hx
  have cp : 0 < c := by unfold c;linarith [le_max_left (0:ℝ) x]
  have cu : c < 1 := by unfold c;linarith
  have xc : x < c := by unfold c;linarith [le_max_right (0:ℝ) x]
  have hp : 0 < 2*(1-c^2) := by nlinarith
  obtain ⟨Q,hQ⟩ := exists_nat_gt (1/(2*(1-c^2)))
  obtain ⟨q,hq,w⟩ := wave_family synthesis Q
  have qp : 0 < q := by omega
  have h' : 1/(2*(1-c^2)) < q := hQ.trans (by exact_mod_cast hq)
  have h : 2*c^2*q < 2*(q:ℝ)-1 := by rw [div_lt_iff₀ hp] at h';linarith
  obtain ⟨C,hC⟩ := linear_lower qp cp cu.le (wave_bias colorLaw qp w cp h) xc
  exact ⟨C,hC⟩

example : Challenge.linear_degree := linear_degree
#print axioms linear_degree

theorem newman_limit :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r} /
        Real.sqrt n) atTop (𝓝 1) :=
  Sharp.newman_limit

example : Challenge.newman_limit := newman_limit
#print axioms newman_limit

theorem exact_length (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Finset ℕ, A.card = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → (1-ε)*Real.sqrt n ≤ ‖∑ j ∈ A, z^j‖ :=
  Sharp.exact_length ε he

example : Challenge.exact_length := exact_length
#print axioms exact_length

theorem degree_criterion (D : ℕ → ℕ) :
    (∀ c : ℝ, c < 1 → ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card=n ∧
      (∀ j ∈ S, j ≤ D n) ∧ ∀ z : ℂ, ‖z‖=1 → c*Real.sqrt n ≤ ‖∑ j ∈ S,z^j‖)
    ↔ Tendsto (fun n : ℕ => (D n:ℝ) / n) atTop atTop :=
  Sharp.degree_criterion D

example : Challenge.degree_criterion := degree_criterion
#print axioms degree_criterion

theorem finite_obstruction (n d : ℕ) (S : Finset ℕ) (c : ℝ) :
    0 < n → S.card = n → (∀ j ∈ S, j ≤ d) → 0 ≤ c →
    (∀ z : ℂ, ‖z‖ = 1 → c*Real.sqrt n ≤ ‖∑ j ∈ S, z^j‖) →
      (n:ℝ) - 1 ≤ d * (1-c^2) :=
  fun hn hs hd hc h => degree_obstruction hn hs hd hc h

example : Challenge.finite_obstruction := finite_obstruction
#print axioms finite_obstruction

theorem optimal_constant (c : ℝ) :
    (∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ sSup {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r}) ↔ c < 1 := by
  simp_rw [Osc.natural_optimum]
  exact Sharp.optimal_constant c

example : Challenge.optimal_constant := optimal_constant
#print axioms optimal_constant

theorem same_maximum (n : ℕ) :
    ∃ m : ℝ, IsGreatest {r : ℝ | ∃ S : Finset ℕ, S.card = n ∧
        (⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖) = r} m ∧
      IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} m := by
  refine ⟨mu n, Osc.optimum n, ?_⟩
  change IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧ realMin a = r} (mu n)
  simp only [real_eq]
  exact mu_spec n

example : Challenge.same_maximum := same_maximum
#print axioms same_maximum

theorem real_frequency_limit :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} /
        Real.sqrt n) atTop (𝓝 1) :=
  Sharp.real_frequency_limit

example : Challenge.real_frequency_limit := real_frequency_limit
#print axioms real_frequency_limit

theorem five_witness (a : Fin 5 → ℕ) (ha : Function.Injective a) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(a j)‖ ≤ 1 ∧
      ∃ i j : Fin 5, a j < a i ∧ z^(a i - a j) = -1 ∧ z^(2*(a i - a j)) = 1 :=
  Newman.newman_root a ha

example : Challenge.five_witness := five_witness
#print axioms five_witness

theorem five_maximum :
    IsGreatest {m : ℝ | ∃ a : Fin 5 → ℕ, Function.Injective a ∧
      IsLeast {r : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(a j)‖ = r} m} 1 :=
  Newman.mu_five

example : Challenge.five_maximum := five_maximum
#print axioms five_maximum

theorem five_real :
    IsGreatest {m : ℝ | ∃ a : Fin 5 → ℝ, Function.Injective a ∧
      (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = m} 1 :=
  Newman.hayman_five

example : Challenge.five_real := five_real
#print axioms five_real

theorem five_example (z : ℂ) (hz : ‖z‖ = 1) :
    1 ≤ ‖1 + z + z^2 + z^6 + z^9‖ ∧
      (‖1 + z + z^2 + z^6 + z^9‖ = 1 ↔ z = -1) :=
  ⟨Newman.example_lower hz, Newman.equality_point hz⟩

example : Challenge.five_example := five_example
#print axioms five_example

end NewmanMinima
