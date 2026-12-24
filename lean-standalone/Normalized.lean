module

public import OptimalRatio
public import VerifiedColor
public import ExplicitSqrt

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Real Filter Topology

theorem limit_given_sparse_waves (h : SparseWaves) :
    Tendsto (fun n : ℕ => mu n / Real.sqrt n) atTop (𝓝 1) :=
  ratio_of_waves colorLaw h

theorem limit_plain (h : SparseWaves) :
    Tendsto (fun n : ℕ =>
      sSup {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} /
        Real.sqrt n) atTop (𝓝 1) := by
  have eq (n : ℕ) : sSup {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
      (⨅ t : ℝ, ‖∑ j, Complex.exp (Complex.I * (a j:ℂ) * t)‖) = r} = mu n := by
    apply IsGreatest.csSup_eq
    change IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧ realMin a = r} (mu n)
    simp only [real_eq]
    exact mu_spec n
  simp_rw [eq]
  exact limit_given_sparse_waves h

theorem exact_length_near_one (h : SparseWaves) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A : Finset ℕ, A.card = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → (1-ε)*Real.sqrt n ≤ ‖∑ j ∈ A, z^j‖ := by
  have b := (tendsto_order.mp (limit_given_sparse_waves h)).1 (1-ε) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (b.and (eventually_gt_atTop 0))
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨a,ha,low⟩ := mu_support n
  obtain ⟨v,np⟩ := hN n hn
  exact ⟨a,ha,fun z hz => (le_of_lt ((lt_div_iff₀ (by positivity)).mp v)).trans (low z hz)⟩

/-- A stronger unconditional asymptotic lower constant via the included signed proof. -/
theorem signed_blocks : Bias 1 (Real.sqrt 2 / (2:ℝ)^164) := by
  refine ⟨2^14,by norm_num,?_⟩
  have odd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=fun i => i) (fun i => by omega) tendsto_id
  filter_upwards [odd.eventually signed_eventual] with N h
  obtain ⟨f,s,hf⟩ := h
  refine ⟨f,by norm_num;exact s,?_⟩
  intro z hz
  obtain ⟨lo,hi⟩ := hf z hz
  have a : Real.sqrt N ≤ Real.sqrt (2*N:ℕ) := Real.sqrt_le_sqrt (by exact_mod_cast (show N≤2*N by omega))
  have b : Real.sqrt (2*N:ℕ) ≤ 2*Real.sqrt N := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)];push_cast;linarith
  norm_num at a b lo hi ⊢
  constructor <;> linarith

theorem unconditional_lower {x : ℝ} (h : x < Real.sqrt 2 / (2:ℝ)^164) :
    ∀ᶠ n : ℕ in atTop, x < mu n / Real.sqrt n :=
  ratio_from_blocks (by decide : 0 < 1) (by positivity)
    (by have u : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
        rw [div_le_iff₀ (by positivity)]; linarith) signed_blocks h

#print axioms colorLaw
#print axioms unconditional_lower
#print axioms limit_plain
#print axioms exact_length_near_one
#print Wave
#print SparseWaves
#check limit_plain
#check exact_length_near_one
#check unconditional_lower
end NewmanGeneral
