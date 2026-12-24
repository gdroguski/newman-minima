module

public import ScaleWindow

@[expose] public section

/-! No approximation hypotheses beyond the published sign theorem remain. -/
noncomputable section
namespace NewmanGeneral
open Real Finset Filter Topology

private lemma one_window {n k : ℕ} {δ Δ : ℝ} (dp : 0 < δ) (up : 0 < Δ)
    (flat : ∀ m : ℕ, n ≤ m → ∃ f : ℕ → ℝ,
      (∀ i ≤ m, f i = 1 ∨ f i = -1) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        δ * Real.sqrt m ≤ ‖meanPoly f (range (m+1)) z‖ ∧
        ‖meanPoly f (range (m+1)) z‖ ≤ Δ * Real.sqrt m)
    (big : Big (δ/4) ((δ+Δ)*2^25) k) (lo : k^48 ≤ n) (hi : n < (2*k)^48) :
    Window n (δ/4 * Real.sqrt n) := by
  obtain ⟨N,eq,half⟩ := make_core big lo
  have lower : (k:ℝ)^48 ≤ n := by exact_mod_cast lo
  have upper : (n:ℝ) ≤ 2^48*(k:ℝ)^48 := by
    rw [← mul_pow];exact_mod_cast hi.le
  have k0 : (0:ℝ) < k := by linarith [big.large]
  have np : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) lower
  have Np : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by linarith)
  have su : Real.sqrt (2*N:ℕ) ≤ 2^25*(k:ℝ)^24 := by
    rw [Real.sqrt_le_iff]
    push_cast
    refine ⟨by positivity,?_⟩
    linarith only [upper,eq,pow_nonneg k0.le 42,pow_nonneg k0.le 44,pow_nonneg k0.le 48]
  have mid : Real.sqrt n ≤ Real.sqrt (2*N:ℕ) :=
    Real.sqrt_le_sqrt (by push_cast;exact half)
  have ll : (δ/4)*(k:ℝ)^24 ≤ δ/4 * Real.sqrt n := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.le_sqrt_of_sq_le;rw [← pow_mul];exact lower
  have lu : δ/4 * Real.sqrt n ≤ ((δ+Δ)*2^25)*(k:ℝ)^24 := by
    rw [mul_assoc (δ+Δ)]
    exact mul_le_mul (by linarith) (mid.trans su) (Real.sqrt_nonneg _) (by positivity)
  have params := size_scale (by positivity) (by positivity) big lower upper eq half ll lu
  obtain ⟨f,sg,bd⟩ := flat (2*N) (by exact_mod_cast half)
  apply assemble params f sg
  intro z hz
  obtain ⟨low,high⟩ := bd z hz
  constructor
  · linarith [mul_le_mul_of_nonneg_left mid dp.le]
  · apply high.trans
    rw [mul_assoc (δ+Δ)]
    exact mul_le_mul (by linarith) su (Real.sqrt_nonneg _) (by positivity)

theorem eventually_windows {δ Δ : ℝ} (dp : 0 < δ) (up : 0 < Δ)
    (flat : ∀ᶠ m : ℕ in atTop, ∃ f : ℕ → ℝ,
      (∀ i ≤ m, f i = 1 ∨ f i = -1) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        δ * Real.sqrt m ≤ ‖meanPoly f (range (m+1)) z‖ ∧
        ‖meanPoly f (range (m+1)) z‖ ≤ Δ * Real.sqrt m) :
    ∀ᶠ n : ℕ in atTop, Window n (δ/4 * Real.sqrt n) := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp flat
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (eventually_big (show 0 < δ/4 by positivity) ((δ+Δ)*2^25))
  filter_upwards [eventually_gt_atTop ((2*K)^48),eventually_ge_atTop D] with n hn hd
  obtain ⟨k,_,lo,hi⟩ := power_interval n (by omega)
  have hk : K ≤ k := by
    by_contra! e
    have := Nat.pow_le_pow_left (show 2*k ≤ 2*K by omega) 48
    omega
  exact one_window dp up (fun m e => hD m (hd.trans e)) (hK k hk) lo hi

theorem construct_windows (h : FlatLittlewood) : Windows := by
  obtain ⟨δ,Δ,dp,up,flat⟩ := h
  refine ⟨δ/4,by positivity,eventually_windows dp up ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact flat n hn

theorem littlewood_to_newman (h : FlatLittlewood) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*Real.sqrt n ≤ mu n ∧ mu n ≤ Real.sqrt n) ∧
    exponent = 1/2 :=
  ⟨sqrt_order (construct_windows h),sharp_exponent (construct_windows h)⟩

#print axioms construct_windows
#print axioms littlewood_to_newman
end NewmanGeneral
