module

public import Assembly

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Real Filter

/-- k is the lower endpoint of the 48th-power interval containing n. -/
theorem power_interval (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ k^48 ≤ n ∧ n < (2*k)^48 := by
  have ex : ∃ j : ℕ, n < j^48 := ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_self_pow (by decide) _)⟩
  have e := Nat.find_spec ex
  have ne : Nat.find ex ≠ 0 := by intro h;rw [h] at e;norm_num at e
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero ne
  rw [ek] at e
  have kp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega] at e
    norm_num at e;omega
  exact ⟨k,kp,le_of_not_gt (Nat.find_min ex (by omega : k < Nat.find ex)),
    e.trans_le (Nat.pow_le_pow_left (by omega) _)⟩

lemma grow_pow {k : ℝ} (h : 1 ≤ k) {p : ℕ} (e : 1 ≤ p) : k ≤ k^p := by
  simpa only [pow_one] using pow_le_pow_right₀ h e

lemma cut_scale {k : ℕ} (hk : 0 < k) :
    cut (k^50) (k^18) = 2*π/(k:ℝ)^32 := by
  unfold cut angle
  push_cast
  field_simp
  ring

/-- A finite checklist depending only on the two constants of the sign theorem. -/
structure Big (a B : ℝ) (k : ℕ) : Prop where
  large : (2:ℝ)^48 + 100 ≤ k
  av : 12*B ≤ k
  er : 3072*B ≤ a*(k:ℝ)
  far : 256 ≤ a*(k:ℝ)
  var : 8*(4*Real.exp 1+2)*B*2^48 ≤ a*(k:ℝ)
  price : Real.exp 1 * (4*(2^48:ℝ)^4) * (k:ℝ)^192 < Real.exp ((k:ℝ)*(a/32))

lemma eventually_big {a : ℝ} (ap : 0 < a) (B : ℝ) : ∀ᶠ k : ℕ in atTop, Big a B k := by
  have nat : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have mul := Tendsto.const_mul_atTop ap nat
  have e : 1 < Real.exp (a/32) := Real.one_lt_exp_iff.mpr (by positivity)
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 192 e).const_mul
    (Real.exp 1*(4*(2^48:ℝ)^4))
  rw [mul_zero] at lim
  filter_upwards [nat.eventually (eventually_ge_atTop (2^48+100)),
    nat.eventually (eventually_ge_atTop (12*B)),mul.eventually (eventually_ge_atTop (3072*B)),
    mul.eventually (eventually_ge_atTop 256),
    mul.eventually (eventually_ge_atTop (8*(4*Real.exp 1+2)*B*2^48)),
    lim.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with k h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_⟩
  rw [Real.exp_nat_mul]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h₆
  exact h₆

variable {a B l : ℝ} {k N : ℕ}

lemma scaled_arcs (ap : 0 < a) (bp : 0 < B) (big : Big a B k)
    (nu : (N:ℝ)+(k:ℝ)^42 ≤ 2^48*(k:ℝ)^48)
    (nl : (k:ℝ)^48 ≤ 2*N) (ll : a*(k:ℝ)^24 ≤ l) (lu : l ≤ B*(k:ℝ)^24) :
    Arcs N (k^42) (k^50) (k^18) l (B*(k:ℝ)^24) (1/(k:ℝ)^49) := by
  have k100 : (100:ℝ) ≤ k := by linarith [big.large]
  have k1 : (1:ℝ) ≤ k := by linarith
  have kp : (0:ℝ) < k := by linarith
  have kn : 0 < k := by exact_mod_cast kp
  have ce : 1/(k:ℝ)^32 ≤ cut (k^50) (k^18) - 1/(k:ℝ)^49 := by
    rw [cut_scale kn]
    have w : 1/(k:ℝ)^49 ≤ 1/(k:ℝ)^32 := by
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ k1 (by decide))
    have z : 2/(k:ℝ)^32 ≤ 2*π/(k:ℝ)^32 :=
      div_le_div_of_nonneg_right (by linarith [pi_gt_three]) (by positivity)
    linarith only [w,z,show (2:ℝ)/(k:ℝ)^32=1/(k:ℝ)^32+1/(k:ℝ)^32 by ring]
  have lp : 0 < l := lt_of_lt_of_le (by positivity) ll
  refine ⟨by positivity, Nat.pow_le_pow_right kn (by decide), Nat.pow_le_pow_right kn (by decide),
    lp,lu,by positivity,one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ k1) |>.trans
      (by norm_num),?_,?_,?_,?_,lt_of_lt_of_le (by positivity) ce,?_,?_,?_⟩
  · push_cast
    field_simp
    exact k1
  · push_cast
    have q : (2:ℝ)^48 ≤ k := by linarith [big.large]
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact nu.trans (by rw [show (k:ℝ)^49=(k:ℝ)*(k:ℝ)^48 by ring]
                       exact mul_le_mul_of_nonneg_right q (by positivity))
  · have u : 16*B ≤ (k:ℝ)^24 := le_trans (by nlinarith [big.av]) (pow_le_pow_right₀ k1 (by decide : 2 ≤ 24))
    nlinarith only [nu,nl,lu,mul_le_mul_of_nonneg_right u (show 0 ≤ (k:ℝ)^24 by positivity),
      pow_nonneg kp.le 48]
  · rw [cut_scale kn]
    have x : (100:ℝ) ≤ (k:ℝ)^32 := k100.trans (grow_pow k1 (by decide))
    have y : (100:ℝ) ≤ (k:ℝ)^49 := k100.trans (grow_pow k1 (by decide))
    have l₁ : 2*π/(k:ℝ)^32 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [pi_lt_four])
    have l₂ : 1/(k:ℝ)^49 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [pi_gt_three]
  · push_cast
    apply le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ce 2)
        (show 0 ≤ (k:ℝ)^42 by positivity)))
    apply le_trans _ (div_le_div_of_nonneg_right ll (by norm_num : (0:ℝ) ≤ 8))
    field_simp
    nlinarith [big.far,mul_le_mul_of_nonneg_left (grow_pow k1 (by decide : 1 ≤ 2)) ap.le]
  · push_cast
    apply le_trans _ (div_le_div_of_nonneg_right ll (by norm_num : (0:ℝ) ≤ 8))
    field_simp
    linarith only [big.er]
  · apply le_trans _ (div_le_div_of_nonneg_right ll (by norm_num : (0:ℝ) ≤ 8))
    have n : (N:ℝ) ≤ 2^48*(k:ℝ)^48 := by linarith [pow_nonneg kp.le 42]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n
      (show 0 ≤ (4*Real.exp 1+2)*(B*(k:ℝ)^24) by positivity)) (by positivity))
    field_simp
    linarith only [big.var]

#print axioms scaled_arcs
end NewmanGeneral
