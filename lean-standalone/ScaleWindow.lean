module

public import ScaleArcs

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Real Filter
variable {a B l : ℝ} {k N n : ℕ}

lemma cost_scale (_ap : 0 < a) (big : Big a B k) (ll : a*(k:ℝ)^24 ≤ l) :
    Real.exp ((1/(k:ℝ)^23)^2*((2*k^50+1)*(8*(1/(k:ℝ)^6))+4*k^42)) *
      (4*(k:ℝ)^192) < Real.exp ((1/(k:ℝ)^23)*(l/32)) := by
  have k100 : (100:ℝ) ≤ k := by linarith [big.large]
  have k1 : (1:ℝ) ≤ k := by linarith
  have kp : (0:ℝ) < k := by linarith
  have v : (1/(k:ℝ)^23)^2*((2*k^50+1)*(8*(1/(k:ℝ)^6))+4*k^42) ≤ 1 := by
    field_simp
    have e : 100*(k:ℝ)^50 ≤ (k:ℝ)^52 := by
      rw [show (k:ℝ)^52 = (k:ℝ)^2 * k^50 by ring]
      exact mul_le_mul_of_nonneg_right (k100.trans (grow_pow k1 (by decide))) (by positivity)
    linarith only [e,pow_le_pow_right₀ k1 (by decide : 48 ≤ 50),one_le_pow₀ (n:=50) k1]
  have low : (k:ℝ)*(a/32) ≤ 1/(k:ℝ)^23*(l/32) := by
    field_simp;linarith
  apply lt_of_le_of_lt _ (big.price.trans_le (Real.exp_le_exp.mpr low))
  apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr v) (by positivity))
  rw [mul_assoc (Real.exp 1)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma size_scale (ap : 0 < a) (bp : 0 < B) (big : Big a B k)
    (low : (k:ℝ)^48 ≤ n) (up : (n:ℝ) ≤ 2^48*(k:ℝ)^48)
    (eq : (N:ℝ)+(k:ℝ)^42+2*(k:ℝ)^44=n) (half : (n:ℝ) ≤ 2*N)
    (ll : a*(k:ℝ)^24 ≤ l) (lu : l ≤ B*(k:ℝ)^24) :
    SizeData n N (k^42) (k^50) (k^18) (k^192) l (B*(k:ℝ)^24)
      (1/(k:ℝ)^49) (1/(k:ℝ)^6) (1/(k:ℝ)^23) := by
  have k100 : (100:ℝ) ≤ k := by linarith [big.large]
  have k1 : (1:ℝ) ≤ k := by linarith
  have kp : (0:ℝ) < k := by linarith
  have kn : 0 < k := by exact_mod_cast kp
  have nlow : (0:ℝ) < n := lt_of_lt_of_le (by positivity) low
  have Np : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have q : (n:ℝ) ≤ (k:ℝ)^50 := by
    apply up.trans
    have z : (2:ℝ)^48 ≤ (k:ℝ)^2 := (show (2:ℝ)^48 ≤ k by linarith [big.large]).trans
      (grow_pow k1 (by decide))
    apply le_trans (mul_le_mul_of_nonneg_right z (pow_nonneg kp.le 48))
    exact le_of_eq (by ring)
  have rc : (1/(k:ℝ)^6)*(k:ℝ)^50=(k:ℝ)^44 := by field_simp
  have pad : B*(k:ℝ)^24 + 1/2 ≤ (k:ℝ)^44 := by
    have t : 12*B ≤ (k:ℝ)^20 := big.av.trans (grow_pow k1 (by decide))
    linarith only [mul_le_mul_of_nonneg_right t (pow_nonneg kp.le 24),
      one_le_pow₀ (n:=44) k1]
  have strong : 256 ≤ l :=
    (big.far.trans (mul_le_mul_of_nonneg_left (grow_pow k1 (by decide : 1 ≤ 24)) ap.le)).trans ll
  have w : (k:ℝ)^42 ≤ (k:ℝ)^44 := pow_le_pow_right₀ k1 (by decide)
  have nu : (N:ℝ)+(k:ℝ)^42 ≤ 2^48*(k:ℝ)^48 := by linarith [pow_nonneg kp.le 44]
  refine ⟨scaled_arcs ap bp big nu (low.trans half) ll lu,Np,?_,by positivity,?_,?_,?_,?_,?_,
    by positivity,?_,by positivity,?_,?_,?_⟩
  · have hn : (N:ℝ)+2*(k:ℝ)^42 ≤ (k:ℝ)^50 := by linarith
    exact_mod_cast hn
  · exact one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith : 16 ≤ (k:ℝ))
      (grow_pow k1 (by decide)))
  · push_cast;rw [rc];linarith
  · push_cast; rw [mul_assoc 3,rc];linarith
  · push_cast
    field_simp
    linarith [big.av,grow_pow k1 (by decide : 1 ≤ 2)]
  · have u : n ≤ k^50 := by exact_mod_cast q
    omega
  · push_cast; rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_four,k100.trans (grow_pow k1 (by decide : 1 ≤ 192))]
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ k1
  · push_cast; exact cost_scale ap big ll
  · push_cast
    have v := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right q (show 0 ≤ 2*(k:ℝ)^50 by positivity))
      (show 0 ≤ 4*π/(k:ℝ)^192 by positivity)
    apply le_trans v
    field_simp
    nlinarith [Real.pi_lt_four,one_le_pow₀ (n:=92) k1]

theorem make_core (big : Big a B k) (low : k^48 ≤ n) :
    ∃ N : ℕ, (N:ℝ)+(k:ℝ)^42+2*(k:ℝ)^44=n ∧ (n:ℝ) ≤ 2*N := by
  have kn : 100 ≤ k := by exact_mod_cast (show (100:ℝ) ≤ k by linarith [big.large])
  have kp : 0 < k := by omega
  have a1 := Nat.pow_le_pow_right kp (by decide : 42 ≤ 44)
  have a2 : 6*k^44 ≤ k^48 := by
    rw [show k^48 = k^4*k^44 by ring]
    exact Nat.mul_le_mul_right _ (le_trans (by omega : 6 ≤ k) (Nat.le_self_pow (by decide) k))
  refine ⟨n-(k^42+2*k^44),?_,?_⟩
  · exact_mod_cast (show n-(k^42+2*k^44)+k^42+2*k^44=n by omega)
  · exact_mod_cast (show n ≤ 2*(n-(k^42+2*k^44)) by omega)

#print axioms size_scale
end NewmanGeneral
