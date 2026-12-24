module

public import BiasScales

@[expose] public section
namespace NewmanGeneral
open Real
noncomputable section

variable {a B : ℝ} {K k n N : ℕ}

theorem linear_size (ap : 0 < a) (bp : 0 < B) (big : Big a B k)
    (ab : a ≤ B) (base : Big a B K) (le : K ≤ k)
    (low : (k:ℝ)^48 ≤ n) (up : (n:ℝ) ≤ 2^48*(k:ℝ)^48)
    (eq : (N:ℝ)+(k:ℝ)^42+2*(k:ℝ)^44=n) (half : (n:ℝ) ≤ 2*N) :
    SizeData n N (k^42) (K^2*k^48) (K^2*k^16) (k^192) (a*(k:ℝ)^24) (B*(k:ℝ)^24)
      (1/((K:ℝ)*k^48)) (1/((K:ℝ)^2*k^4)) (1/(k:ℝ)^23) := by
  have K100 : (2:ℝ)^48 + 100 ≤ K := base.large
  have Kp : (0:ℝ) < K := by linarith
  have K1 : (1:ℝ) ≤ K := by linarith
  have kl : (K:ℝ) ≤ k := by exact_mod_cast le
  have kp : (0:ℝ) < k := by linarith
  have k1 : (1:ℝ) ≤ k := by linarith
  have kn : 0 < k := by exact_mod_cast kp
  have q : (n:ℝ) ≤ (K:ℝ)^2*k^48 := up.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [K100]) (by positivity))
  have p := size_scale ap bp big low up eq half (l:=a*(k:ℝ)^24) le_rfl
    (mul_le_mul_of_nonneg_right ab (by positivity))
  have old := p.arcs
  have M : (K:ℝ)^2*k^48 ≤ (k:ℝ)^50 := by
    rw [show (k:ℝ)^50=(k:ℝ)^2*(k:ℝ)^48 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Kp.le kl 2) (by positivity)
  have cut_eq : cut (K^2*k^48) (K^2*k^16) = cut (k^50) (k^18) := by
    unfold cut angle
    push_cast;field_simp;ring
  have dsmall : 1/((K:ℝ)*k^48) ≤ 1/(k:ℝ)^32 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_right₀ k1 (by decide : 32 ≤ 48)).trans
      (le_mul_of_one_le_left (by positivity) K1)
  have md : (↑(K^2*k^48:ℕ):ℝ)*(1/((K:ℝ)*k^48))=K := by
    push_cast;field_simp
  have far0 : 1/(k:ℝ)^32 ≤ cut (K^2*k^48) (K^2*k^16) - 1/((K:ℝ)*k^48) := by
    rw [cut_eq,cut_scale kn]
    have z : 2/(k:ℝ)^32 ≤ 2*π/(k:ℝ)^32 :=
      div_le_div_of_nonneg_right (by linarith [pi_gt_three]) (by positivity)
    linarith only [dsmall,z,show (2:ℝ)/(k:ℝ)^32=1/(k:ℝ)^32+1/(k:ℝ)^32 by ring]
  have data : Arcs N (k^42) (K^2*k^48) (K^2*k^16) (a*(k:ℝ)^24) (B*(k:ℝ)^24)
      (1/((K:ℝ)*k^48)) := by
    refine ⟨old.wp,?_,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right kn (by decide)),
      old.lp,old.la,by positivity,?_,by rw [md];exact K1,?_,old.ctrsize,?_,
      lt_of_lt_of_le (by positivity) far0,?_,?_,?_⟩
    · have h : (k:ℝ)^42 ≤ (K:ℝ)^2*k^48 := (pow_le_pow_right₀ k1 (by decide : 42 ≤ 48)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ K1))
      exact_mod_cast h
    · exact dsmall.trans ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact one_le_pow₀ k1))
    · push_cast
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
      linarith [mul_le_mul_of_nonneg_right (show (2:ℝ)^48 ≤ K by linarith) (pow_nonneg kp.le 48),
        pow_nonneg kp.le 44]
    · rw [cut_eq,cut_scale kn]
      have x : (100:ℝ) ≤ (k:ℝ)^32 := (show (100:ℝ) ≤ k by linarith).trans (grow_pow k1 (by decide))
      have l₁ : 2*π/(k:ℝ)^32 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [pi_lt_four])
      have l₂ : 1/(k:ℝ)^32 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith [pi_gt_three]
    · push_cast
      apply le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) far0 2)
          (show 0 ≤ (k:ℝ)^42 by positivity)))
      field_simp
      nlinarith [big.far,mul_le_mul_of_nonneg_left (grow_pow k1 (by decide : 1 ≤ 2)) ap.le]
    · rw [md]
      field_simp;linarith only [base.er]
    · have u : (N:ℝ) ≤ 2^48*(k:ℝ)^48 := by linarith [pow_nonneg kp.le 42,pow_nonneg kp.le 44]
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
        (show 0 ≤ (4*Real.exp 1+2)*(B*(k:ℝ)^24) by positivity)) (by positivity))
      field_simp;linarith only [base.var]
  have small : 1/((K:ℝ)^2*k^4) ≤ 1/(k:ℝ)^4 :=
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ K1))
  have rc : (1/((K:ℝ)^2*k^4))*(↑(K^2*k^48:ℕ):ℝ)=(k:ℝ)^44 := by push_cast;field_simp
  have pad : B*(k:ℝ)^24 + 1/2 ≤ (k:ℝ)^44 := by
    have t : 12*B ≤ (k:ℝ)^20 := big.av.trans (grow_pow k1 (by decide))
    linarith only [mul_le_mul_of_nonneg_right t (pow_nonneg kp.le 24),
      one_le_pow₀ (n:=44) k1]
  have nM : n ≤ K^2*k^48 := by exact_mod_cast q
  refine ⟨data,p.np,?_,by positivity,?_,?_,?_,?_,by omega,p.jp,p.small,p.sp,p.ss,?_,?_⟩
  · have u : (N:ℝ)+2*(k:ℝ)^42 ≤ n := by linarith [pow_nonneg kp.le 44,pow_le_pow_right₀ k1 (by decide : 42 ≤ 44)]
    exact le_trans (by exact_mod_cast u) nM
  · exact small.trans (one_div_le_one_div_of_le (by norm_num) ((show (16:ℝ) ≤ k by linarith).trans
      (grow_pow k1 (by decide))))
  · rw [rc];push_cast;linarith
  · rw [mul_assoc 3,rc];push_cast;linarith
  · push_cast
    field_simp
    have u : 12*B ≤ (k:ℝ)^2 := big.av.trans (grow_pow k1 (by decide))
    linarith only [mul_le_mul u (pow_le_pow_left₀ Kp.le kl 2) (by positivity) (by positivity)]
  · push_cast
    have v : (1/(k:ℝ)^23)^2*((2*((K:ℝ)^2*k^48)+1)*(8*(1/((K:ℝ)^2*k^4)))+4*k^42) ≤ 1 := by
      have t : ((K:ℝ)^2*k^48)*(1/((K:ℝ)^2*k^4))=(k:ℝ)^44 := by field_simp
      have u : 1/((K:ℝ)^2*k^4) ≤ (k:ℝ)^44 :=
        small.trans ((one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ k1)).trans
          (by simpa using one_le_pow₀ (n:=44) k1))
      have w : (2*((K:ℝ)^2*k^48)+1)*(8*(1/((K:ℝ)^2*k^4)))+4*k^42 ≤ 28*(k:ℝ)^44 := by
        linarith only [t,u,pow_le_pow_right₀ k1 (by decide : 42 ≤ 44)]
      apply le_trans (mul_le_mul_of_nonneg_left w (by positivity))
      field_simp
      nlinarith
    apply lt_of_le_of_lt _ (big.price.trans_le (Real.exp_le_exp.mpr (by field_simp;linarith)))
    apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr v) (by positivity))
    rw [mul_assoc (Real.exp 1)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · apply le_trans _ p.grid
    have z : K^2*k^48 ≤ k^50 := by exact_mod_cast M
    gcongr

end
end NewmanGeneral
