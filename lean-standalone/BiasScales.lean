module

public import BiasTransfer

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Filter Real Topology

variable {q k n N : ℕ} {a c B : ℝ}

lemma root_cost (qp : 0 < q) (kn : 0 < k)
    (lo : (k:ℝ)^48 ≤ q*(n:ℝ)) (eq : (N:ℝ)+(k:ℝ)^42+2*(k:ℝ)^44=q*(n:ℝ)) :
    (k:ℝ)^24 ≤ q*Real.sqrt n ∧
    q*Real.sqrt n - 2*q*(k:ℝ)^22 ≤ Real.sqrt ((q:ℝ)*N) ∧
    Real.sqrt ((q:ℝ)*N) ≤ q*Real.sqrt n := by
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qp
  have kp : (1:ℝ) ≤ k := by exact_mod_cast kn
  have nk : (0:ℝ) ≤ n := by positivity
  have q2 : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
  have ee : ((q:ℝ)*Real.sqrt n)^2 = (q:ℝ)^2*n := by rw [mul_pow,Real.sq_sqrt nk]
  have nn : (N:ℝ) ≤ q*(n:ℝ) := by
    linarith [pow_nonneg (by positivity : 0 ≤ (k:ℝ)) 42, pow_nonneg (by positivity : 0 ≤ (k:ℝ)) 44]
  have w : (k:ℝ)^42 ≤ (k:ℝ)^44 := pow_le_pow_right₀ kp (by decide)
  have f : (q:ℝ)^2*n ≤ q*(N:ℝ)+ (2*q*(k:ℝ)^22)^2 := by
    have d : (q:ℝ)*n ≤ N+4*(k:ℝ)^44 := by linarith [pow_nonneg (by positivity : 0 ≤ (k:ℝ)) 44]
    linarith only [mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ q by positivity),
      mul_le_mul_of_nonneg_right q2 (show (0:ℝ) ≤ (k:ℝ)^44 by positivity)]
  refine ⟨le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) ?_,?_,?_⟩
  · rw [ee,← pow_mul]
    exact lo.trans (mul_le_mul_of_nonneg_right q2 nk)
  · rw [sub_le_iff_le_add]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [ee,add_sq,Real.sq_sqrt (by positivity)]
    exact f.trans (by linarith [show (0:ℝ) ≤ 2*Real.sqrt ((q:ℝ)*N)*(2*q*(k:ℝ)^22) by positivity])
  · apply Real.sqrt_le_iff.mpr
    rw [ee]
    refine ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left nn (show (0:ℝ) ≤ q by positivity)]

lemma bias_cost (qp : 0 < q) (ap : 0 < a) (big : Big a B k) (cp : 0 < c) (cu : c ≤ 1)
    (lo : (k:ℝ)^48 ≤ q*(n:ℝ)) (eq : (N:ℝ)+(k:ℝ)^42+2*(k:ℝ)^44=q*(n:ℝ)) :
    (c-12*q*a)*Real.sqrt n ≤
      (1/2-4*(1/(k:ℝ)^6))*(2*c*Real.sqrt ((q:ℝ)*N))/q - 2*(a*(k:ℝ)^24) := by
  have k1 : (1:ℝ) ≤ k := by linarith [big.large]
  have kp : (0:ℝ) < k := by linarith
  have qr : (0:ℝ) < q := by positivity
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qp
  obtain ⟨small,left,right⟩ := root_cost qp (by exact_mod_cast kp) lo eq
  have ra : 1/(k:ℝ)^6 ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    linarith [big.far,mul_le_mul_of_nonneg_left (grow_pow k1 (by decide : 1 ≤ 6)) ap.le]
  have loss : (k:ℝ)^22 ≤ a*(k:ℝ)^24 := by
    have h : 1 ≤ a*(k:ℝ)^2 := by
      linarith [big.far,mul_le_mul_of_nonneg_left (grow_pow k1 (by decide : 1 ≤ 2)) ap.le]
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg kp.le 22)]
  let X := Real.sqrt ((q:ℝ)*N)
  let Y := Real.sqrt n
  have xp : 0 ≤ X := by unfold X; positivity
  have yp : 0 ≤ Y := by unfold Y; positivity
  have A : c*Y-2*a*q*Y ≤ c*X/q := by
    rw [le_div_iff₀ qr]
    have l' : (k:ℝ)^22 ≤ a*(q*Y) := loss.trans (mul_le_mul_of_nonneg_left small ap.le)
    have ll : c*(k:ℝ)^22 ≤ a*(q*Y) := (mul_le_of_le_one_left (by positivity) cu).trans l'
    unfold X Y at *
    linarith only [mul_le_mul_of_nonneg_left left cp.le, mul_le_mul_of_nonneg_left ll qr.le]
  have B' : (1/(k:ℝ)^6)*(c*X)/q ≤ a*q*Y := by
    rw [div_le_iff₀ qr]
    have h0 : c*X ≤ q*Y := (mul_le_of_le_one_left xp cu).trans right
    have h1 := mul_le_mul ra h0 (by positivity) ap.le
    apply h1.trans
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) q1
  have C : a*(k:ℝ)^24 ≤ a*(q*Y) := mul_le_mul_of_nonneg_left small ap.le
  change _ * Y ≤ _*(2*c*X)/q - _
  rw [show (1/2-4*(1/(k:ℝ)^6))*(2*c*X)/q =
    c*X/q - 8*((1/(k:ℝ)^6)*(c*X)/q) by ring]
  linarith only [A,B',C]

theorem near_bias (qp : 0 < q) (cp : 0 < c) (cu : c ≤ 1) (bias : Bias q c)
    {x : ℝ} (xc : x < c) :
    ∀ᶠ n : ℕ in atTop, x*Real.sqrt n ≤ mu n := by
  obtain ⟨D,Dp,hD⟩ := bias
  let a := (c-x)/(12*(q:ℝ))
  have ap : 0 < a := div_pos (by linarith) (by positivity)
  let B := (D+a)*2^25
  have bp : 0 < B := by unfold B;positivity
  obtain ⟨T,ht⟩ := eventually_atTop.mp hD
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_big ap B)
  filter_upwards [eventually_gt_atTop ((2*K)^48),eventually_ge_atTop (2*T)] with n hn tn
  have nq : n ≤ q*n := Nat.le_mul_of_pos_left _ qp
  obtain ⟨k,_,lo,hi⟩ := power_interval (q*n) (by omega)
  have hk : K ≤ k := by
    by_contra! e
    have := Nat.pow_le_pow_left (show 2*k ≤ 2*K by omega) 48
    omega
  have big := hK k hk
  obtain ⟨N,eq,half⟩ := make_core big lo
  have NT : T ≤ N := by
    have u : q*n ≤ 2*N := by exact_mod_cast half
    omega
  have low : (k:ℝ)^48 ≤ ↑(q*n:ℕ) := by exact_mod_cast lo
  have up : (↑(q*n:ℕ):ℝ) ≤ 2^48*(k:ℝ)^48 := by rw [← mul_pow];exact_mod_cast hi.le
  have lu : a*(k:ℝ)^24 ≤ B*(k:ℝ)^24 :=
    mul_le_mul_of_nonneg_right (by unfold B;linarith) (by positivity)
  have params := size_scale ap bp big low up eq half le_rfl lu
  obtain ⟨f,sg,bd⟩ := ht N NT
  rw [Nat.cast_mul] at eq low
  rw [show x = c - 12*q*a by unfold a;field_simp;ring]
  apply (bias_cost qp ap big cp cu low eq).trans
  apply transfer_once qp params f sg
  intro z hz
  have nn : (N:ℝ) ≤ 2^48*(k:ℝ)^48 := by
    rw [Nat.cast_mul] at up
    linarith [pow_nonneg (by positivity : 0 ≤ (k:ℝ)) 42,pow_nonneg (by positivity : 0 ≤ (k:ℝ)) 44]
  have bound : Real.sqrt N ≤ 2^24*(k:ℝ)^24 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [nn]⟩
  refine ⟨(bd z hz).1,(bd z hz).2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left bound Dp.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold B;linarith) (by positivity)

#print axioms near_bias
end NewmanGeneral
