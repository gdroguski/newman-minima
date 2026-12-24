module

public import LinearScales
public import DegreeObstruction

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Filter Real Complex
variable {q k n N : ℕ} {a B c : ℝ}

private theorem mesh_with_degree {n D J : ℕ} (p : ℕ → ℝ)
    (hp : ∀ i ∈ range (D+1), 0 ≤ p i ∧ p i ≤ 1)
    (size : ∑ i ∈ range (D+1),p i = (n:ℝ)) (nd : n ≤ D+1)
    (jp : 0 < J) (small : 2*π/(J:ℝ) ≤ 1)
    {s E₀ L : ℝ} (sp : 0 < s) (ss : s ≤ 1)
    (cost : Real.exp (s^2*variance p (range (D+1)))*(4*(J:ℝ)) < Real.exp (s*E₀))
    (low : ∀ j, L ≤ ‖meanPoly p (range (D+1)) (mesh J j)‖) :
    ∃ R ⊆ range (D+1), R.card = n ∧ Lower R (L-3*E₀-(n:ℝ)*D*(4*π/J)) := by
  have unit (j : Fin J) : ‖mesh J j‖ = 1 := E_norm _
  obtain ⟨R,sub,c,e⟩ := exact_length_round p _ (mesh J) hp unit ⟨0,jp⟩
    (by simp [mesh]) (n:=n) (by rwa [card_range]) size sp ss (by rwa [Fintype.card_fin])
  refine ⟨R,sub,c,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := mesh_cover jp small hz
  have lip := poly_lipschitz (U:=R) (D:=D) (fun i hi => Nat.le_of_lt_succ (mem_range.mp (sub hi)))
    hz (unit j)
  have b := lip.trans (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [norm_sub_rev,c] at b
  linarith only [e j,low j,b,norm_sub_norm_le (poly R (mesh J j)) (poly R z)]

theorem limited_transfer {q n N W M b J : ℕ} {l A d r s L : ℝ} (qp : 0 < q)
    (size : SizeData (q*n) N W M b J l A d r s)
    (f : ℕ → ℝ) (sg : ∀ i ≤ 2*N, f i = 2*(q:ℝ)-1 ∨ f i = -1)
    (bd : ∀ z : ℂ, ‖z‖=1 → L ≤ ‖meanPoly f (range (2*N+1)) z‖ ∧
                               ‖meanPoly f (range (2*N+1)) z‖ ≤ A) :
    ∃ R ⊆ range (2*M+1), R.card = n ∧ Lower R ((1/2-4*r)*L/q - 2*l) := by
  let g := signedPart N f r
  let U := amplitude A g (cut M b)
  let η := (↑(q*n:ℕ) - ((N:ℝ)+W+1/2) - (g 0).re) / M
  let p := biasProb q N W M b f r η U
  have P := size.arcs
  have mp := P.wp.trans_le P.wm
  have pm : (0:ℝ) < M := by positivity
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qp
  have qr : (0:ℝ) < q := by positivity
  have pos : 0 < 1/2-4*r := by linarith [size.tiny]
  have ap := P.lp.trans_le P.la
  have hl (t : ℝ) : (1/2-4*r)*L ≤ ‖g t‖ ∧ ‖g t‖ ≤ A/2 := by
    have e := bd _ (E_norm t)
    rw [← centered_eq,norm_mul,tone_norm,mul_one] at e
    unfold g signedPart
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    exact ⟨mul_le_mul_of_nonneg_left e.1 pos.le,
      (mul_le_mul_of_nonneg_left e.2 pos.le).trans (by nlinarith [size.rp])⟩
  have osc (t : ℝ) (e : |t-cut M b| ≤ d) : ‖g t - g (cut M b)‖ ≤ l/8 := by
    unfold g signedPart
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [size.rp]))
    have z := center_sign size.np f ap.le (fun z hz => (bd _ hz).2) t (cut M b) (e.trans P.ds)
    exact z.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans P.variation)
  have cap : |(g 0).re| ≤ A := (Complex.abs_re_le_norm _).trans ((hl 0).2.trans (by linarith))
  have el : r ≤ η := by
    unfold η; apply (le_div_iff₀ pm).mpr
    linarith only [size.el,(abs_le.mp cap).2]
  have eu : η ≤ 3*r := by
    unfold η;apply (div_le_iff₀ pm).mpr
    linarith only [size.eu,(abs_le.mp cap).1]
  have room : |U| * (2*b/M) ≤ r/2 := by
    rw [show |U| = 3*A from abs_amplitude ap _ _]
    exact size.room
  have marg : BiasBox q N W M b f r η U :=
    ⟨mp,qp,size.rp,size.tiny,el,eu,sg,room⟩
  have massEq : ∑ i ∈ range (2*M+1), moved M p i = (n:ℝ) := by
    unfold moved
    rw [translate_sum M p]
    unfold p biasProb
    rw [← Finset.mul_sum,prob_sum size.supp mp]
    change (q:ℝ)⁻¹ * (_ + (g 0).re + η * M) = _
    unfold η
    rw [div_mul_cancel₀ _ pm.ne'];push_cast
    field_simp;ring
  have low (j : Fin J) :
      ((1/2-4*r)*L-l)/q ≤ ‖meanPoly (moved M p) (range (2*M+1)) (mesh J j)‖ := by
    obtain ⟨t,tp,pi,e⟩ := arbitrary_phase M p (mesh J j) (E_norm _)
    have h := lossless_arcs P (size.rp.le.trans el) (show η ≤ 1 by linarith [size.tiny]) g
      (fun t => (hl t).2) osc tp pi
    rw [e]
    unfold p biasProb
    rw [trig_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      prob_eval size.supp mp,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((sub_le_sub_right (hl t).1 _).trans h) qr.le
  have nd : n ≤ q*n := Nat.le_mul_of_pos_left _ qp
  obtain ⟨R,sub,c,bnd⟩ := mesh_with_degree (moved M p)
    (fun i _ => ⟨(marg.point _).1,(marg.point _).2.1⟩)
    massEq (nd.trans size.nd) size.jp size.small size.sp size.ss
    (E₀:=l/32)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (marg.variance size.supp) (sq_nonneg _)))
      (by positivity)) size.cost) low
  have mesherr := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ ↑(q*n:ℕ) by exact_mod_cast nd)
      (show 0 ≤ (↑(2*M:ℕ):ℝ) by positivity)) (by positivity : 0 ≤ 4*π/(J:ℝ))).trans size.grid
  have e : l / (q:ℝ) ≤ l := (div_le_iff₀ qr).mpr (by nlinarith [P.lp])
  refine ⟨R,sub,c,?_⟩
  intro z hz
  specialize bnd z hz
  rw [sub_div] at bnd
  linarith only [e,mesherr,bnd,P.lp]

private lemma limited_cost {r : ℝ} (_rp : 0 ≤ r) (ra : r ≤ a) (qp : 0 < q) (ap : 0 < a) (big : Big a B k) (cp : 0 < c) (cu : c ≤ 1)
    (lo : (k:ℝ)^48 ≤ q*(n:ℝ)) (eq : (N:ℝ)+(k:ℝ)^42+2*(k:ℝ)^44=q*(n:ℝ)) :
    (c-12*q*a)*Real.sqrt n ≤
      (1/2-4*(r))*(2*c*Real.sqrt ((q:ℝ)*N))/q - 2*(a*(k:ℝ)^24) := by
  have k1 : (1:ℝ) ≤ k := by linarith [big.large]
  have kp : (0:ℝ) < k := by linarith
  have qr : (0:ℝ) < q := by positivity
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qp
  obtain ⟨small,left,right⟩ := root_cost qp (by exact_mod_cast kp) lo eq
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
  have B' : (r)*(c*X)/q ≤ a*q*Y := by
    rw [div_le_iff₀ qr]
    have h0 : c*X ≤ q*Y := (mul_le_of_le_one_left xp cu).trans right
    have h1 := mul_le_mul ra h0 (by positivity) ap.le
    apply h1.trans
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) q1
  have C : a*(k:ℝ)^24 ≤ a*(q*Y) := mul_le_mul_of_nonneg_left small ap.le
  change _ * Y ≤ _*(2*c*X)/q - _
  rw [show (1/2-4*(r))*(2*c*X)/q =
    c*X/q - 8*((r)*(c*X)/q) by ring]
  linarith only [A,B',C]

theorem linear_lower (qp : 0 < q) (cp : 0 < c) (cu : c ≤ 1) (bias : Bias q c)
    {x : ℝ} (xc : x < c) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card = n ∧
       (∀ i ∈ S, i ≤ C*n) ∧ Lower S (x*Real.sqrt n) := by
  obtain ⟨D,Dp,hD⟩ := bias
  let a := (c-x)/(12*(q:ℝ))
  have ap : 0 < a := div_pos (by linarith) (by positivity)
  let B := (D+a)*2^25
  have bp : 0 < B := by unfold B;positivity
  obtain ⟨T,ht⟩ := eventually_atTop.mp hD
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_big ap B)
  refine ⟨2*K^2*q,?_⟩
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
  have params := linear_size ap bp big (by unfold B;linarith) (hK K le_rfl) hk low up eq half
  have K1 : (1:ℝ) ≤ K := by linarith [(hK K le_rfl).large]
  have k1 : (1:ℝ) ≤ k := by linarith [big.large]
  have ra : 1/((K:ℝ)^2*k^4) ≤ a := by
    have e : (k:ℝ) ≤ (K:ℝ)^2*k^4 :=
      (grow_pow k1 (by decide : 1 ≤ 4)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ K1))
    have kp : (0:ℝ)<k := by linarith
    apply (div_le_iff₀ (kp.trans_le e)).mpr
    linarith only [mul_le_mul_of_nonneg_left e ap.le,big.far]
  obtain ⟨f,sg,bd⟩ := ht N NT
  rw [Nat.cast_mul] at eq low
  obtain ⟨S,sub,card,hS⟩ := limited_transfer (L:=2*c*Real.sqrt ((q:ℝ)*N)) qp params f sg (by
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
    )
  refine ⟨S,card,?_,?_⟩
  · intro j hj
    have e := Nat.le_of_lt_succ (mem_range.mp (sub hj))
    exact e.trans (by
      rw [← mul_assoc, mul_assoc (2*K^2)]
      exact Nat.mul_le_mul_left _ lo)
  · intro z hz
    rw [show x = c - 12*q*a by unfold a;field_simp;ring]
    exact (limited_cost params.rp.le ra qp ap big cp cu low eq).trans (hS z hz)

#print axioms linear_lower
end NewmanGeneral
