module

public import BiasLaw

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Complex Real

/-- At scale qn the signed block is rescaled by q. The loss is additive. -/
theorem transfer_once {q n N W M b J : ℕ} {l A d r s L : ℝ} (qp : 0 < q)
    (size : SizeData (q*n) N W M b J l A d r s)
    (f : ℕ → ℝ) (sg : ∀ i ≤ 2*N, f i = 2*(q:ℝ)-1 ∨ f i = -1)
    (bd : ∀ z : ℂ, ‖z‖=1 → L ≤ ‖meanPoly f (range (2*N+1)) z‖ ∧
                               ‖meanPoly f (range (2*N+1)) z‖ ≤ A) :
    (1/2-4*r)*L/q - 2*l ≤ mu n := by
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
  have bnd := from_mesh (moved M p)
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
  rw [sub_div] at bnd
  linarith only [e,mesherr,bnd,P.lp]

#print axioms transfer_once
end NewmanGeneral
