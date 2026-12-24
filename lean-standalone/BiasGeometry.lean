module

public import Bridge

@[expose] public section

/-! Sharpen the four-region argument to an additive error. -/
noncomputable section
namespace NewmanGeneral
open Finset Complex Real

private lemma imag_safe {y v u : ℝ} (_p : 0 ≤ u)
    (sg : (-u ≤ y ∧ -u ≤ v) ∨ (y ≤ u ∧ v ≤ u)) :
    |y| ≤ |y+v|+u := by
  rw [abs_le]
  have n := abs_nonneg (y+v)
  have f := le_abs_self (y+v)
  have g := neg_le_abs (y+v)
  rcases sg with ⟨_,_⟩|⟨_,_⟩ <;> constructor <;> linarith

private lemma additive_region {g : ℂ} {b v l : ℝ}
    (lp : 0 < l) (sb : |b| ≤ l/8) (si : |g.im| ≤ |g.im+v|+l/8) :
    ‖g‖ - l ≤ ‖((b:ℂ)+g+I*(v:ℂ))‖ := by
  let z := (b:ℂ)+g+I*(v:ℂ)
  have re : |g.re| ≤ |z.re|+l/8 := by
    have e : g.re = z.re - b := by simp [z]
    calc
      _ = |z.re - b| := by rw [← e]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_right sb _)
  have im : |g.im| ≤ |z.im|+l/8 := by simpa [z] using si
  have r2 := pow_le_pow_left₀ (abs_nonneg _) re 2
  have i2 := pow_le_pow_left₀ (abs_nonneg _) im 2
  rw [sq_abs] at r2 i2
  have e (w : ℂ) : ‖w‖^2=w.re^2+w.im^2 := by linarith [Complex.sq_norm_sub_sq_re w]
  have e' : |z.re|^2+|z.im|^2=‖z‖^2 := by rw [sq_abs,sq_abs,e]
  have nn := norm_nonneg z
  have sq : ‖g‖^2 ≤ (‖z‖+l)^2 := by
    nlinarith only [r2,i2,e g,e',mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) lp.le,
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) lp.le,
      mul_nonneg nn lp.le,sq_nonneg l]
  change ‖g‖ - l ≤ ‖z‖
  exact sub_le_iff_le_add.mpr (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by linarith) sq)

theorem lossless_arcs {N W M b : ℕ} {l A d η : ℝ}
    (p : Arcs N W M b l A d) (he : 0 ≤ η) (hu : η ≤ 1)
    (g : ℝ → ℂ) (bd : ∀ t, ‖g t‖ ≤ A/2)
    (osc : ∀ t, |t-cut M b| ≤ d → ‖g t - g (cut M b)‖ ≤ l/8)
    {t : ℝ} (tp : 0 ≤ t) (pi : t ≤ Real.pi) :
    ‖g t‖ - l ≤ ‖(backing N W M η t:ℂ) + g t +
      I*(↑(amplitude A g (cut M b)*wing M b t):ℂ)‖ := by
  let u := amplitude A g (cut M b)
  let v := u * wing M b t
  let r := backing N W M η t
  let z := (r:ℂ)+g t+I*(v:ℂ)
  have lp := p.lp
  have ap := p.lp.trans_le p.la
  have mp := p.wp.trans_le p.wm
  have ht := bd t
  change ‖g t‖ - l ≤ ‖z‖
  rcases le_total t d with e|e
  · have low := flat_near N W tp ((mul_le_mul_of_nonneg_left e
      (show 0 ≤ (N:ℝ)+W by positivity)).trans p.ctr)
    have rb : A + l ≤ r := (p.ctrsize.trans low).trans
      (le_add_of_nonneg_right (mul_nonneg he (mul_nonneg (by positivity) (mass_nonneg _ _))))
    have a := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    rw [show z.re = r+(g t).re by simp [z]] at a
    linarith [(abs_le.mp (Complex.abs_re_le_norm (g t))).1]
  obtain ⟨neg,main,out⟩ := wing_bounds mp p.bm p.md e pi p.small
  have va : |v| = 3*A * |wing M b t| := by unfold v u;rw [abs_mul,abs_amplitude ap]
  rcases le_total t (cut M b-d) with h|h
  · have im : |v| ≤ ‖z‖+‖g t‖ := by
      have ez : z.im = (g t).im+v := by simp [z]
      calc
        _ = |z.im - (g t).im| := by rw [ez,add_sub_cancel_left]
        _ ≤ _ := (abs_sub _ _).trans (add_le_add (Complex.abs_im_le_norm z) (Complex.abs_im_le_norm _))
    have m := mul_le_mul_of_nonneg_left ((main h).trans (le_abs_self _)) ap.le
    linarith only [m,p.err,p.la,lp,ht,im,va]
  have sm := backing_far p he hu h pi
  apply additive_region lp sm
  rcases le_total (cut M b+d) t with q|q
  · have sv : |v| ≤ l/8 := by rw [va];linarith only [p.err,mul_le_mul_of_nonneg_left (out q) ap.le]
    have a := abs_sub ((g t).im+v) v
    rw [add_sub_cancel_right] at a
    exact a.trans (add_le_add_right sv _)
  · apply imag_safe (by positivity)
    have diff := (Complex.abs_im_le_norm _).trans
      (osc t (abs_le.mpr ⟨by linarith,by linarith⟩))
    rw [Complex.sub_im,abs_le] at diff
    have w := mul_le_mul_of_nonneg_left neg ap.le
    unfold v u amplitude
    split_ifs with s
    · left;constructor <;> linarith [p.err]
    · right;constructor <;> linarith [p.err]

#print axioms lossless_arcs
end NewmanGeneral
