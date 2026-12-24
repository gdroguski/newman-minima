module

public import Coefficients
public import Variation

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Complex Real

lemma mass_far {M : ℕ} (hm : 0 < M) {t : ℝ} (tp : 0 < t) (hi : t ≤ π) :
    M * mass M t ≤ 16 / ((M:ℝ) * t^2) := by
  have p := chord t (by rwa [abs_of_pos tp])
  rw [abs_of_pos tp] at p
  have b := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p 2)
    (mass_nonneg M t)).trans (mass_tail_point t)
  have mp : (0:ℝ) < M := by positivity
  field_simp at b ⊢
  linarith

structure Arcs (N W M b : ℕ) (l A d : ℝ) : Prop where
  wp : 0 < W
  wm : W ≤ M
  bm : b ≤ M
  lp : 0 < l
  la : l ≤ A
  dp : 0 < d
  ds : d ≤ 1
  md : 1 ≤ M*d
  ctr : ((N:ℝ)+W)*d ≤ 1
  ctrsize : A + l ≤ (N:ℝ)/4
  small : cut M b + d ≤ π
  begin_far : 0 < cut M b - d
  far : 32/((W:ℝ)*(cut M b - d)^2) ≤ l/8
  err : 3*A*(128/((M:ℝ)*d)) ≤ l/8
  variation : (4*Real.exp 1+2)*A*N*d ≤ l/8

variable {N W M b : ℕ} {l A d η : ℝ}

lemma backing_far (p : Arcs N W M b l A d) (he : 0 ≤ η) (hu : η ≤ 1)
    {t : ℝ} (tt : cut M b-d ≤ t) (pi : t ≤ Real.pi) :
    |backing N W M η t| ≤ l/8 := by
  have tp := p.begin_far.trans_le tt
  have wp := p.wp
  have mp := wp.trans_le p.wm
  have q : 0 ≤ (M:ℝ)*mass M t := mul_nonneg (by positivity) (mass_nonneg _ _)
  have z : η*((M:ℝ)*mass M t) ≤ 16/((W:ℝ)*t^2) :=
    (mul_le_of_le_one_left q hu).trans ((mass_far mp tp pi).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast p.wm) (sq_nonneg _))))
  apply le_trans (abs_add_le _ _)
  rw [abs_of_nonneg (mul_nonneg he q)]
  apply le_trans (add_le_add (flat_far N wp tp pi) z)
  rw [← add_div,show (16:ℝ)+16=32 by norm_num]
  have bd := p.begin_far
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bd.le tt 2) (by positivity))) p.far

def amplitude (A : ℝ) (g : ℝ → ℂ) (T : ℝ) :=
  if 0 ≤ (g T).im then 3*A else -(3*A)

lemma abs_amplitude {A : ℝ} (ap : 0 < A) (g : ℝ → ℂ) (T : ℝ) :
    |amplitude A g T| = 3*A := by
  unfold amplitude;split_ifs <;> simp [abs_of_pos ap]

theorem arc_control (p : Arcs N W M b l A d) (he : 0 ≤ η) (hu : η ≤ 1)
    (g : ℝ → ℂ) (bd : ∀ t, ‖g t‖ ≤ A)
    (osc : ∀ t, |t-cut M b| ≤ d → ‖g t - g (cut M b)‖ ≤ l/8)
    {t : ℝ} (tp : 0 ≤ t) (pi : t ≤ Real.pi) :
    SafeArc l (backing N W M η t) (g t) (amplitude A g (cut M b)*wing M b t) := by
  have ap := p.lp.trans_le p.la
  have mp := p.wp.trans_le p.wm
  rcases le_total t d with e|e
  · left
    have low := flat_near N W tp ((mul_le_mul_of_nonneg_left e
      (show 0 ≤ (N:ℝ)+W by positivity)).trans p.ctr)
    exact le_trans ((add_le_add_left (bd t) _).trans (p.ctrsize.trans low))
      (le_add_of_nonneg_right (mul_nonneg he (mul_nonneg (by positivity) (mass_nonneg _ _))))
  obtain ⟨neg,main,out⟩ := wing_bounds mp p.bm p.md e pi p.small
  rcases le_total t (cut M b-d) with h|h
  · right;left
    rw [abs_mul,abs_amplitude ap]
    have z := (main h).trans (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_left z ap.le,p.err,p.la,bd t,p.lp]
  have sm := backing_far p he hu h pi
  rcases le_total (cut M b+d) t with q|q
  · right;right;right
    rw [abs_mul,abs_amplitude ap]
    linarith only [mul_le_mul_of_nonneg_left (out q) ap.le,p.err,p.lp,sm]
  · right;right;left
    have diff := (Complex.abs_im_le_norm _).trans
      (osc t (abs_le.mpr ⟨by linarith,by linarith⟩))
    rw [Complex.sub_im,abs_le] at diff
    have z := mul_le_mul_of_nonneg_left neg ap.le
    refine ⟨sm,?_⟩
    unfold amplitude
    split_ifs with s
    · left;constructor <;> linarith [p.err]
    · right;constructor <;> linarith [p.err]

lemma signed_bounds {f : ℕ → ℝ} {r : ℝ} (hn : 0 < N) (p : Arcs N W M b l A d)
    (rp : 0 < r) (ru : r ≤ 1/16)
    (bd : ∀ z : ℂ, ‖z‖=1 → 4*l ≤ ‖meanPoly f (range (2*N+1)) z‖ ∧
                               ‖meanPoly f (range (2*N+1)) z‖ ≤ A) :
    (∀ t, l ≤ ‖signedPart N f r t‖ ∧ ‖signedPart N f r t‖ ≤ A) ∧
    ∀ t, |t-cut M b| ≤ d →
      ‖signedPart N f r t-signedPart N f r (cut M b)‖ ≤ l/8 := by
  have pos : 0 < 1/2-4*r := by linarith
  have le : 1/2-4*r ≤ 1 := by linarith
  have ap := p.lp.trans_le p.la
  constructor
  · intro t
    have u := bd _ (E_norm t)
    rw [← centered_eq,norm_mul,tone_norm,mul_one] at u
    rw [signedPart,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    exact ⟨by nlinarith [p.lp],(mul_le_of_le_one_left (norm_nonneg _) le).trans u.2⟩
  · intro t e
    unfold signedPart
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) le)
    have z := center_sign hn f ap.le (fun z hz => (bd _ hz).2) t (cut M b) (e.trans p.ds)
    exact z.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans p.variation)

lemma arbitrary_phase (M : ℕ) (f : ℤ → ℝ) (z : ℂ) (hz : ‖z‖=1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ π ∧
      ‖meanPoly (moved M f) (range (2*M+1)) z‖ = ‖trig M f t‖ := by
  have eq : E z.arg = z := by simpa [hz,E] using norm_mul_exp_arg_mul_I z
  refine ⟨|z.arg|,abs_nonneg _,abs_le.mpr ⟨(neg_pi_lt_arg z).le,arg_le_pi z⟩,?_⟩
  calc
    _ = ‖trig M f z.arg‖ := by
      have e := mean_eq M f z.arg
      rw [eq] at e
      rw [e,norm_mul,tone_norm,mul_one]
    _ = _ := by
      rcases le_total 0 z.arg with a|a
      · rw [abs_of_nonneg a]
      · rw [abs_of_nonpos a,trig_flip,Complex.norm_conj]

#print axioms arc_control
end NewmanGeneral
