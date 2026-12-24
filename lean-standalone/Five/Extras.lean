module

public import Five.Newman

@[expose] public section

noncomputable section
namespace Newman
open Complex
-- Produced by extras.py. All identities and strict inequalities are checked below.
theorem octic_squares (x : ℝ) : 24*octic x =
      6*((2) + (2)*x + (-16)*x^2 + (-4)*x^3 + (19)*x^4)^2 +
      6*((2)*x + (1)*x^2 + (-2)*x^3 + (-2)*x^4)^2 +
      3*((2)*x + (-11)*x^2 + (-4)*x^3 + (15)*x^4)^2 +
      1*((6)*x + (-7)*x^2 + (-12)*x^3 + (13)*x^4)^2 +
      38*((1)*x^2 + (-1)*x^4)^2 := by
  unfold octic; ring

theorem octic_positive_global (x : ℝ) : 0 < octic x := by
  by_cases e : x^2 = x^4
  · have h : x^2 * (1-x^2) = 0 := by linear_combination e
    rcases mul_eq_zero.mp h with h|h
    · have h0 : x = 0 := by nlinarith
      rw [h0]; norm_num [octic]
    · have h1 : (x-1)*(x+1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h1 with h1|h1
      · rw [show x = 1 by linarith]; norm_num [octic]
      · rw [show x = -1 by linarith]; norm_num [octic]
  · have h : 0 < 24*octic x := by
      rw [octic_squares]
      have hs : 0 < ((1:ℝ)*x^2 + (-1)*x^4)^2 := by
        apply sq_pos_of_ne_zero; intro z; apply e; linarith
      positivity
    linarith

def six (z : ℂ) : ℂ := 1 + z + z^4 + z^5 + z^10 + z^12

private lemma divSix (x z : ℂ) (h : z^2 - 2*x*z + 1 = 0) :
    six z = ((2) + (4)*x + (-24)*x^2 + (-8)*x^3 + (320)*x^4 + (-1344)*x^6 + (2048)*x^8 + (-1024)*x^10) + ((2) + (-6)*x + (-12)*x^2 + (128)*x^3 + (16)*x^4 + (-1120)*x^5 + (3584)*x^7 + (-4608)*x^9 + (2048)*x^11)*z := by
  unfold six
  linear_combination (((-1) + (-4)*x + (24)*x^2 + (8)*x^3 + (-320)*x^4 + (1344)*x^6 + (-2048)*x^8 + (1024)*x^10)*z^0 +
      ((-1) + (4)*x + (4)*x^2 + (-80)*x^3 + (480)*x^5 + (-896)*x^7 + (512)*x^9)*z^1 +
      ((1) + (2)*x + (-16)*x^2 + (160)*x^4 + (-384)*x^6 + (256)*x^8)*z^2 +
      ((1) + (-2)*x + (48)*x^3 + (-160)*x^5 + (128)*x^7)*z^3 +
      ((12)*x^2 + (-64)*x^4 + (64)*x^6)*z^4 +
      ((2)*x + (-24)*x^3 + (32)*x^5)*z^5 +
      ((-8)*x^2 + (16)*x^4)*z^6 +
      ((-2)*x + (8)*x^3)*z^7 +
      ((4)*x^2)*z^8 +
      ((2)*x^1)*z^9 +
      ((1))*z^10)*h

private def residual (x : ℝ) : ℝ := (7) + (-100)*x^2 + (240)*x^3 + (1136)*x^4 + (-1760)*x^5 + (-5376)*x^6 + (4608)*x^7 + (11520)*x^8 + (-5120)*x^9 + (-11264)*x^10 + (2048)*x^11 + (4096)*x^12

private lemma six_identity {z : ℂ} (hz : ‖z‖ = 1) :
    ‖six z‖^2 - 1 = residual z.re := by
  have hy : z.re^2+z.im^2 = 1 := by
    have := Complex.sq_norm_sub_sq_re z; rw [hz] at this; linarith
  have eq : z^2 - 2*(z.re:ℂ)*z + 1 = 0 := by
    apply Complex.ext <;> simp only [pow_two,sub_re, add_re, mul_re, ofReal_re, ofReal_im,
      one_re, zero_re, re_ofNat, sub_im, add_im, mul_im, one_im, zero_im, im_ofNat]
    · linear_combination -hy
    · ring
  let x := z.re
  have affine (r s : ℝ) : ‖(r:ℂ)+(s:ℂ)*z‖^2 = r^2+2*r*s*x+s^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [x, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    linear_combination s^2*hy
  rw [divSix _ _ eq]
  have e := affine ((2) + (4)*x + (-24)*x^2 + (-8)*x^3 + (320)*x^4 + (-1344)*x^6 + (2048)*x^8 + (-1024)*x^10) ((2) + (-6)*x + (-12)*x^2 + (128)*x^3 + (16)*x^4 + (-1120)*x^5 + (3584)*x^7 + (-4608)*x^9 + (2048)*x^11)
  push_cast at e
  dsimp [x] at e
  rw [e]; unfold residual; ring

set_option maxHeartbeats 1000000 in
private lemma residual_bound (x : ℝ) :
    481205256561/69581637544982 ≤ residual x := by
  have e : residual x - 481205256561/69581637544982 =
      (1/1048576)*((-1893) + (4457)*x + (33499)*x^2 + (-18389)*x^3 + (-93733)*x^4 + (16384)*x^5 + (65536)*x^6)^2 +
      (1/805376)*((1241) + (4631)*x + (-4247)*x^2 + (-16387)*x^3 + (3449)*x^4 + (12584)*x^5)^2 +
      (1/70030161011283066880)*((9329481955) + (7455278721)*x + (-47315719901)*x^2 + (-8667192845)*x^3 + (42457702435)*x^4)^2 +
      (1/176151505005498960534880)*((39411137904) + (-475481700303)*x + (-147786043416)*x^2 + (648261000445)*x^3)^2 +
      (1/28627163532279543567211160)*((-3012503368887) + (-1384395201894)*x + (5519991853711)*x^2)^2 +
      (1/7681801448323442106522564040)*((-26968399897361) + (34790818772491)*x^1)^2 := by
    unfold residual; ring
  apply sub_nonneg.mp; rw [e]; positivity

theorem six_lower {z : ℂ} (hz : ‖z‖ = 1) : 1003/1000 < ‖six z‖ := by
  have h := residual_bound z.re
  rw [← six_identity hz] at h
  nlinarith [norm_nonneg (six z)]

theorem six_counterexample : ∃ f : Fin 6 → ℕ, Function.Injective f ∧
    ∀ z : ℂ, ‖z‖ = 1 → 1003/1000 < ‖∑ j, z^(f j)‖ := by
  refine ⟨![0,1,4,5,10,12], by unfold Function.Injective;decide, ?_⟩
  intro z hz
  rw [Fin.sum_univ_succ, Fin.sum_univ_five]
  change 1003/1000 < ‖z^0 + (z^1 + z^4 + z^5 + z^10 + z^12)‖
  rw [pow_zero,pow_one]
  convert six_lower hz using 2; unfold six; ring

#print axioms octic_positive_global
#print axioms six_counterexample
end Newman
