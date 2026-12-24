module

public import Five.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Newman
open Complex Real
open scoped ComplexConjugate

def wave (x : ℝ) : ℂ := Complex.exp (↑(x * π) * I)

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
@[simp] theorem wave_one : wave 1 = -1 := by simp [wave, Complex.exp_pi_mul_I]
@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_period (x : ℝ) (k : ℤ) : wave (x + 2*k) = wave x := by
  rw [wave_add]
  have e : wave (2*k) = 1 := by
    unfold wave
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    push_cast
    ring
  rw [e, mul_one]

theorem wave_odd {k : ℤ} (h : Odd k) : wave k = -1 := by
  obtain ⟨m, hm⟩ := h
  rw [hm]
  push_cast
  rw [add_comm, wave_period, wave_one]

theorem wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  simp [wave, ← Complex.exp_conj]

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

private theorem triple_identity (a b c : ℝ) :
    ‖wave a + wave b + wave c‖^2 - 1 =
    ((1+wave (a-b))*(1+wave (b-c))*(1+wave (c-a))).re := by
  have prod : wave (a-b)*wave (b-c)*wave (c-a) = 1 := by
    rw [← wave_add, ← wave_add, show a-b+(b-c)+(c-a) = 0 by ring, wave_zero]
  have e : (1+wave (a-b))*(1+wave (b-c))*(1+wave (c-a)) =
      2 + wave (a-b) + wave (b-a) + wave (b-c) + wave (c-b) + wave (c-a) + wave (a-c) := by
    rw [show wave (b-a) = wave (b-c)*wave (c-a) by rw [← wave_add]; ring_nf,
      show wave (c-b) = wave (c-a)*wave (a-b) by rw [← wave_add]; ring_nf,
      show wave (a-c) = wave (a-b)*wave (b-c) by rw [← wave_add]; ring_nf]
    linear_combination prod
  rw [e]
  have ns : ∀ t, (wave t).re * (wave t).re + (wave t).im * (wave t).im = 1 := by
    intro t
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, wave_norm, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [wave_sub, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.re_ofNat]
  linear_combination ns a + ns b + ns c

private theorem half_angle (x : ℝ) :
    1+wave x = (↑(2 * Real.cos (x/2*π)) : ℂ) * wave (x/2) := by
  have e : (↑(2 * Real.cos (x/2*π)) : ℂ) = wave (x/2) + wave (-(x/2)) := by
    rw [wave_neg]
    apply Complex.ext <;> simp only [wave, ofReal_re, ofReal_im, add_re, add_im, conj_re, conj_im, Complex.exp_ofReal_mul_I_re] <;> ring
  rw [e, add_mul, ← wave_add, ← wave_add, neg_add_cancel, wave_zero,
      show x / 2 + x / 2 = x by ring, add_comm]

private theorem half_pos {x : ℝ} (h : |x| ≤ 1) : 0 ≤ 2 * Real.cos (x/2*π) := by
  obtain ⟨l,r⟩ := abs_le.mp h
  apply mul_nonneg (by norm_num)
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [Real.pi_pos]

theorem triple_balance {a b c x y z : ℝ} (large : 1 < ‖wave a + wave b + wave c‖)
    (ex : wave (a-b) = wave x) (ey : wave (b-c) = wave y) (ez : wave (c-a) = wave z)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : x+y+z = 0 := by
  have w : wave (x+y+z) = 1 := by
    rw [wave_add, wave_add, ← ex, ← ey, ← ez, ← wave_add, ← wave_add,
      show a-b+(b-c)+(c-a) = 0 by ring, wave_zero]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp w
  have sm : x+y+z = 2*(m:ℝ) := by
    have e := congrArg Complex.im hm
    simp at e
    apply mul_right_cancel₀ Real.pi_ne_zero
    linear_combination e
  by_contra hn
  have s : wave (x/2+y/2+z/2) = -1 := by
    have h1 : (-2 : ℝ) < m ∧ (m:ℝ) < 2 := by
      obtain ⟨_,_⟩ := abs_le.mp hx
      obtain ⟨_,_⟩ := abs_le.mp hy
      obtain ⟨_,_⟩ := abs_le.mp hz
      constructor <;> linarith
    have h2 : (-2 : ℤ) < m ∧ m < 2 := by exact_mod_cast h1
    have h0 : m ≠ 0 := by intro e; simp [e] at sm; exact hn sm
    rw [show x/2+y/2+z/2 = m by linarith]
    exact wave_odd (Int.odd_iff.mpr (by omega))
  have eq := triple_identity a b c
  rw [ex, ey, ez, half_angle, half_angle, half_angle,
      show ∀ p q r a b c : ℂ, p*a*(q*b)*(r*c) = p*q*r*(a*b*c) from
        fun _ _ _ _ _ _ => by ring,
      ← wave_add, ← wave_add, s, mul_neg_one, ← ofReal_mul, ← ofReal_mul,
      neg_re, ofReal_re] at eq
  have h := mul_nonneg (mul_nonneg (half_pos hx) (half_pos hy)) (half_pos hz)
  nlinarith


def Opp (A B C D E : ℂ) : Prop :=
  ∃ w ∈ ({A,B,C,D,E} : Set ℂ), -w ∈ ({A,B,C,D,E} : Set ℂ)

theorem rearrange {A B C D E U V W X Y : ℂ}
    (h : Opp A B C D E → 1 < ‖A+B+C+D+E‖)
    (s : ({A,B,C,D,E} : Set ℂ) = {U,V,W,X,Y}) (e : A+B+C+D+E=U+V+W+X+Y) :
    Opp U V W X Y → 1 < ‖U+V+W+X+Y‖ := by
  unfold Opp at *
  rw [s,e] at h
  exact h

theorem Opp.unscale {A B C D E r : ℂ} (nz : r ≠ 0)
    (h : Opp (A*r) (B*r) (C*r) (D*r) (E*r)) : Opp A B C D E := by
  obtain ⟨w, hw, hn⟩ := h
  have inv (v : ℂ) (hv : v ∈ ({A*r,B*r,C*r,D*r,E*r} : Set ℂ)) :
      v/r ∈ ({A,B,C,D,E} : Set ℂ) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,div_eq_iff nz] at *
    exact hv
  exact ⟨w/r,inv w hw,by rw [← neg_div]; exact inv _ hn⟩

def Bad (p q a b c : ℤ) : Prop :=
  ∀ t : ℝ, Opp (wave (t*p)) (wave (t*q)) (wave (t*a)) (wave (t*b)) (wave (t*c)) →
    1 < ‖wave (t*p) + wave (t*q) + wave (t*a) + wave (t*b) + wave (t*c)‖

theorem Bad.cancel {p q a b c : ℤ} (h : Bad p q a b c) {t : ℝ}
    (e : wave (t*p - t*q) = -1) :
    1 < ‖wave (t*a) + wave (t*b) + wave (t*c)‖ := by
  have hc : wave (t*p) = -wave (t*q) := by
    calc
      _ = wave (t*p - t*q + t*q) := by rw [sub_add_cancel]
      _ = _ := by rw [wave_add, e, neg_one_mul]
  have qh := h t ⟨wave (t*q),by simp,by simp [hc]⟩
  simpa only [hc, neg_add_cancel, zero_add] using qh

theorem wave_eq_shift {s r : ℝ} (m : ℤ) (e : s = r + 2*m) : wave s = wave r := by
  rw [e, wave_period]

theorem Bad.obstruction {p q a b c : ℤ} (h : Bad p q a b c) (t x y z : ℝ)
    (l i j k : ℤ) (e : t*p - t*q = 1 + 2*l) (f : t*a - t*b = x + 2*i)
    (g : t*b - t*c = y + 2*j) (r : t*c - t*a = z + 2*k)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hn : x+y+z ≠ 0) : False :=
  hn (triple_balance (h.cancel ((wave_eq_shift _ e).trans wave_one))
    (wave_eq_shift _ f) (wave_eq_shift _ g) (wave_eq_shift _ r) hx hy hz)

open ZMod

variable {n : ℕ} [NeZero n]

private def liftAngle (v : ZMod n) : ℝ := 2*v.valMinAbs / (n:ℝ)

private lemma angle_le (v : ZMod n) : |liftAngle v| ≤ 1 := by
  have p : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have h₁ : -(n:ℝ) < (v.valMinAbs : ℝ) * 2 := by exact_mod_cast v.valMinAbs_mem_Ioc.1
  have h₂ : (v.valMinAbs : ℝ) * 2 ≤ n := by exact_mod_cast v.valMinAbs_mem_Ioc.2
  unfold liftAngle
  rw [abs_le]
  exact ⟨(le_div_iff₀ p).mpr (by linarith), (div_le_iff₀ p).mpr (by linarith)⟩

private lemma angle_eq {u v d g : ℤ} (g0 : g ≠ 0) (e : u-v = g*d) (k : ZMod n) :
    wave ((2*k.valMinAbs/((n:ℝ)*g))*u - (2*k.valMinAbs/((n:ℝ)*g))*v) =
      wave (liftAngle (k*(d:ZMod n))) := by
  have ce : ((k*(d:ZMod n)).valMinAbs : ZMod n) = ↑(k.valMinAbs*d) := by simp
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp ((intCast_eq_intCast_iff _ _ _).mp ce)
  have he : (k.valMinAbs:ℝ)*d - ((k*(d:ZMod n)).valMinAbs : ℝ) = n*(m:ℝ) := by exact_mod_cast hm
  have hf : (u:ℝ)-v = g*(d:ℝ) := by exact_mod_cast e
  apply wave_eq_shift m
  unfold liftAngle
  have pn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have pg : (g:ℝ) ≠ 0 := by exact_mod_cast g0
  rw [← mul_sub, hf]
  field_simp
  linear_combination he

theorem Bad.balanced {u a b c x y z g : ℤ} (h : Bad 0 u a b c)
    (hu : Odd u) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (g0 : g ≠ 0) (du : ((n:ℤ)*g) ∣ u)
    (e : a-b = g*x) (f : b-c = g*y) (r : c-a = g*z) :
    Balanced (n := n) x y z := by
  intro k
  let t : ℝ := 2*k.valMinAbs/((n:ℝ)*g)
  have pn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have pg : (g:ℝ) ≠ 0 := by exact_mod_cast g0
  have eq : wave (t*u) = 1 := by
    obtain ⟨l, hl⟩ := du
    apply Eq.trans _ wave_zero
    apply wave_eq_shift (k.valMinAbs*l)
    rw [hl]
    dsimp [t]
    push_cast
    field_simp; ring
  have eh : ∀ d : ℤ, Odd d → wave ((1+t)*d) = -wave (t*d) := by
    intro d od
    rw [add_mul, one_mul, wave_add, wave_odd od, neg_one_mul]
  have hl := h (1+t)
  rw [Int.cast_zero, mul_zero, wave_zero, eh u hu, eq, add_neg_cancel, zero_add,
    eh a ha, eh b hb, eh c hc, ← neg_add, ← neg_add, norm_neg] at hl
  specialize hl ⟨1,by simp,by simp⟩
  have hh := triple_balance hl (angle_eq g0 e k) (angle_eq g0 f k) (angle_eq g0 r k)
    (angle_le _) (angle_le _) (angle_le _)
  unfold liftAngle at hh
  field_simp at hh
  suffices (↑(k*(x:ZMod n)).valMinAbs : ℝ) + (k*(y:ZMod n)).valMinAbs +
      (k*(z:ZMod n)).valMinAbs = 0 by exact_mod_cast this
  linarith

#print axioms Bad.balanced
end Newman
