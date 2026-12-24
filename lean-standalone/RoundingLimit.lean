module

public import NetBound

@[expose] public section

/-! No rate assumption on the defect is needed. -/
noncomputable section
namespace NewmanGeneral
open Finset Filter Real

theorem round_parameters {η : ℝ} (ep : 0 < η) :
    ∃ r L : ℝ, 0 < r ∧ r ≤ 1/4 ∧ 0 ≤ L ∧ 4*(r+2*Real.sqrt r)*(L+30) ≤ η ∧
      ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ 1 ≤ r*m ∧
        513*m*Real.exp (-L^2/196) ≤ r*m/16 ∧
        (L+30)*Real.sqrt m ≤ r*m := by
  have nat : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1))).const_mul 8208
  rw [mul_zero] at lim
  obtain ⟨k,hk,hk',h⟩ := ((nat.eventually (eventually_ge_atTop 4)).and
    (((Tendsto.const_mul_atTop ep nat).eventually (eventually_ge_atTop 3000)).and
    (lim.eventually_lt_const (show (0:ℝ)<1 by norm_num)))).exists
  have kp : (0:ℝ) < k := by linarith
  let L : ℝ := 196*k
  let r : ℝ := 1/(k:ℝ)^4
  have rp : 0 < r := by unfold r; positivity
  have k1 : (1:ℝ) ≤ k := by linarith
  have lp : 0 ≤ L := by unfold L; positivity
  have cost : 8208*Real.exp (-L^2/196) ≤ r := by
    have e : -L^2/196 ≤ -(k:ℝ) := by unfold L;nlinarith
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (by norm_num))
    rw [Real.exp_neg,← one_mul (k:ℝ)] -- normalized below
    rw [one_mul]
    rw [show (k:ℝ) = (k:ℝ)*1 from (mul_one _).symm,Real.exp_nat_mul]
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
    unfold r
    rw [← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  refine ⟨r,L,rp,?_,lp,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (hk.trans (grow_pow k1 (by decide)))
  · have eq : Real.sqrt r = 1/(k:ℝ)^2 := by
      unfold r
      rw [Real.sqrt_div (by norm_num),Real.sqrt_one,
        show (k:ℝ)^4=((k:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
    rw [eq]
    have ru : r ≤ 1/(k:ℝ)^2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ k1 (by decide))
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_left ru (2*(1/(k:ℝ)^2))) (by norm_num : (0:ℝ) ≤ 4))
      (show 0 ≤ L+30 by linarith))
    unfold L
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hk' kp.le]
  · have sl : Tendsto (fun m : ℕ => r*Real.sqrt m) atTop atTop :=
      Tendsto.const_mul_atTop rp (Real.tendsto_sqrt_atTop.comp nat)
    filter_upwards [eventually_ge_atTop 2,(Tendsto.const_mul_atTop rp nat).eventually
      (eventually_ge_atTop 1),sl.eventually (eventually_ge_atTop (L+30))] with m m2 m1 more
    refine ⟨m2,m1,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right cost (show (0:ℝ) ≤ m by positivity)]
    · have h' := mul_le_mul_of_nonneg_right more (Real.sqrt_nonneg (m:ℝ))
      rw [mul_assoc,Real.mul_self_sqrt (by positivity)] at h'
      exact h'

def defect (q : ℕ) (u : ℝ) : ℝ := (u+1)*(2*q-1-u)

lemma near_ends {q : ℕ} (qp : 0 < q) (u : ℝ)
    (hu : -1 ≤ u ∧ u ≤ 2*q-1) :
    let d : ℝ := if u ≤ (q:ℝ)-1 then 1 else -1
    let p : ℝ := if u ≤ (q:ℝ)-1 then (u+1)/(2*q) else (2*q-1-u)/(2*q)
    0 ≤ p ∧ p ≤ 1 ∧ p ≤ defect q u ∧
      ∀ x : ℝ, x=0 ∨ x=1 →
        u+2*q*((x-p)*d) = 2*q-1 ∨ u+2*q*((x-p)*d) = -1 := by
  have qr : 0 < (q:ℝ) := by positivity
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qp
  dsimp only [defect]
  split_ifs with h
  · have v : (u+1)/(2*q) ≤ u+1 :=
      div_le_self (by linarith) (by linarith)
    refine ⟨div_nonneg (by linarith) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith), v.trans (by nlinarith),?_⟩
    rintro x (rfl|rfl)
    · right;field_simp;ring
    · left;field_simp;ring
  · have v : (2*q-1-u)/(2*q) ≤ 2*q-1-u :=
      div_le_self (by linarith) (by linarith)
    refine ⟨div_nonneg (by linarith) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith), v.trans (by nlinarith),?_⟩
    rintro x (rfl|rfl)
    · left;field_simp;ring
    · right;field_simp;ring

theorem round_interval (color : ColorLaw) {q : ℕ} (qp : 0 < q) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ i ∈ range m, -1 ≤ f i ∧ f i ≤ 2*q-1) →
      (∑ i ∈ range m, defect q (f i)) ≤ δ*m →
      ∃ g : ℕ → ℝ, (∀ i ∈ range m, g i = 2*(q:ℝ)-1 ∨ g i = -1) ∧
      ∀ z : ℂ, ‖z‖=1 → ‖meanPoly g (range m) z-meanPoly f (range m) z‖ ≤ ε*Real.sqrt m := by
  have qr : 0 < (q:ℝ) := by positivity
  obtain ⟨r,L,rp,ru,lp,eff,h⟩ := round_parameters (show 0 < ε/(2*q) by positivity)
  refine ⟨r^2,by positivity,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨m2,big,cost,slack⟩ := hm
  intro f hf hs
  let d (i : ℕ) : ℝ := if f i ≤ (q:ℝ)-1 then 1 else -1
  let p (i : ℕ) := if f i ≤ (q:ℝ)-1 then (f i+1)/(2*q) else (2*q-1-f i)/(2*q)
  have he (i : ℕ) (hi : i ∈ range m) := near_ends qp _ (hf i hi)
  have b : ∑ i ∈ range m,p i ≤ r^2*m :=
    (sum_le_sum (fun i hi => (he i hi).2.2.1)).trans hs
  obtain ⟨x,hx,err⟩ := near_integer_round m2 color p d
    (fun i hi => ⟨(he i hi).1,(he i hi).2.1⟩)
    (fun i => by unfold d;split_ifs <;> norm_num) rp ru lp b big cost slack
  let g (i : ℕ) := f i + 2*q*((x i-p i)*d i)
  refine ⟨g,fun i hi => (he i hi).2.2.2 _ (hx i),?_⟩
  intro z hz
  have e : meanPoly g (range m) z - meanPoly f (range m) z =
      (↑(2*(q:ℝ)):ℂ) * meanPoly (fun i => (x i - p i)*d i) (range m) z := by
    unfold meanPoly
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold g;push_cast;ring
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (err _ hz) (by positivity))
  rw [le_div_iff₀ (by positivity)] at eff
  linarith only [mul_le_mul_of_nonneg_right eff (Real.sqrt_nonneg (m:ℝ))]

#print axioms round_interval
end NewmanGeneral
