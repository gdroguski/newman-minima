module

public import Laurent

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Complex Real
open scoped ComplexConjugate

def dir (N : ℕ) (t : ℝ) : ℝ := (∑ k ∈ band N, tone k t).re
lemma dir_eq (N : ℕ) (t : ℝ) : (dir N t:ℂ) = ∑ k ∈ band N, tone k t := by
  apply conj_eq_iff_re.mp
  rw [map_sum]
  refine sum_bij' (fun k _ => -k) (fun k _ => -k) ?_ ?_ ?_ ?_ ?_
  · simp [mem_band]
  · simp [mem_band]
  · simp
  · simp
  · intro j _;rw [tone_neg]

lemma dir_near (N : ℕ) {t : ℝ} (tp : 0 ≤ t) (h : N*t ≤ 1) :
    (2*(N:ℝ)+1)/2 ≤ dir N t := by
  rw [dir,Complex.re_sum]
  have e : (2*(N:ℝ)+1)/2 = ∑ _k ∈ band N, (1:ℝ)/2 := by
    rw [sum_const,band_card,nsmul_eq_mul];push_cast;ring
  rw [e]
  apply sum_le_sum
  intro i hi
  have b : |(i:ℝ)| ≤ N := by exact_mod_cast mem_band.mp hi
  have u : |(i:ℝ)*t| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg tp]
    exact (mul_le_mul_of_nonneg_right b tp).trans h
  rw [tone,E,exp_ofReal_mul_I_re]
  obtain ⟨_,_⟩ := abs_le.mp u
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=(i:ℝ)*t)]

lemma dir_far (N : ℕ) {t : ℝ} (tp : 0 < t) (hi : t ≤ π) :
    |dir N t| ≤ 4/t := by
  have e : (dir N t:ℂ) * tone N t = ∑ j ∈ range (2*N+1), (E t)^j := by
    rw [dir_eq,← translate_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← tone_add,sub_add_cancel,tone,E,E,← Complex.exp_nat_mul]
    push_cast;congr 1;ring
  have l : ‖(dir N t:ℂ)*tone N t*(E t-1)‖ ≤ 2 := by
    rw [e,geom_sum_mul]
    apply le_trans (norm_sub_le _ _)
    rw [norm_pow,E_norm,one_pow,norm_one];norm_num
  rw [norm_mul,norm_mul,tone_norm,mul_one,Complex.norm_real,Real.norm_eq_abs] at l
  have u := chord t (by rwa [abs_of_pos tp])
  rw [abs_of_pos tp] at u
  rw [le_div_iff₀ tp]
  nlinarith [mul_le_mul_of_nonneg_left u (abs_nonneg (dir N t))]

def pairs (N W : ℕ) := band (N+W) ×ˢ band W
def plusIx (p : ℤ × ℤ) := p.1 + p.2
def taper (N W : ℕ) (k : ℤ) : ℝ :=
  (mult (pairs N W) plusIx k : ℝ) / (2*(band W).card)
def flatPart (N W : ℕ) (t : ℝ) : ℝ :=
  dir (N+W) t * dir W t / (2*(band W).card)

lemma pair_loc {N W : ℕ} (p : ℤ × ℤ) (hp : p ∈ pairs N W) :
    plusIx p ∈ band (N+2*W) := by
  simp only [pairs,mem_product,band,mem_Icc] at hp
  rw [plusIx,band,mem_Icc];omega

lemma taper_props (N W : ℕ) (k : ℤ) :
    0 ≤ taper N W k ∧ taper N W k ≤ 1/2 ∧
    (k ∈ band N → taper N W k = 1/2) ∧ (k ∉ band (N+2*W) → taper N W k = 0) := by
  have wp : 0 < ((band W).card:ℝ) := by rw [band_card];positivity
  have hh : mult (pairs N W) plusIx k ≤ (band W).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp;exact (mem_product.mp (mem_filter.mp hp).1).2
    · intro p hp q hq e
      have u := (mem_filter.mp hp).2
      have v := (mem_filter.mp hq).2
      unfold plusIx at *
      exact Prod.ext (by omega) e
  unfold taper
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [show (mult (pairs N W) plusIx k:ℝ) ≤ (band W).card by exact_mod_cast hh]
  · intro hk
    have low : (band W).card ≤ mult (pairs N W) plusIx k := by
      apply card_le_card_of_surjOn Prod.snd
      intro i hi
      refine ⟨(k-i,i),mem_filter.mpr ⟨mem_product.mpr ⟨?_,hi⟩,by simp [plusIx]⟩,rfl⟩
      change i ∈ band W at hi
      rw [band,mem_Icc] at hi hk ⊢
      omega
    rw [le_antisymm hh low]
    field_simp
  · intro hk
    have z : mult (pairs N W) plusIx k = 0 := by
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨h,e⟩ := mem_filter.mp hp
      exact hk (e ▸ pair_loc p h)
    simp [z]

lemma taper_eval {N W M : ℕ} (h : N+2*W ≤ M) (t : ℝ) :
    trig M (taper N W) t = (flatPart N W t:ℂ) := by
  have wp : (2:ℂ)*(band W).card ≠ 0 := by
    rw [band_card]; exact mul_ne_zero (by norm_num) (by exact_mod_cast (show 2*W+1≠0 by omega))
  have c := collect M (pairs N W) plusIx (fun i hi => band_incl h (pair_loc i hi)) (fun k => tone k t)
  rw [pairs,sum_product] at c
  simp only [plusIx,tone_add,← mul_sum,← sum_mul,← dir_eq] at c
  rw [flatPart,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_ofNat,eq_div_iff wp,trig,sum_mul,c]
  apply sum_congr rfl
  intro k _
  have hn : ((band W).card:ℂ) ≠ 0 := right_ne_zero_of_mul wp
  unfold taper plusIx pairs;push_cast;field_simp

lemma taper_sum {N W M : ℕ} (h : N+2*W ≤ M) :
    (∑ k ∈ band M, taper N W k) = (N:ℝ)+W+1/2 := by
  have e := taper_eval h 0
  rw [trig_zero] at e
  rw [Complex.ofReal_inj] at e
  have d (k : ℕ) : dir k 0 = 2*(k:ℝ)+1 := by simp [dir,tone,band_card]
  rw [e,flatPart,d,d,band_card];push_cast;field_simp

lemma flat_near (N W : ℕ) {t : ℝ} (tp : 0 ≤ t) (h : ((N:ℝ)+W)*t ≤ 1) :
    (N:ℝ)/4 ≤ flatPart N W t := by
  have hw := dir_near W tp (by nlinarith)
  have hn := dir_near (N+W) tp (by push_cast;exact h)
  push_cast at hn
  rw [flatPart,band_card];push_cast
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hn hw (by positivity) (by linarith : 0 ≤ dir (N+W) t)]

lemma flat_far (N : ℕ) {W : ℕ} (wp : 0 < W) {t : ℝ} (tp : 0 < t) (hi : t ≤ π) :
    |flatPart N W t| ≤ 16/((W:ℝ)*t^2) := by
  rw [flatPart,abs_div,abs_mul,band_card]
  push_cast
  rw [abs_of_pos (by positivity : 0 < 2*(2*(W:ℝ)+1))]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul (dir_far _ tp hi) (dir_far _ tp hi) (abs_nonneg _) (by positivity)) (by positivity))
  field_simp
  linarith

#print axioms taper_props
#print axioms taper_eval
#print axioms flat_far
end NewmanGeneral
