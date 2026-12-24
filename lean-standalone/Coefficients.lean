module

public import Taper

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Complex Real

def centered (N : ℕ) (f : ℕ → ℝ) (i : ℤ) := if i ∈ band N then f (i+N).toNat else 0
def signedPart (N : ℕ) (f : ℕ → ℝ) (r t : ℝ) :=
  ((↑(1/2-4*r):ℂ) * trig N (fun i => f (i+N).toNat) t)

def prob (N W M b : ℕ) (f : ℕ → ℝ) (r η u : ℝ) (k : ℤ) :=
  ((taper N W k + (1/2-4*r)*centered N f k) + η*fw M k) + u*vc M b k

def backing (N W M : ℕ) (η t : ℝ) := flatPart N W t + η * (M*mass M t)

lemma prob_eval {N W M : ℕ} (h : N+2*W ≤ M) (mp : 0 < M) (b : ℕ) (f : ℕ → ℝ)
    (r η u t : ℝ) :
    trig M (prob N W M b f r η u) t =
      (backing N W M η t:ℂ) + signedPart N f r t + I * (↑(u*wing M b t):ℂ) := by
  have ec : trig M (centered N f) t = trig N (fun i => f (i+N).toNat) t := by
    unfold trig
    rw [← sum_subset (band_incl (show N ≤ M by omega))
      (show ∀ j ∈ band M, j ∉ band N → (centered N f j:ℂ)*tone j t = 0 by
        intro j _ hj;simp [centered,hj])]
    exact sum_congr rfl fun j hj => by simp [centered,hj]
  unfold prob signedPart backing
  rw [trig_add,trig_add,trig_add,trig_scale,trig_scale,trig_scale,taper_eval h,
      ec,fw_eval mp,vc_eval mp]
  push_cast;ring

lemma prob_sum {N W M : ℕ} (h : N+2*W ≤ M) (mp : 0 < M) (b : ℕ)
    (f : ℕ → ℝ) (r η u : ℝ) :
    ∑ k ∈ band M, prob N W M b f r η u k =
      (N:ℝ)+W+1/2 + (signedPart N f r 0).re + η*M := by
  have e := prob_eval h mp b f r η u 0
  rw [trig_zero] at e
  have z : flatPart N W 0 = (N:ℝ)+W+1/2 := by
    have ee := taper_eval h 0
    rw [trig_zero,taper_sum h] at ee
    exact (Complex.ofReal_injective ee).symm
  have me : mass M 0 = 1 := by simp [mass,mp.ne']
  have a := congrArg Complex.re e
  simp only [Complex.ofReal_re,add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,backing,z,me] at a
  linarith

variable {N W M b : ℕ} {r η u : ℝ} {f : ℕ → ℝ}

structure Margins (N W M b : ℕ) (f : ℕ → ℝ) (r η u : ℝ) : Prop where
  mp : 0 < M
  rp : 0 < r
  tiny : r ≤ 1/16
  el : r ≤ η
  eu : η ≤ 3*r
  sign : ∀ i ≤ 2*N, f i = 1 ∨ f i = -1
  room : |u| *(2*b/M) ≤ r/2

lemma Margins.correction (h : Margins N W M b f r η u) (k : ℤ) :
    0 ≤ η*fw M k+u*vc M b k ∧ η*fw M k+u*vc M b k ≤ 4*r := by
  obtain ⟨wl,wu⟩ := fw_range h.mp k
  have bound : |u*vc M b k| ≤ r/2*fw M k := by
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (vc_bound h.mp b k) (abs_nonneg u))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.room wl
  obtain ⟨p,_,q⟩ := probability_margin h.rp (le_refl 0) (by linarith [h.tiny]) h.el h.eu wl wu bound
  simp only [zero_add,sub_zero] at p q
  exact ⟨p,(le_abs_self _).trans (q.trans (mul_le_of_le_one_right
    (by linarith [h.rp]) wu))⟩

lemma Margins.point (h : Margins N W M b f r η u) (k : ℤ) :
    let p := prob N W M b f r η u k
    0 ≤ p ∧ p ≤ 1 ∧ p*(1-p) ≤ 8*r +
      (if k ∈ band (N+2*W) \ band N then (1:ℝ) else 0) := by
  obtain ⟨a,c⟩ := h.correction k
  obtain ⟨x,y,z,t⟩ := taper_props N W k
  have l := h.rp
  have s := h.tiny
  dsimp only [prob]
  by_cases hk : k ∈ band N
  · have nk : k ∉ band (N+2*W) \ band N := by simp [hk]
    rw [z hk,centered,ite_eq_left hk,ite_eq_right nk,add_zero]
    have w := hk;rw [band,mem_Icc] at w
    rcases h.sign (k+N).toNat (by omega) with e|e
    · rw [e,mul_one]
      set P := _ + u * vc M b k
      have pn : P ≤ 1 := by unfold P;linarith
      have pl : 1-4*r ≤ P := by unfold P;linarith
      exact ⟨by linarith,pn,by nlinarith⟩
    · rw [e,mul_neg_one]
      set P := _ + u * vc M b k
      have pn : 0 ≤ P := by unfold P;linarith
      have pl : P ≤ 8*r := by unfold P;linarith
      exact ⟨pn,by linarith,by nlinarith⟩
  · rw [centered,ite_eq_right hk,mul_zero,add_zero]
    set P := _ + u * vc M b k
    have pn : 0 ≤ P := by unfold P;linarith
    have pu : P ≤ 1 := by unfold P;linarith
    refine ⟨pn,pu,?_⟩
    by_cases hw : k ∈ band (N+2*W)
    · rw [ite_eq_left (mem_sdiff.mpr ⟨hw,hk⟩)];nlinarith
    · have pl : P ≤ 4*r := by unfold P;rw [t hw,zero_add];exact c
      split_ifs <;> nlinarith

lemma Margins.variance (h : Margins N W M b f r η u) (sz : N+2*W ≤ M) :
    variance (moved M (prob N W M b f r η u)) (range (2*M+1)) ≤
      (2*(M:ℝ)+1)*(8*r)+4*W := by
  let p := prob N W M b f r η u
  change (∑ i ∈ range (2*M+1), p (↑i-M)*(1-p (↑i-M))) ≤ _
  rw [translate_sum M (fun k => p k*(1-p k))]
  apply le_trans (sum_le_sum (fun k _ => (h.point k).2.2))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,band_card,sum_boole]
  have sub : band (N+2*W) \ band N ⊆ band M :=
    sdiff_subset.trans (band_incl sz)
  have e : (band M).filter (fun k => k ∈ band (N+2*W) \ band N) = band (N+2*W) \ band N :=
    by ext i; rw [mem_filter,and_iff_right_of_imp (fun a => sub a)]
  rw [e,card_sdiff_of_subset (band_incl (by omega)),band_card,band_card,
    show 2*(N+2*W)+1-(2*N+1)=4*W by omega]
  push_cast
  exact le_rfl

#print axioms prob_sum
#print axioms Margins.variance
end NewmanGeneral
