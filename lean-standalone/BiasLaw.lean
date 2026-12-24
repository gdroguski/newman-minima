module

public import BiasGeometry

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Complex Real

/-- All sufficiently long odd blocks with the two centered coefficient values. -/
def Bias (q : ℕ) (c : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ f : ℕ → ℝ,
    (∀ i ≤ 2*N, f i = 2*(q:ℝ)-1 ∨ f i = -1) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      2*c*Real.sqrt ((q:ℝ)*N) ≤ ‖meanPoly f (range (2*N+1)) z‖ ∧
      ‖meanPoly f (range (2*N+1)) z‖ ≤ D*Real.sqrt N

def biasProb (q N W M b : ℕ) (f : ℕ → ℝ) (r η u : ℝ) (j : ℤ) :=
  (q:ℝ)⁻¹ * prob N W M b f r η u j

structure BiasBox (q N W M b : ℕ) (f : ℕ → ℝ) (r η u : ℝ) : Prop where
  mp : 0 < M
  qp : 0 < q
  rp : 0 < r
  tiny : r ≤ 1/16
  el : r ≤ η
  eu : η ≤ 3*r
  sign : ∀ i ≤ 2*N, f i = 2*(q:ℝ)-1 ∨ f i = -1
  room : |u| * (2*b/M) ≤ r/2

variable {q N W M b : ℕ} {r η u : ℝ} {f : ℕ → ℝ}

lemma BiasBox.point (h : BiasBox q N W M b f r η u) (k : ℤ) :
    let p := biasProb q N W M b f r η u k
    0 ≤ p ∧ p ≤ 1 ∧ p*(1-p) ≤ 8*r +
      (if k ∈ band (N+2*W) \ band N then (1:ℝ) else 0) := by
  have temp : Margins N W M b (fun _ => 1) r η u :=
    ⟨h.mp,h.rp,h.tiny,h.el,h.eu,fun _ _ => Or.inl rfl,h.room⟩
  obtain ⟨a,c⟩ := temp.correction k
  obtain ⟨x,y,z,t⟩ := taper_props N W k
  have l := h.rp
  have s := h.tiny
  have qp : (0:ℝ)<q := by exact_mod_cast h.qp
  have q1 : (1:ℝ)≤q := by exact_mod_cast h.qp
  let v := prob N W M b f r η u k
  have ranges : 0 ≤ v ∧ v ≤ q ∧ (k ∉ band (N+2*W) \ band N →
      (v ≤ q*(8*r) ∨ q*(1-8*r) ≤ v)) := by
    unfold v prob
    by_cases hk : k ∈ band N
    · rw [z hk,centered,ite_eq_left hk]
      have w := hk;rw [band,mem_Icc] at w
      rcases h.sign (k+N).toNat (by omega) with e|e
      · rw [e]
        refine ⟨?_,?_,fun _ => Or.inr ?_⟩ <;> nlinarith
      · rw [e]
        refine ⟨?_,?_,fun _ => Or.inl ?_⟩ <;> nlinarith
    · rw [centered,ite_eq_right hk,mul_zero,add_zero]
      refine ⟨by linarith, by linarith,fun no => Or.inl ?_⟩
      rw [t (fun hw => no (mem_sdiff.mpr ⟨hw,hk⟩))]
      nlinarith
  dsimp only [biasProb]
  change 0 ≤ (q:ℝ)⁻¹*v ∧ (q:ℝ)⁻¹*v ≤ 1 ∧ (q:ℝ)⁻¹*v*(1-(q:ℝ)⁻¹*v) ≤ _
  rw [← div_eq_inv_mul]
  have low := div_nonneg ranges.1 qp.le
  have high := (div_le_iff₀ qp).mpr (show v ≤ 1*q by simpa using ranges.2.1)
  refine ⟨low,high,?_⟩
  split_ifs with hk
  · nlinarith
  · rcases ranges.2.2 hk with e|e
    · have h' : v/q ≤ 8*r := (div_le_iff₀ qp).mpr (by linarith)
      nlinarith
    · have h' : 1-8*r ≤ v/q := (le_div_iff₀ qp).mpr (by linarith)
      nlinarith

lemma BiasBox.variance (h : BiasBox q N W M b f r η u) (sz : N+2*W ≤ M) :
    variance (moved M (biasProb q N W M b f r η u)) (range (2*M+1)) ≤
      (2*(M:ℝ)+1)*(8*r)+4*W := by
  let p := biasProb q N W M b f r η u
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

#print axioms BiasBox.variance
end NewmanGeneral
