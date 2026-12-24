module

public import ArcSpacing

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

open Finset
variable {J : Type} [Fintype J] {H : ℕ} {τ η : ℝ} (n : J → ℕ) [∀ i,NeZero (n i)]
    (s : J → ℝ) (T : J → Fin H → ℝ)

lemma shrink {w x : ℝ} (hp : 0 < H) (P : Profile H τ η)
    (wp : 0<w) (bound : w ≤ 2*H*x) : w*P.D < x := by
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(H:ℝ))
  linarith only [bound,mul_lt_mul_of_pos_left P.cap wp]

theorem coverage (hp : 0 < H) (ts : τ ≤ 1/4) (P : Profile H τ η)
    (rm : Room n (fun i => |s i|) T) (nz : ∀ i,s i ≠ 0)
    (cover : 1-τ ≤ 2*∑ i,(n i:ℝ)* |s i|)
    (V : Cells n H → Block τ)
    (L : ∀ w,(V w).l = |center (loc n T w)| - wt n s w*P.D)
    (R : ∀ w,(V w).r = |center (loc n T w)| + wt n s w*P.D) :
    Layout V univ 0 (1/2) ∧ spare V univ 0 (1/2) ≤ τ := by
  have pos (i : Cells n H) : 0 < wt n s i := abs_pos.mpr (nz _)
  constructor
  · refine ⟨by norm_num,?_,?_,?_⟩
    · intro i _
      rw [L];exact sub_pos.mpr (shrink hp P (pos i) (margins n s T rm i).1)
    · intro i _
      rw [R];linarith only [shrink hp P (pos i) (margins n s T rm i).2]
    intro i _ j _ ne
    rw [R,L,R,L]
    have e := shrink hp P (add_pos (pos i) (pos j)) (apart n s T rm i j ne)
    rcases lt_or_ge (|center (loc n T i)|) (|center (loc n T j)|) with a|a
    · rw [abs_of_neg (sub_neg.mpr a)] at e
      left;linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr a)] at e
      right;linarith
  · have total : (∑ i,(V i).width) = 2*H*P.D*(∑ i,(n i:ℝ)* |s i|) := by
      have ex (i : Cells n H) : (V i).width = 2*wt n s i*P.D := by
        rw [Block.width,L,R];ring
      simp only [ex,Cells,Fintype.sum_sigma,Fintype.card_prod,Nat.cast_mul,wt,
        sum_const,card_univ,Fintype.card_fin,ZMod.card,nsmul_eq_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro i _;ring
    unfold spare
    rw [total]
    have tp : 0 ≤ 1-τ := by linarith
    have le := mul_le_mul P.low cover tp (by have := P.dp; positivity)
    linarith only [le,sq_nonneg τ]

#print axioms coverage

end NewmanGeneral.Osc

