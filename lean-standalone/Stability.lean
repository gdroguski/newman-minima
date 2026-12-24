module

public import Powers

@[expose] public section

/-! Explicit modulus in terms of short, homogeneous integer relations. -/
noncomputable section
namespace NewmanGeneral
open Finset Filter
variable {ι : Type} [Fintype ι]

def Enough (n p : ℕ) (ε : ℝ) : Prop :=
  0 < p ∧ (2*(p:ℝ)+1)^n < (1+ε^2/((n:ℝ)^2+1))^p

theorem enough_exists (n : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ p, Enough n p ε := by
  let r := 1+ε^2/((n:ℝ)^2+1)
  have gr : 1 < r := by
    unfold r
    have := div_pos (pow_pos he 2) (show (0:ℝ)<(n:ℝ)^2+1 by positivity)
    linarith
  have conv := (tendsto_pow_const_div_const_pow_of_one_lt n gr).const_mul ((3:ℝ)^n)
  rw [mul_zero] at conv
  obtain ⟨p,hp,h⟩ := ((eventually_gt_atTop 0).and
    (conv.eventually_lt_const (by norm_num : (0:ℝ)<1))).exists
  have rp : 0 < r := by linarith
  refine ⟨p,hp,?_⟩
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos rp _), one_mul,← mul_pow] at h
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (by linarith) n) h

theorem stability {a b : ι → ℝ} {ε : ℝ} {p : ℕ} (he : 0 < ε)
    (hp : Enough (Fintype.card ι) p ε) (k : Keeps (2*p) a b) :
    floorVal a ≤ floorVal b + ε := by
  rw [← sub_le_iff_le_add,floor_iff]
  intro t
  by_contra! lt
  let N := (Fintype.card ι:ℝ)
  let X := N^2 - floorVal a ^ 2
  let Y := N^2 - height b t ^ 2
  let r := 1+ε^2/(N^2+1)
  have hb : 0 ≤ height b t := norm_nonneg _
  have hx : 0 ≤ X := sub_nonneg.mpr (pow_le_pow_left₀ (floor_nonneg a)
    ((floor_le a 0).trans (height_le a 0)) 2)
  have gap : X + ε^2 < Y := by
    unfold X Y
    nlinarith [show height b t+ε < floorVal a by linarith]
  have dl : r * X < Y := by
    apply lt_of_le_of_lt _ gap
    unfold r
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    apply add_le_add_right
    apply (div_le_iff₀ (by positivity : 0 < N^2+1)).mpr
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold X; linarith [sq_nonneg (floorVal a)]
  have rp : 0 ≤ r := by unfold r; positivity
  have step := pow_lt_pow_left₀ dl (mul_nonneg rp hx) hp.1.ne'
  rw [mul_pow] at step
  exact (not_lt_of_ge ((pow_compare k t).trans
    (mul_le_mul_of_nonneg_right hp.2.le (pow_nonneg hx p)))) step

/-- Uniform branching certificate. Any tuple that attains the higher threshold
satisfies a short equation missed by the reference tuple. -/
theorem obstruction {a b : ι → ℝ} {C ε : ℝ} {p : ℕ} (he : 0 < ε)
    (hp : Enough (Fintype.card ι) p ε) (bad : floorVal b + ε < C) (good : C ≤ floorVal a) :
    ∃ v ∈ box ι (2*p), row v b ≠ 0 ∧ row v a = 0 := by
  by_contra! h
  have k : Keeps (2*p) a b := by
    intro v hv va
    by_contra vb
    exact h v hv vb va
  exact (not_lt_of_ge (good.trans (stability he hp k))) bad

theorem dominates {a b : ι → ℝ} (h : ∀ v, row v a = 0 → row v b = 0) :
    floorVal a ≤ floorVal b := by
  by_contra! e
  have hp := sub_pos.mpr e
  obtain ⟨p,hp'⟩ := enough_exists (Fintype.card ι) (half_pos hp)
  have := stability (a:=a) (b:=b) (half_pos hp) hp' (fun v _ => h v)
  linarith

#print axioms stability
#print axioms obstruction
end NewmanGeneral
