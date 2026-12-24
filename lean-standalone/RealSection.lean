module

public import CircleTail

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Filter Finset Real MeasureTheory Complex
open scoped Topology ComplexConjugate

lemma coordinate_point {z : ℂ} (hz : ‖z‖=1) :
    ∃ x : AddCircle (1:ℝ), ∀ k : ℕ, fourier (k:ℤ) x = z^k := by
  let t := z.arg/(2*π)
  refine ⟨(t:AddCircle (1:ℝ)),?_⟩
  intro k
  rw [fourier_coe_apply]
  have ez : E z.arg = z := by
    simpa only [hz,ofReal_one,one_mul,E] using norm_mul_exp_arg_mul_I z
  conv => rhs; rw [← ez, E, ← Complex.exp_nat_mul]
  unfold t;push_cast
  congr 1
  have pi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

def realPart (F : UC) (m k : ℕ) := Real.sqrt m * (fourierCoeff F k).re

theorem finite_projection {C δ : ℝ} (cp : 0 ≤ C) (dp : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ F : UC, (∀ t,F (-t)=conj (F t)) →
      (∀ t, 1 ≤ ‖F t‖ ∧ ‖F t‖ ≤ 1+δ) → exterior F m C →
      ∀ z : ℂ, ‖z‖=1 → ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 1+δ ∧
        ‖meanPoly (realPart F m) (range m) z - (Real.sqrt m:ℂ)*w‖ ≤ δ*Real.sqrt m := by
  filter_upwards [eventually_gt_atTop 0,(env_limit cp).eventually_lt_const dp] with m mp tiny
  intro F symm mag e z hz
  obtain ⟨x,hx⟩ := coordinate_point hz
  refine ⟨F x,(mag x).1,(mag x).2,?_⟩
  have eq :
      meanPoly (realPart F m) (range m) z =
      (Real.sqrt m:ℂ) * ∑ k ∈ modes m,fourierCoeff F k * fourier k x := by
    unfold meanPoly modes
    rw [sum_image (Nat.cast_injective (R:=ℤ)).injOn,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [realPart,Complex.ofReal_mul,real_coeff symm,hx,mul_assoc]
  rw [eq,norm_sub_rev,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((reconstruct mp cp e x).trans tiny.le) (Real.sqrt_nonneg _)

#print axioms finite_projection
end NewmanGeneral.FiniteWave
