module

public import ArcRegular

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

structure Outer where
  m : ℕ
  k : ℤ
  mp : 0 < m
  outside : k < 0 ∨ (m:ℤ) ≤ k

namespace Outer
def D (o : Outer) : ℝ := o.m + |(o.k:ℝ)|
def α (o : Outer) : ℝ := o.m / o.D
def β (o : Outer) : ℝ := o.k / o.D

lemma dp (o : Outer) : 0 < o.D := by have := o.mp;unfold D;positivity
lemma alpha (o : Outer) : 0 ≤ o.α ∧ o.α ≤ 1 :=
  ⟨div_nonneg (by positivity) o.dp.le,(div_le_one o.dp).mpr (le_add_of_nonneg_right (abs_nonneg _))⟩
lemma beta (o : Outer) : |o.β| ≤ 1 := by
  rw [β,abs_div,abs_of_pos o.dp]
  exact (div_le_one o.dp).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))

def V (o : Outer) (x : ℝ) : ℂ := rot * (↑(o.α*x-o.β):ℂ)
def dV (o : Outer) := rot * (o.α:ℂ)

lemma vder (o : Outer) (x : ℝ) : HasDerivAt o.V o.dV x := by
  unfold V dV
  simpa using! (((((hasDerivAt_id' x).const_mul o.α).sub_const o.β).ofReal_comp).const_mul rot)

lemma neg (o : Outer) (t : ℝ) : conj (o.V t) = - o.V t := by simp [V,rot];left;exact map_ofNat _ _

lemma factor (o : Outer) (t : ℝ) :
    (o.D:ℂ)*o.V t = rot*(↑((o.m:ℝ)*t-o.k):ℂ) := by
  have nz : (o.D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.dp.ne'
  unfold V α β;push_cast;field_simp

lemma low {a b : ℝ} (ap : 0 < a) (bu : b < 1) (o : Outer)
    {t : ℝ} (ht : t ∈ Icc a b) :
    min a ((1-b)/2) ≤ |o.α*t-o.β| := by
  obtain ⟨l,u⟩ := ht
  have k := o.outside
  have mp : (0:ℝ) ≤ o.m := by positivity
  unfold α β
  rw [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos o.dp,le_div_iff₀ o.dp]
  rcases k with k|k
  · have nk : (o.k:ℝ) < 0 := by exact_mod_cast k
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) o.dp.le).trans
    apply le_trans _ (le_abs_self _)
    rw [D,abs_of_neg nk]
    nlinarith
  · have k1 : (o.m:ℝ) ≤ o.k := by exact_mod_cast k
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) o.dp.le).trans
    apply le_trans _ (neg_le_abs _)
    rw [D,abs_of_nonneg (mp.trans k1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr k1) (show 0 ≤ 1+b by linarith)]

lemma regular {a b : ℝ} (ap : 0 < a) (bu : b < 1) :
    smooth a b (fun o : Outer => o.V) ∧ smooth a b (fun o : Outer => fun _ => o.dV) ∧
    smooth a b (fun (o : Outer) t => (o.V t)⁻¹) ∧ ∀ (o : Outer) t, t ∈ Icc a b → o.V t ≠ 0 := by
  have c := Real.pi_pos
  have dv (o : Outer) : ‖o.dV‖ ≤ 2*π := by
    rw [dV,norm_mul,rot_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg o.alpha.1]
    exact mul_le_of_le_one_right (by positivity) o.alpha.2
  have vs : smooth a b V := by
    refine ⟨fun o _ => o.dV,4*π,by positivity,fun o => ⟨continuousOn_const,?_⟩⟩
    intro x hx
    refine ⟨o.vder _,?_,(dv o).trans (by linarith)⟩
    have ux : |o.α*x-o.β| ≤ 2 := by
      have l := hx.1;have u := hx.2
      have h := abs_sub (o.α*x) (o.β)
      rw [abs_mul,abs_of_nonneg o.alpha.1,abs_of_pos (ap.trans_le l)] at h
      nlinarith [o.alpha.2,o.beta]
    rw [V,norm_mul,rot_norm,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ux (by positivity : 0 ≤ 2*π)).trans (by linarith)
  have f : 0 < 2*π*min a ((1-b)/2) := mul_pos (by positivity)
    (lt_min ap (by linarith))
  have g (o : Outer) t (ht : t ∈ Icc a b) : 2*π*min a ((1-b)/2) ≤ ‖o.V t‖ := by
    rw [V,norm_mul,rot_norm,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (low ap bu o ht) (by positivity)
  exact ⟨vs,smooth.const (by positivity) dv,vs.inv f g,fun o t ht => norm_pos_iff.mp
    (f.trans_le (g o t ht))⟩
end Outer
#print axioms Outer.regular

end NewmanGeneral.Osc

