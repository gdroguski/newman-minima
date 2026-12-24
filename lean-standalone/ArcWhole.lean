module

public import ArcChain
public import ArcCircle

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

open Finset
def lifted {τ : ℝ} (B : Block τ) (m : ℕ) (k : ℤ) := (Real.sqrt m:ℂ)*B.coeff m k

theorem circle_of_layout {ι : Type} [Fintype ι] {τ : ℝ} (tp : 0<τ) (ts : τ ≤ 1/4)
    (T : ι → Block τ) (lay : Layout T univ 0 (1/2))
    (short : spare T univ 0 (1/2) ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∃ U : UC,
      (∀ x, U (-x)=conj (U x)) ∧ (∀ x,Band τ (U x)) ∧ exterior U m C ∧
      ∀ k : ℕ, |realPart U m k - (∑ i,2*(lifted (T i) m k).re)| ≤ 2*τ + 256*Real.sqrt τ := by
  have one (_ : ℕ) : Band τ (1:ℂ) := by simp [Band,tp.le]
  obtain ⟨V,hv,left,right,bd⟩ :=
    chain (u:=1/8) (v:=1/8) (p:=1/4) (q:=3/4) tp ts lay
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) one one
  obtain ⟨F,C,cp,symm,sz,eq,out⟩ := folded hv left right
  refine ⟨C,cp,?_⟩
  filter_upwards [bd,eventually_gt_atTop 0] with m e mp
  refine ⟨F m,symm m,sz m,out _ mp,fun k => ?_⟩
  have t := e k
  have b : toll τ (1/4) (3/4) ((k:ℝ)/m) ≤ 128*Real.sqrt τ := by
    unfold toll;split <;> first | exact le_rfl | positivity
  let Z := moment 0 (1/2) (V m) k - ∑ i,(T i).coeff m k
  have error : Real.sqrt m * ‖Z‖ ≤ τ+128*Real.sqrt τ := t.trans (add_le_add short b)
  have ex : realPart (F m) m k - (∑ i,2*(lifted (T i) m k).re) = 2*Real.sqrt m*Z.re := by
    unfold Z lifted FiniteWave.realPart
    rw [eq]
    simp only [Complex.sub_re,Complex.add_re,Complex.conj_re,Complex.re_sum,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← mul_sum]
    ring
  rw [ex,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt m),mul_assoc]
  have z := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm Z) (Real.sqrt_nonneg (m:ℝ))).trans error
  linarith only [z]

#print axioms circle_of_layout

end NewmanGeneral.Osc

