module

public import Mathlib.Analysis.Fourier.ZMod
public import Synthesis

@[expose] public section

/-! Exact quadratic phase expansion, for any odd cyclic order including composite ones. -/
noncomputable section
namespace NewmanGeneral.FiniteWave
open ZMod Finset Complex AddChar
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]
def chirp (r x : ZMod N) := stdAddChar (r*x^2)

def band (r l : ZMod N) : ℂ := dft (chirp r) l / N

lemma flat_inv (r k : ZMod N) :
    (∑ l, band r l * stdAddChar (l*k)) = chirp r k := by
  have t := congrFun (dft.symm_apply_apply (chirp r)) k
  rw [invDFT_apply,smul_eq_mul,mul_sum] at t
  refine Eq.trans (sum_congr rfl fun l _ => ?_) t
  rw [band,smul_eq_mul]
  ring

lemma flat_sum (r l : ZMod N) :
    dft (chirp r) l = ∑ x, stdAddChar (r*x^2-l*x) := by
  rw [dft_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [chirp,smul_eq_mul,← map_add_eq_mul]
  congr 1
  ring

lemma flat_size (r l : ZMod N) (unit : IsUnit (2*r)) :
    ‖dft (chirp r) l‖^2 = N := by
  let f (x : ZMod N) := r*x^2-l*x
  have reflect (x : ZMod N) : conj (stdAddChar x) = stdAddChar (-x) := by
    apply mul_right_cancel₀ (show stdAddChar x ≠ 0 from by simp [stdAddChar_apply])
    rw [← map_add_eq_mul,neg_add_cancel,map_zero_eq_one,mul_comm,mul_conj,normSq_eq_norm_sq]
    simp [stdAddChar_apply]
  have changeVar (y : ZMod N) :
      ∑ x, stdAddChar (f x - f y) =
      ∑ h, stdAddChar (f h + (2*r*h)*y) := by
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => stdAddChar (f x - f y))]
    refine sum_congr rfl fun h _ => ?_
    congr 1
    simp only [Equiv.coe_addRight,f]
    ring
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq,← mul_conj,flat_sum,map_sum,mul_sum,Complex.ofReal_natCast]
  change ∑ y, (∑ x, stdAddChar (f x)) * conj (stdAddChar (f y)) = _
  simp only [sum_mul,reflect,← map_add_eq_mul,← sub_eq_add_neg,changeVar]
  rw [sum_comm]
  have ortho (h : ZMod N) :
      ∑ y, stdAddChar (f h + (2*r*h)*y) = if h=0 then (N:ℂ) else 0 := by
    by_cases zero : h = 0
    · simp [zero,f,ZMod.card]
    have nz : 2*r*h ≠ 0 := fun h0 => zero (unit.mul_right_eq_zero.mp h0)
    simp only [map_add_eq_mul,← mul_sum,ite_eq_right zero]
    have ht : ∑ i, stdAddChar (2*r*h*i) = 0 := sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N nz)
    rw [ht, mul_zero]
  simp [ortho]

theorem flat_norm (r l : ZMod N) (unit : IsUnit (2*r)) :
    ‖band r l‖^2 * (N:ℝ) = 1 := by
  rw [band,norm_div,div_pow,flat_size _ _ unit,Complex.norm_natCast]
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
#print axioms flat_inv
#print axioms flat_norm
end NewmanGeneral.FiniteWave
