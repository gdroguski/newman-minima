module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Synthesis

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Filter Finset Real MeasureTheory
open scoped Topology ComplexConjugate

abbrev UC := C(AddCircle (1:ℝ), ℂ)

def envelope (C : ℝ) (m : ℕ) (k : ℤ) := if k = 0 then 0 else C / ((m:ℝ) + |(k:ℝ)|)^2

lemma env_bounded {C : ℝ} (cp : 0 ≤ C) (m : ℕ) (k : ℤ) :
    ‖envelope C m k‖ ≤ C*(1/(k:ℝ)^2) := by
  by_cases zero : k=0
  · simp [zero,envelope]
  have z : (k:ℝ) ≠ 0 := by exact_mod_cast zero
  rw [envelope,ite_eq_right zero,Real.norm_eq_abs,abs_of_nonneg (by positivity),← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_left cp (sq_pos_of_ne_zero z)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (abs_nonneg (k:ℝ)),sq_abs (k:ℝ)]

lemma env_sum {C : ℝ} (cp : 0 ≤ C) (m : ℕ) : Summable (envelope C m) :=
  Summable.of_norm_bounded
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left C)
    (env_bounded cp m)

lemma env_limit {C : ℝ} (cp : 0 ≤ C) :
    Tendsto (fun m => ∑' k, envelope C m k) atTop (𝓝 0) := by
  have lim (k : ℤ) : Tendsto (fun m => envelope C m k) atTop (𝓝 0) := by
    by_cases zero : k=0
    · simp [envelope,zero]
    simp only [envelope,ite_eq_right zero]
    have t : Tendsto (fun m : ℕ => (m:ℝ) + |(k:ℝ)|) atTop atTop :=
      tendsto_atTop_mono (f:=fun m : ℕ => (m:ℝ))
        (fun _ => le_add_of_nonneg_right (abs_nonneg _)) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp t)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (g:=fun _ => (0:ℝ))
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left C)
    lim (Eventually.of_forall (env_bounded cp))

def exterior (F : UC) (m : ℕ) (C : ℝ) :=
  ∀ k : ℤ, k < 0 ∨ (m:ℤ) ≤ k → ‖fourierCoeff F k‖ ≤ C/((m:ℝ) + |(k:ℝ)|)^2

def modes (m : ℕ) : Finset ℤ := (range m).image Nat.cast

lemma external {F : UC} {m : ℕ} (mp : 0 < m) {C : ℝ} (e : exterior F m C)
    (k : ℤ) (hk : k ∉ modes m) : ‖fourierCoeff F k‖ ≤ envelope C m k := by
  have h : k < 0 ∨ (m:ℤ) ≤ k := by
    by_contra! h
    exact hk (mem_image.mpr ⟨k.toNat,mem_range.mpr (by omega),by omega⟩)
  rw [envelope,ite_eq_right (by omega : k≠0)]
  exact e k h

lemma real_coeff {F : UC} (symm : ∀ t,F (-t) = conj (F t)) (k : ℤ) :
    ((fourierCoeff F k).re:ℂ) = fourierCoeff F k := by
  apply Complex.conj_eq_iff_re.mp
  unfold fourierCoeff
  rw [← integral_conj]
  have e (x : AddCircle (1:ℝ)) :
      conj (fourier (-k) x • F x) = fourier (-k) (-x) • F (-x) := by
    rw [smul_eq_mul,smul_eq_mul,map_mul,symm]
    congr 1
    rw [fourier_apply (x:=-x),smul_neg,fourier_neg']
  simp_rw [e]
  exact integral_neg_eq_self (fun x : AddCircle (1:ℝ) => fourier (-k) x • F x) _

lemma reconstruct {F : UC} {m : ℕ} (mp : 0 < m) {C : ℝ} (cp : 0 ≤ C)
    (e : exterior F m C) (x : AddCircle (1:ℝ)) :
    ‖F x - ∑ k ∈ modes m, fourierCoeff F k * fourier k x‖ ≤ ∑' k,envelope C m k := by
  have sm : Summable (fourierCoeff F) := by
    apply Summable.of_norm_bounded_eventually (env_sum cp m)
    filter_upwards [(modes m).finite_toSet.compl_mem_cofinite] with k hk
    exact external mp e k hk
  let r (k : ℤ) := fourierCoeff F k * fourier k x
  let t (k : ℤ) := if k ∈ modes m then r k else 0
  have whole : HasSum r (F x) := has_pointwise_sum_fourier_series_of_summable sm x
  have fin : HasSum t (∑ k ∈ modes m,r k) := by
    have hh : HasSum t (∑ k ∈ modes m,t k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
    rwa [sum_congr rfl (fun k hk => show t k=r k from ite_eq_left hk)] at hh
  have sub := whole.sub fin
  have bd (k : ℤ) : ‖r k - t k‖ ≤ envelope C m k := by
    by_cases mem : k ∈ modes m
    · rw [show t k = r k from ite_eq_left mem,sub_self,norm_zero]
      unfold envelope;split <;> positivity
    rw [show t k=0 from ite_eq_right mem,sub_zero]
    unfold r
    rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one]
    exact external mp e k mem
  rw [← sub.tsum_eq]
  exact (norm_tsum_le_tsum_norm sub.summable.norm).trans
    (sub.summable.norm.tsum_le_tsum bd (env_sum cp m))
#print axioms env_limit
#print axioms real_coeff
#print axioms reconstruct
end NewmanGeneral.FiniteWave
