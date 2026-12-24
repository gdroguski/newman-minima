module

public import Sampling
public import Window

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Complex Real
open scoped ComplexConjugate

/-- Fejér kernel divided by M. -/
def mass (M : ℕ) (t : ℝ) :=
  ‖∑ j : Fin M, E ((j.val:ℝ)*t)‖^2 / (M:ℝ)^2

lemma mass_nonneg (M : ℕ) (t : ℝ) : 0 ≤ mass M t := by unfold mass;positivity

def ix {M : ℕ} (p : Fin M × Fin M) : ℤ := p.1.val - (p.2.val:ℤ)

lemma mass_fourier (M : ℕ) (t : ℝ) :
    (mass M t : ℂ) * (M:ℂ)^2 = ∑ p : Fin M × Fin M, tone (ix p) t := by
  by_cases e : M = 0
  · subst M;simp
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast e
  rw [mass,Complex.ofReal_div,Complex.ofReal_pow (M:ℝ),Complex.ofReal_natCast,
    div_mul_cancel₀ _ (pow_ne_zero _ hn),← normSq_eq_norm_sq,← mul_conj,
    map_sum,sum_mul,Fintype.sum_prod_type]
  simp only [ix,tone_sub,Finset.mul_sum]
  simp only [tone,Int.cast_natCast]

lemma mass_partition {M : ℕ} (mp : 0 < M) (t : ℝ) :
    ∑ j ∈ range M, mass M (t - angle M 0 j) = 1 := by
  have h (p : Fin M × Fin M) :
      ∑ j ∈ range M, tone (ix p) (t-angle M 0 j) = (if p.1=p.2 then (M:ℂ) else 0) := by
    by_cases e : p.1 = p.2
    · simp [e,ix]
    have sm : -(M:ℤ) < -ix p ∧ -ix p < M := by unfold ix;omega
    have nd : ¬ (M:ℤ) ∣ -ix p := by
      intro hd
      have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      unfold ix at z
      exact e (Fin.ext (by omega))
    have q (j : ℕ) : tone (ix p) (t-angle M 0 j) =
        tone (ix p) t * tone (-(ix p)) (angle M 0 j) := by
      simp only [tone,Int.cast_neg,neg_mul,mul_add,mul_neg,sub_eq_add_neg,E_add]
    simp only [q,← Finset.mul_sum,samples_zero mp 0 _ nd,mul_zero,ite_eq_right e]
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (pow_ne_zero 2 (show (M:ℂ) ≠ 0 by exact_mod_cast mp.ne'))
  rw [Complex.ofReal_sum,Finset.sum_mul]
  simp only [mass_fourier]
  rw [sum_comm]
  simp only [h,Fintype.sum_prod_type]
  simp [sq]

lemma mass_tail_point {M : ℕ} (t : ℝ) :
    mass M t * ‖E t - 1‖^2 ≤ 4 / (M:ℝ)^2 := by
  have conv (i : ℕ) : E (i*t) = (E t)^i := by
    unfold E; rw [← Complex.exp_nat_mul];push_cast;congr 1;ring
  have num : ‖∑ j : Fin M, E ((j.val:ℝ)*t)‖ * ‖E t - 1‖ ≤ 2 := by
    simp only [conv]
    rw [Fin.sum_univ_eq_sum_range (fun j => E t ^ j),← norm_mul,geom_sum_mul]
    apply le_trans (norm_sub_le _ _)
    rw [norm_pow,E_norm,one_pow,norm_one]
    norm_num
  rw [mass,div_mul_eq_mul_div,← mul_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [show 0 ≤ ‖∑ j : Fin M, E ((j.val:ℝ)*t)‖ * ‖E t - 1‖ by positivity]

def signal (M : ℕ) (s : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ range M, s j * mass M (t - angle M 0 j)

lemma signal_local {M : ℕ} (mp : 0 < M) (s : ℕ → ℝ) (t c : ℝ)
    (bad : Finset ℕ) (sub : bad ⊆ range M) (hc : |c| ≤ 1) (hs : ∀ i ∈ range M, |s i| ≤ 1)
    (agree : ∀ i ∈ range M, i ∉ bad → s i = c) :
    |signal M s t - c| ≤ 2 * ∑ i ∈ bad, mass M (t - angle M 0 i) := by
  let f (i : ℕ) := mass M (t-angle M 0 i)
  have e : signal M s t - c = ∑ i ∈ range M, (s i-c)*f i := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,f,mass_partition mp,mul_one,signal]
  rw [e,← sum_subset sub (fun i hi hb => by rw [agree i hi hb,sub_self,zero_mul]),mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (show 0 ≤ f i from mass_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hs i (sub hi)]))
    (mass_nonneg M _)

/-- Pair-indexed modulation. Each pair having a given frequency receives
the same correction. Its size is controlled by the active fraction of the mesh. -/
def mode (M : ℕ) (s : ℕ → ℝ) (k : ℤ) : ℂ :=
  ∑ j ∈ range M, (s j : ℂ)*tone k (-angle M 0 j)

lemma mode_bound (M : ℕ) (s : ℕ → ℝ) (k : ℤ) :
    ‖mode M s k‖ ≤ ∑ j ∈ range M, |s j| := by
  apply le_trans (norm_sum_le _ _)
  simp

lemma signal_fourier (M : ℕ) (s : ℕ → ℝ) (t : ℝ) :
    (↑(signal M s t) : ℂ) * (M:ℂ)^2 =
      ∑ p : Fin M × Fin M, mode M s (ix p)*tone (ix p) t := by
  rw [signal,Complex.ofReal_sum,Finset.sum_mul]
  simp only [Complex.ofReal_mul,mul_assoc,mass_fourier,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [mode,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [tone,sub_eq_add_neg,mul_add,E_add]
  ring

lemma probability_margin {g r v η w : ℝ} (pos : 0 < r) (lo : 0 ≤ g) (hi : g ≤ 1-4*r)
    (el : r ≤ η) (eu : η ≤ 3*r) (wl : 0 ≤ w) (wu : w ≤ 1) (small : |v| ≤ r/2*w) :
    0 ≤ g+η*w+v ∧ g+η*w+v ≤ 1 ∧ |(g+η*w+v)-g| ≤ 4*r*w := by
  obtain ⟨l,h⟩ := abs_le.mp small
  have u := mul_le_mul_of_nonneg_right eu wl
  have d := mul_le_mul_of_nonneg_right el wl
  have rw' := mul_le_mul_of_nonneg_left wu pos.le
  refine ⟨by nlinarith,by nlinarith,abs_le.mpr ⟨by nlinarith,by nlinarith⟩⟩

#print axioms mass_partition
#print axioms mass_tail_point
#print axioms signal_local
#print axioms signal_fourier
#print axioms probability_margin
end NewmanGeneral
