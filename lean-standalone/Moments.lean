module

public import Sampling

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Complex Real
open scoped ComplexConjugate
variable {n D : ℕ} {a : Fin n → ℤ} {C : ℝ}

lemma moment_zero (h : Diameter a D) (ha : Function.Injective a) (C u : ℝ) :
    moment a D C u 0 = (D:ℂ) * (n + E u + conj (E u) - C) := by
  rw [moment_formula h _ _ le_rfl (by exact_mod_cast h.pos)]
  simp [count_zero ha,count_opp,h.unique]

lemma moment_pos (h : Diameter a D) (C u : ℝ) {k : ℤ} (lo : 0 < k) (hi : k < D) :
    moment a D C u k = (D:ℂ) * (count a k + (count a ((D:ℤ)-k):ℂ)*E u) := by
  have z : count a (-(D:ℤ)-k) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have := (mem_filter.mp hv).2
    have := (h.bounds v).1
    omega
  rw [moment_formula h _ _ lo.le hi]
  simp [z,lo.ne']

lemma moment_norm (a : Fin n → ℤ) (D : ℕ) (u : ℝ)
    (nn : ∀ t, 0 ≤ gap a C t) (k : ℤ) :
    ‖moment a D C u k‖ ≤ (moment a D C u 0).re := by
  unfold moment
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul,tone_norm,mul_one,tone_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (nn _),← Complex.ofReal_sum,ofReal_re]
  exact le_rfl

lemma moment_neg (a : Fin n → ℤ) (D : ℕ) (C u : ℝ) (k : ℤ) :
    moment a D C u (-k) = conj (moment a D C u k) := by
  simp [moment,tone_neg,map_sum]

lemma symmetry (h : Diameter a D) (ha : Function.Injective a)
    (nn : ∀ t, 0 ≤ gap a C t) (strong : (n:ℝ)-3 < C) {k : ℤ} (lo : 0 < k) (hi : k < D) :
    count a k = count a ((D:ℤ)-k) := by
  have ne := moment_norm a D π nn k
  rw [moment_pos h _ _ lo hi,moment_zero h ha,E_pi] at ne
  have e : (count a k:ℂ) + count a ((D:ℤ)-k) * (-1:ℂ) =
      (↑((count a k:ℝ) - count a ((D:ℤ)-k)):ℂ) := by
    push_cast; ring
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast] at ne
  have er : ((D:ℂ) * (n + (-1:ℂ) + conj (-1:ℂ) - C)).re =
      (D:ℝ) * (n-2-C) := by simp; left;ring
  rw [er] at ne
  have dp : (0:ℝ) < D := by exact_mod_cast h.pos
  have bd := le_of_mul_le_mul_left ne dp
  have lt : |(count a k:ℝ)-count a ((D:ℤ)-k)| < 1 := by linarith
  have int : |(count a k:ℤ)-count a ((D:ℤ)-k)| < 1 := by exact_mod_cast lt
  have := abs_lt.mp int
  omega

/-- Entries of a nonnegative quadratic form on chosen test frequencies. -/
def entry (a : Fin n → ℤ) (D : ℕ) (C u : ℝ) (x y : ℤ) (b c : ℂ) : ℝ :=
  (b * conj c * moment a D C u (x-y)).re

lemma entry_swap (x y : ℤ) (b c : ℂ) (u : ℝ) :
    entry a D C u x y b c = entry a D C u y x c b := by
  unfold entry
  rw [← neg_sub x y,moment_neg,← conj_re (b*conj c*_)]
  simp only [map_mul,starRingEnd_self_apply]
  ring_nf

lemma positive_form (u : ℝ) (nn : ∀ t, 0 ≤ gap a C t)
    (x : Fin 4 → ℤ) (b : Fin 4 → ℂ) :
    0 ≤ ∑ i, ∑ j, entry a D C u (x i) (x j) (b i) (b j) := by
  let f (t : ℝ) := ∑ i, b i * tone (x i) t
  have fact (t : ℝ) :
      (gap a C t:ℂ) * (f t * conj (f t)) =
        ∑ i, ∑ j, b i*conj (b j) * ((gap a C t:ℂ)*tone (x i-x j) t) := by
    unfold f
    rw [map_sum,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,tone_sub]
    ring
  have eq : (∑ i, ∑ j, b i*conj (b j) * moment a D C u (x i-x j)) =
      ∑ l ∈ range D, (gap a C (angle D u l):ℂ) *
        (f (angle D u l)*conj (f (angle D u l))) := by
    simp only [moment,mul_sum,fact]
    rw [sum_comm (s:=range D)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  have z : (∑ i, ∑ j, entry a D C u (x i) (x j) (b i) (b j)) =
      (∑ i, ∑ j, b i*conj (b j) * moment a D C u (x i-x j)).re := by
    simp only [entry,Complex.re_sum]
  rw [z,eq,Complex.re_sum]
  apply sum_nonneg
  intro l _
  rw [mul_conj,← ofReal_mul,ofReal_re]
  exact mul_nonneg (nn _) (normSq_nonneg _)

#print axioms symmetry
#print axioms positive_form
end NewmanGeneral
