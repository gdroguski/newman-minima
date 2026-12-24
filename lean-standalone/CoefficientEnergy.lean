module

public import RoundingLimit

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Filter Real Complex
open scoped ComplexConjugate

/-- The remaining analytic input. Real weights in an asymmetric interval,
with circle modulus near the largest root-mean-square value allowed by the interval. -/
def Wave (q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∃ f : ℕ → ℝ,
    (∀ i ∈ range m, -1 ≤ f i ∧ f i ≤ 2*q-1) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      (Real.sqrt (2*(q:ℝ)-1)-ε)*Real.sqrt m ≤ ‖meanPoly f (range m) z‖ ∧
      ‖meanPoly f (range m) z‖ ≤ (Real.sqrt (2*(q:ℝ)-1)+1)*Real.sqrt m

lemma discrete_parseval {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    ∑ j ∈ range m, ‖meanPoly f (range m) (E (angle m 0 j))‖^2 =
      (m:ℝ)*∑ i ∈ range m, (f i)^2 := by
  let w (j : ℕ) := angle m 0 j
  have eq (j : ℕ) :
      (↑(‖meanPoly f (range m) (E (w j))‖^2):ℂ) =
        ∑ i ∈ range m, ∑ k ∈ range m, (f i:ℂ)*f k*tone ((i:ℤ)-k) (w j) := by
    have ep (i : ℕ) : E (w j)^i = tone i (w j) := by
      unfold tone E;rw [← Complex.exp_nat_mul];push_cast;congr 1;ring
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,meanPoly,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [map_mul,Complex.conj_ofReal,ep,ep,tone_sub];ring
  have pair (i k : ℕ) (hi : i ∈ range m) (hk : k ∈ range m) :
      ∑ j ∈ range m, (f i:ℂ)*f k*tone ((i:ℤ)-k) (w j) =
        if i = k then (m:ℂ)*(f i:ℂ)^2 else 0 := by
    rw [← mul_sum]
    by_cases h : i=k
    · subst k;simp [sq];ring
    have nd : ¬ (m:ℤ) ∣ (i:ℤ)-k := by
      intro hd
      rw [mem_range] at hi hk
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      omega
    unfold w
    rw [samples_zero hm _ _ nd,ite_eq_right h,mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
  change ∑ j ∈ range m,(↑(‖meanPoly f (range m) (E (w j))‖^2):ℂ) = _
  simp only [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range m, if i=k then (m:ℂ)*(f i:ℂ)^2 else 0 :=
      sum_congr rfl fun k hk => pair i k hi hk
    _ = _ := by simp [hi]

lemma energy_defect {m q : ℕ} (hm : 0 < m) (qp : 0 < q)
    {b d δ : ℝ} (_bp : 0 < b) (bq : b^2 = 2*q-1)
    (_dp : 0 < d) (db : d ≤ b) (de : 4*b*d ≤ δ)
    (big : 2*(2*q-2)*(b+1) ≤ δ*Real.sqrt m)
    (f : ℕ → ℝ) (h : ∀ z : ℂ, ‖z‖ = 1 →
      (b-d)*Real.sqrt m ≤ ‖meanPoly f (range m) z‖ ∧
      ‖meanPoly f (range m) z‖ ≤ (b+1)*Real.sqrt m) :
    ∑ i ∈ range m, defect q (f i) ≤ δ*m := by
  have mp : (0:ℝ)<m := by positivity
  have sq : (b-d)^2*m ≤ ∑ i ∈ range m,(f i)^2 := by
    apply le_of_mul_le_mul_left _ mp
    rw [← discrete_parseval hm]
    have e : (m:ℝ)*((b-d)^2*m)=∑ _j ∈ range m,((b-d)*Real.sqrt m)^2 := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_pow,Real.sq_sqrt mp.le]
    rw [e]
    apply sum_le_sum;intro j _
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (h _ (E_norm _)).1 2
  have s : ∑ i ∈ range m,f i ≤ (b+1)*Real.sqrt m := by
    have e := (h 1 (by simp)).2
    simp only [meanPoly,one_pow,mul_one,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at e
    exact (le_abs_self _).trans e
  have expand : (∑ i ∈ range m, defect q (f i)) =
      (m:ℝ)*(2*q-1) + (2*q-2)*(∑ i ∈ range m,f i) - ∑ i ∈ range m,(f i)^2 := by
    have e : (m:ℝ)*(2*q-1)=∑ _i ∈ range m,(2*(q:ℝ)-1) := by rw [sum_const,card_range,nsmul_eq_mul]
    rw [e,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl;intro i _;unfold defect;ring
  rw [expand]
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qp
  have v := mul_le_mul_of_nonneg_right big (Real.sqrt_nonneg (m:ℝ))
  rw [mul_assoc δ,Real.mul_self_sqrt mp.le] at v
  linarith only [sq,mul_le_mul_of_nonneg_left s (show 0 ≤ 2*(q:ℝ)-2 by linarith),
    v,mul_le_mul_of_nonneg_right de mp.le,congrArg (fun x => (m:ℝ)*x) bq,
    mul_nonneg (sq_nonneg d) mp.le]

#print axioms energy_defect
end NewmanGeneral
