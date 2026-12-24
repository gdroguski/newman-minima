module

public import General
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Rotated root averages for the nonnegative gap polynomial. -/
noncomputable section
namespace NewmanGeneral
open Finset Complex Real
open scoped ComplexConjugate
variable {n D : ℕ}

def tone (k : ℤ) (t : ℝ) : ℂ := E ((k:ℝ)*t)
@[simp] lemma tone_zero (t : ℝ) : tone 0 t = 1 := by simp [tone]
@[simp] lemma tone_norm (k : ℤ) (t : ℝ) : ‖tone k t‖ = 1 := E_norm _
lemma tone_add (j k : ℤ) (t : ℝ) : tone (j+k) t = tone j t * tone k t := by
  simp [tone,add_mul,E_add]
lemma tone_neg (k : ℤ) (t : ℝ) : tone (-k) t = conj (tone k t) := by
  simp [tone,E_neg]
lemma tone_sub (j k : ℤ) (t : ℝ) : tone (j-k) t = tone j t * conj (tone k t) := by
  rw [sub_eq_add_neg,tone_add,tone_neg]

def angle (D : ℕ) (u : ℝ) (j : ℕ) := u/D + j*(2*π/D)

lemma samples_zero (hd : 0 < D) (u : ℝ) (k : ℤ) (ne : ¬ (D:ℤ) ∣ k) :
    (∑ j ∈ range D, tone k (angle D u j)) = 0 := by
  have d0 : (D:ℝ) ≠ 0 := by positivity
  let z := E (k*(2*π/D))
  have epow (j : ℕ) : E (k*(j*(2*π/D))) = z^j := by
    unfold z E
    rw [← Complex.exp_nat_mul]
    push_cast;congr 1;ring
  have zd : z^D = 1 := by
    rw [← epow,mul_div_cancel₀ _ d0]
    unfold E
    convert exp_int_mul_two_pi_mul_I k using 2
    push_cast;ring
  have zn : z ≠ 1 := by
    intro eq
    obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp eq
    have e := congrArg Complex.im hm
    simp at e
    have f : (k:ℝ) = D*(m:ℝ) := by
      field_simp at e
      exact e
    exact ne ⟨m,by exact_mod_cast f⟩
  have zero : ∑ j ∈ range D, z^j = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr zn)
    rw [geom_sum_mul,zd,sub_self,zero_mul]
  simp only [tone,angle,mul_add,E_add,epow,← mul_sum,zero,mul_zero]

lemma samples (hd : 0 < D) (u : ℝ) (k : ℤ) (lo : -(2*D:ℤ)<k) (hi : k<2*(D:ℤ)) :
    (∑ j ∈ range D, tone k (angle D u j)) =
      (D:ℂ) * ((if k=0 then 1 else 0) +
      (if k=(D:ℤ) then 1 else 0)*E u + (if k= -(D:ℤ) then 1 else 0)*conj (E u)) := by
  have hp : (0:ℤ) < D := by omega
  have non : (D:ℤ) ≠ -(D:ℤ) := by omega
  have d0 : (D:ℝ) ≠ 0 := by positivity
  have e (j : ℕ) : tone D (angle D u j) = E u := by
    have es : E (j*(2*π)) = 1 := by
      unfold E
      convert exp_int_mul_two_pi_mul_I (j:ℤ) using 2
      push_cast;ring
    unfold tone angle
    rw [Int.cast_natCast,show (D:ℝ)*(u/D+j*(2*π/D))=u+j*(2*π) by field_simp,
      E_add,es,mul_one]
  by_cases z : k=0
  · subst k;simp [hd.ne',show (0:ℤ) ≠ D by omega]
  by_cases a : k=(D:ℤ)
  · subst k;simp [e,non,hd.ne']
  by_cases b : k= -(D:ℤ)
  · subst k;simp [tone_neg,e,non.symm,hd.ne']
  have nd : ¬(D:ℤ) ∣ k := by
    rintro ⟨l,rfl⟩
    have left : -2 < l := by nlinarith
    have right : l < 2 := by nlinarith
    rcases (show l = -1 ∨ l = 0 ∨ l = 1 by omega) with rfl|rfl|rfl <;> simp_all
  rw [samples_zero hd u k nd]
  simp [z,a,b]

def diff (a : Fin n → ℤ) (p : Fin n × Fin n) : ℤ := a p.1 - a p.2
def count (a : Fin n → ℤ) (k : ℤ) : ℕ := #{p | diff a p = k}

lemma count_opp (a : Fin n → ℤ) (k : ℤ) : count a (-k) = count a k := by
  unfold count
  rw [card_filter,card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : a i - a j = k
  · simp [diff,e,show a j - a i = -k by omega]
  · simp [diff,e,show a j - a i ≠ -k by omega]

lemma count_zero {a : Fin n → ℤ} (ha : Function.Injective a) : count a 0 = n := by
  simp [count,card_filter,Fintype.sum_prod_type,diff,sub_eq_zero,ha.eq_iff,-sum_boole]

structure Diameter (a : Fin n → ℤ) (D : ℕ) : Prop where
  pos : 0 < D
  bounds : ∀ p, -(D:ℤ) ≤ diff a p ∧ diff a p ≤ D
  unique : count a D = 1

def gap (a : Fin n → ℤ) (C : ℝ) (t : ℝ) := height (coords a) t ^2 - C

lemma gap_series (a : Fin n → ℤ) (C t : ℝ) :
    (gap a C t : ℂ) = (∑ p, tone (diff a p) t) - C := by
  unfold gap height
  rw [Complex.ofReal_sub,Fintype.sum_prod_type,← normSq_eq_norm_sq,← mul_conj]
  rw [map_sum,Finset.sum_mul]
  simp only [diff,tone_sub,Finset.mul_sum]
  rfl

def moment (a : Fin n → ℤ) (D : ℕ) (C u : ℝ) (k : ℤ) : ℂ :=
  ∑ j ∈ range D, (gap a C (angle D u j) : ℂ) * tone k (angle D u j)

lemma moment_formula {a : Fin n → ℤ} (h : Diameter a D) (C u : ℝ)
    {k : ℤ} (lo : 0 ≤ k) (hi : k < D) :
    moment a D C u k = (D:ℂ) * (count a k + (count a ((D:ℤ)-k) : ℂ)*E u +
      (count a (-(D:ℤ)-k) : ℂ)*conj (E u) - (if k=0 then (C:ℂ) else 0)) := by
  have eq (p : Fin n × Fin n) :
      (∑ j ∈ range D, tone (diff a p+k) (angle D u j)) =
        (D:ℂ) * ((if diff a p= -k then 1 else 0) +
        (if diff a p=(D:ℤ)-k then 1 else 0)*E u +
        (if diff a p= -(D:ℤ)-k then 1 else 0)*conj (E u)) := by
    have := h.bounds p
    rw [samples h.pos _ _ (by omega) (by omega)]
    simp only [show diff a p+k=0 ↔ diff a p= -k by omega,
      show diff a p+k=(D:ℤ) ↔ diff a p=(D:ℤ)-k by omega,
      show diff a p+k= -(D:ℤ) ↔ diff a p= -(D:ℤ)-k by omega]
  have ek : (∑ j ∈ range D, tone k (angle D u j)) = if k=0 then (D:ℂ) else 0 := by
    rw [samples h.pos _ _ (by omega) (by omega)]
    simp only [ite_eq_right (by omega : k ≠ (D:ℤ)),ite_eq_right (by omega : k ≠ -(D:ℤ))]
    split_ifs <;> ring
  unfold moment
  simp only [gap_series,sub_mul,sum_mul,← tone_add,sum_sub_distrib,← mul_sum,ek]
  rw [sum_comm]
  simp only [eq,← mul_sum, sum_add_distrib,← sum_mul, sum_boole]
  unfold count
  have cc := count_opp a k
  unfold count at cc
  rw [cc]
  split_ifs <;> ring

#print axioms moment_formula
end NewmanGeneral
