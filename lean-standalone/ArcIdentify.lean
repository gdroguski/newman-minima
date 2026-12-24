module

public import ArcCoverage
public import ArcBounds

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

open Finset
variable {J : Type} [Fintype J] {H : ℕ} {τ η : ℝ} (n : J → ℕ) [∀ i,NeZero (n i)]
    (s : J → ℝ) (T : J → Fin H → ℝ) (A : ∀ i,ZMod (n i) → ℂ)

def expected (P : Profile H τ η) (m k : ℕ) (w : Cells n H) :=
  mainTerm P w.2.2 (-s w.1) (center (loc n T w)) (A w.1 w.2.1) m k

lemma wrapped (t : ℝ) (k : ℕ) (y : ℝ) :
    turn (-(k:ℝ)*center t + y) = turn (k*t + y) := by
  rw [show -(k:ℝ)*center t + y = k*t+y+((-(k:ℤ)*offset t:ℤ):ℝ) by
    unfold center;push_cast;ring,turn_shift]

lemma leading (P : Profile H τ η) (hp : 0 < H) (nz : ∀ i,s i ≠ 0) (m k : ℕ) :
    ∃ (h : Fin H) (y χ : ℝ), 0 ≤ χ ∧ χ ≤ 1 ∧
      (∑ w,2*(expected n s T A P m k w).re) = paired n (term n s T A k h y 1 χ) := by
  let t := (k:ℝ)/m
  have pick : ∃ (h : Fin H) (y χ : ℝ), 0 ≤ χ ∧ χ ≤ 1 ∧
      ∀ i l, (∑ j, expected n s T A P m k ⟨i,l,j⟩) = term n s T A k h y 1 χ i l := by
    by_cases active : ∃ h,region P h t
    · obtain ⟨h,a⟩ := active
      refine ⟨h,m*P.Φ h t,Real.sqrt (P.p h t),Real.sqrt_nonneg _,
        (Real.sqrt_le_one.mpr (P.small h t a).2),?_⟩
      intro i l
      rw [sum_eq_single h]
      · simp only [expected,mainTerm,term,loc,Int.cast_natCast]
        rw [ite_eq_left a,neg_mul (s i),sub_neg_eq_add,wrapped,saddle_eval _ _ _ _ _ (nz i)]
        unfold t;push_cast;ring
      · intro j _ ne
        have no : ¬ region P j t := fun e => ne (P.unique t j h e a)
        simp only [expected,mainTerm,Int.cast_natCast]
        exact ite_eq_right no
      · simp
    · push Not at active
      refine ⟨⟨0,hp⟩,0,0,le_rfl,zero_le_one,?_⟩
      intro i l
      rw [sum_eq_zero]
      · rw [term,saddle_eval _ _ _ _ _ (nz i)];simp
      intro j _
      simp only [expected,mainTerm,Int.cast_natCast]
      exact ite_eq_right (active j)
  obtain ⟨h,y,χ,c0,c1,e⟩ := pick
  refine ⟨h,y,χ,c0,c1,?_⟩
  unfold paired Cells
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type,← e i,Complex.re_sum,← mul_sum]

#print axioms leading

end NewmanGeneral.Osc

