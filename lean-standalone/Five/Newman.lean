module

public import Five.Transfer
public import Five.Sharp
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

noncomputable section
namespace Newman
open Complex Real

/-- A witness can always be chosen where two of the five summands cancel.
Its order divides twice a positive difference of exponents. -/
theorem newman_root (a : Fin 5 → ℕ) (ha : Function.Injective a) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(a j)‖ ≤ 1 ∧
      ∃ i j : Fin 5, a j < a i ∧ z^(a i - a j) = -1 ∧ z^(2*(a i - a j)) = 1 := by
  obtain ⟨z,hz,⟨w,hw,hn⟩,he⟩ := newman_opposite (distinct5 ha)
  have pick : ∀ v ∈ ({z^(a 0),z^(a 1),z^(a 2),z^(a 3),z^(a 4)} : Set ℂ),
      ∃ j, v = z^(a j) := by
    intro v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  obtain ⟨i,hi⟩ := pick _ hw
  obtain ⟨j,hj⟩ := pick _ hn
  have nz : z ≠ 0 := by intro e; rw [e,norm_zero] at hz; norm_num at hz
  have step (p q : ℕ) (l : q ≤ p) (e : z^p = -(z^q)) :
      q < p ∧ z^(p-q) = -1 ∧ z^(2*(p-q)) = 1 := by
    have m : z^(p-q) = -1 := by
      apply mul_right_cancel₀ (pow_ne_zero q nz)
      rw [← pow_add,Nat.sub_add_cancel l,e,neg_one_mul]
    refine ⟨?_,m,?_⟩
    · by_contra! h
      rw [Nat.sub_eq_zero_of_le h,pow_zero] at m
      norm_num at m
    · rw [mul_comm,pow_mul,m]; norm_num
  refine ⟨z,hz,by rwa [Fin.sum_univ_five],?_⟩
  rcases le_total (a i) (a j) with l | l
  · exact ⟨j,i,step _ _ l (by rw [← hi,← hj])⟩
  · exact ⟨i,j,step _ _ l (by rw [← hi,← hj,neg_neg])⟩

#print axioms newman_root

/-- All values of the Newman polynomial's modulus on the unit circle. -/
def values (a : Fin 5 → ℕ) : Set ℝ :=
  {r | ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(a j)‖ = r}

theorem minimum_le_one (a : Fin 5 → ℕ) (ha : Function.Injective a) :
    ∃ m : ℝ, IsLeast (values a) m ∧ m ≤ 1 := by
  let f (z : ℂ) := ‖∑ j, z^(a j)‖
  have hc : Continuous f := by unfold f; fun_prop
  have ne : (Metric.sphere (0:ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨z,hz,hl⟩ := (isCompact_sphere _ _).exists_isMinOn ne hc.continuousOn
  have ms (x : ℂ) : x ∈ Metric.sphere (0:ℂ) 1 ↔ ‖x‖ = 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
  refine ⟨f z, ⟨⟨z,(ms z).mp hz,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hl ((ms x).mpr hx)
  · obtain ⟨w,hw,he⟩ := newman_five (distinct5 ha)
    apply le_trans (hl ((ms w).mpr hw))
    simpa only [f,Fin.sum_univ_five] using he

def exampleSupport : Fin 5 → ℕ := ![0,1,2,6,9]

theorem example_distinct : Function.Injective exampleSupport := by
  unfold Function.Injective
  decide

theorem example_eq (z : ℂ) : (∑ j, z^(exampleSupport j)) = examplePoly z := by
  rw [Fin.sum_univ_five]
  change z^0 + z^1 + z^2 + z^6 + z^9 = _
  rw [pow_zero,pow_one]
  rfl

theorem example_min : IsLeast (values exampleSupport) 1 := by
  simpa only [values,example_eq] using sharp

/-- Mercer's quantity μ(5), expressed as a greatest element. -/
theorem mu_five :
    IsGreatest {m : ℝ | ∃ a : Fin 5 → ℕ, Function.Injective a ∧ IsLeast (values a) m} 1 := by
  refine ⟨⟨exampleSupport,example_distinct,example_min⟩,?_⟩
  rintro m ⟨a,ha,hm⟩
  obtain ⟨r,hr,h⟩ := minimum_le_one a ha
  exact (hm.2 hr.1).trans h

theorem equality_point {z : ℂ} (hz : ‖z‖ = 1) : ‖examplePoly z‖ = 1 ↔ z = -1 := by
  constructor
  · intro h
    have e := example_identity hz
    rw [h,one_pow,sub_self] at e
    have eq := (mul_eq_zero.mp e.symm).resolve_right
      (octic_pos ((abs_re_le_norm z).trans hz.le)).ne'
    have r : z.re = -1 := by linarith
    have i := Complex.sq_norm_sub_sq_re z
    rw [r,hz] at i
    apply Complex.ext <;> simp only [neg_re,one_re,neg_im,one_im,neg_zero]
    · exact r
    · nlinarith
  · rintro rfl; exact example_at_neg_one

theorem real_example : (⨅ t : ℝ, level (fun j => (exampleSupport j:ℝ)) t) = 1 := by
  have inj : Function.Injective (fun j => (exampleSupport j:ℝ)) := by
    intro x y he
    exact example_distinct (Nat.cast_injective (R:=ℝ) he)
  apply le_antisymm (real_five _ inj)
  apply le_ciInf
  intro t
  let z := Complex.exp ((t:ℂ)*I)
  have he (k : ℕ) : Complex.exp (I * (↑(k:ℝ) : ℂ) * t) = z^k := by
    unfold z
    rw [← Complex.exp_nat_mul, ofReal_natCast]; congr 1;ring
  simp only [he,example_eq]
  exact example_lower (Complex.norm_exp_ofReal_mul_I _)

/-- Hayman–Lingham 7.33 at length five, including attainment of the outer supremum. -/
theorem hayman_five :
    IsGreatest {m : ℝ | ∃ f : Fin 5 → ℝ, Function.Injective f ∧
      (⨅ t : ℝ, ‖∑ j, Complex.exp (I * (f j : ℂ) * t)‖) = m} 1 := by
  refine ⟨⟨fun j => (exampleSupport j:ℝ),?_, real_example⟩,?_⟩
  · intro x y he
    exact example_distinct (Nat.cast_injective (R:=ℝ) he)
  · rintro _ ⟨f,hf,rfl⟩
    exact real_five _ hf

#print axioms minimum_le_one
#print axioms example_min
#print axioms mu_five
#print axioms equality_point
#print axioms real_example
#print axioms hayman_five
end Newman

#check Newman.newman_root
#check Newman.minimum_le_one
#check Newman.mu_five
#check Newman.equality_point
#check Newman.transfer
#check Newman.real_five
#check Newman.hayman_five
