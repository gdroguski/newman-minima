module

public import Congruences

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset Seed

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def modulus (b : J → ℕ) (L : ℕ) (j : J) := 1+L*b j

def compatible (p : J → ℕ) : Prop :=
  ∀ i j, i ≠ j → IsCoprime (p i:ℤ) (p j:ℤ)

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma cop_of_div {x : ℤ} {L : ℕ} (dv : x ∣ (L:ℤ)) (b : J → ℕ) (i : J) :
    IsCoprime x (modulus b L i : ℤ) := by
  unfold modulus;push_cast
  exact (isCoprime_one_left.add_mul_left_left (b i:ℤ)).symm.of_isCoprime_of_dvd_left dv

omit [Fintype I] [DecidableEq J] in
lemma divisible_scale (b : J → ℕ) (inj : Function.Injective b) (g : J → ℤ)
    (gp : ∀ i, g i ≠ 0) (v : J → J → ℤ) (nz : ∀ j i, i ≠ j → v j i ≠ 0) :
    ∃ B : ℕ, 0 < B ∧ ∀ L : ℕ, B ∣ L →
      compatible (modulus b L) ∧
      (∀ j, IsCoprime 2 (modulus b L j:ℤ)) ∧
      (∀ i, IsCoprime (g i) (modulus b L i:ℤ)) ∧
      ∀ j i, i ≠ j → IsCoprime (v j i) (modulus b L j:ℤ) := by
  classical
  let f (i : J) (j : J) := (v i j).natAbs * ((b i:ℤ)-b j).natAbs
  let d (i : J) := (g i).natAbs * ∏ j ∈ univ.erase i, f i j
  let B := 2 * ∏ i, d i
  have pos : 0 < B := by
    refine Nat.mul_pos (by decide) (prod_pos fun i _ =>
      Nat.mul_pos (Int.natAbs_pos.mpr (gp i)) (prod_pos fun j hj => ?_))
    have ne := (mem_erase.mp hj).1
    exact Nat.mul_pos (Int.natAbs_pos.mpr (nz i j ne)) (Int.natAbs_pos.mpr
      (sub_ne_zero.mpr (by exact_mod_cast inj.ne ne.symm)))
  refine ⟨B,pos,?_⟩
  intro L div
  have di (i : J) : d i ∣ L :=
    (dvd_mul_of_dvd_right (dvd_prod_of_mem d (mem_univ i)) 2).trans div
  have df (i j : J) (ne : j ≠ i) : f i j ∣ L :=
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (f i) (mem_erase.mpr ⟨ne,mem_univ _⟩)) _).trans (di i)
  have dv {x : ℤ} (h : x.natAbs ∣ L) : x ∣ (L:ℤ) := by
    rw [← Int.natAbs_dvd_natAbs];simpa using h
  refine ⟨?_,fun i => cop_of_div (dv (by exact (dvd_mul_right 2 _).trans div)) _ i,
    fun i => cop_of_div (dv ((dvd_mul_right _ _).trans (di i))) _ i,
    fun j i ne => cop_of_div (dv ((dvd_mul_right _ _).trans (df j i ne))) _ j⟩
  intro i j ne
  have h : ((b i:ℤ)-b j) ∣ (L:ℤ) := dv ((dvd_mul_left _ _).trans (df i j ne.symm))
  have w := (cop_of_div (dvd_refl (L:ℤ)) b j).mul_left (cop_of_div h b j)
  convert w.add_mul_left_left 1 using 1
  unfold modulus;push_cast;ring

omit [DecidableEq J] in
lemma dot_mix (a : I → ℤ) (v : J → I → ℤ) (c : J → ℤ) :
    dot a (fun k => ∑ j, v j k*c j) = ∑ j,dot a (v j)*c j := by
  simp only [dot, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- One vector, with a different primitive quadratic phase period for each row. -/
theorem shared (a v : J → I → ℤ) (p : J → ℕ) (cop : compatible p)
    (odd : ∀ i, IsCoprime 2 (p i:ℤ)) (z : ∀ i, dot (a i) (v i) = 0)
    (ok : ∀ j i, i ≠ j → IsCoprime (dot (a i) (v j)) (p j:ℤ)) :
    ∃ (u : I → ℤ) (R : J → ℤ), ∀ i,
      dot (a i) u = p i * R i ∧ IsUnit (2 * (R i : ZMod (order p i))) := by
  let r (i : J) := ∑ j ∈ univ.erase i, dot (a i) (v j) *
    ∏ k ∈ (univ.erase i).erase j,(p k:ℤ)
  refine ⟨fun k => ∑ j, v j k*(order p j:ℤ),r,fun i => ⟨?_,?_⟩⟩
  · rw [dot_mix,← sum_erase_add _ _ (mem_univ i),z,zero_mul,add_zero]
    unfold r
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    unfold order
    rw [Nat.cast_prod,← mul_prod_erase _ (fun k => (p k:ℤ))
      (mem_erase.mpr ⟨ne.symm,mem_univ _⟩ : i ∈ univ.erase j),erase_right_comm]
    ring
  · have c : IsCoprime (2*r i) (order p i:ℤ) := by
      unfold order; rw [Nat.cast_prod]
      exact IsCoprime.mul_left (IsCoprime.prod_right (fun k _ => odd k))
        (center_cop p _ (fun j => dot (a i) (v j)) (fun k _ l _ ne => cop k l ne)
          (fun j hj => ok j i (mem_erase.mp hj).1.symm))
    simpa using unit_int _ c

/-- Any tuple of lift labels can be selected simultaneously. -/
theorem lift_labels {a : J → I → ℤ} {g : I → ℤ} {p : J → ℕ}
    (cop : compatible p) (ok : ∀ i, IsCoprime (dot (a i) g) (p i:ℤ)) (m : J → ℤ) :
    ∃ u : I → ℤ, ∀ i, (p i:ℤ) ∣ dot (a i) u - m i := by
  have cn (i : J) : IsCoprime (dot (a i) g*(order p i:ℤ)) (p i:ℤ) := by
    unfold order;rw [Nat.cast_prod]
    exact (ok i).mul_left (IsCoprime.prod_left fun j hj => cop j i (mem_erase.mp hj).1)
  choose s t h using (fun i => show ∃ s t : ℤ, s*(dot (a i) g*(order p i:ℤ))+t*p i=1 from cn i)
  let c (i : J) := (order p i:ℤ)*s i*m i
  refine ⟨fun k => ∑ j, g k*c j,fun i => ?_⟩
  rw [dot_mix (a i) (fun _ => g) c,← sum_erase_add _ _ (mem_univ i),add_sub_assoc]
  apply dvd_add
  · apply dvd_sum
    intro j hj
    have dv : p i ∣ order p j :=
      dvd_prod_of_mem p (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by exact_mod_cast dv : (p i:ℤ) ∣ (order p j:ℤ)) _) _) _
  · refine ⟨-t i*m i,?_⟩
    unfold c
    linear_combination m i * h i

#print axioms divisible_scale
#print axioms shared
#print axioms lift_labels
end NewmanGeneral.FiniteWave
