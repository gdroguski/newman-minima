module

public import Width

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Filter Finset Seed Real
variable {J : Type} [Fintype J]

/-- Simultaneous integer approximation with distinct denominators and room for one more. -/
theorem distinct_slopes (lo hi : J → ℝ) (pos : ∀ i, 0 < lo i) (gap : ∀ i, lo i < hi i) :
    ∃ (K : ℝ) (b : J → ℕ), 0 < K ∧ Function.Injective b ∧
      ∀ i, 0 < b i ∧ K*lo i < b i ∧ (b i:ℝ)+1 < K*hi i := by
  let M := Fintype.card J + 1
  let j := Fintype.equivFin J
  have pm : 0 < M := by unfold M; omega
  have jm (i : J) : (j i).val+1 < M := Nat.succ_lt_succ (j i).isLt
  have ev : ∀ᶠ K : ℝ in atTop, ∀ i, 2*(M:ℝ)+1 < K*(hi i-lo i) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop ((2*(M:ℝ)+1)/(hi i-lo i))] with x h
    exact (div_lt_iff₀ (sub_pos.mpr (gap i))).mp h
  obtain ⟨K,kp,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and ev).exists
  let n (i : J) := ⌊K*lo i/M⌋₊
  let b (i : J) := (n i+1)*M + ((j i).val+1)
  have rem (i : J) : b i % M = (j i).val + 1 := by
    unfold b
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (jm i)]
  refine ⟨K,b,kp,?_,?_⟩
  · intro i l eq
    have d := congrArg (fun u => u % M) eq
    change b i % M = b l % M at d
    rw [rem,rem] at d
    exact j.injective (Fin.ext (Nat.succ.inj d))
  intro i
  have nlo : (n i:ℝ)*M ≤ K*lo i :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by have := pos i; positivity))
  have nh : K*lo i < ((n i:ℝ)+1)*M :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  -- Add a full period first to leave room for every residue class.
  refine ⟨by unfold b;omega,?_,?_⟩
  · unfold b;push_cast;linarith
  · have u : ((j i).val:ℝ)+1 < M := by exact_mod_cast jm i
    unfold b;push_cast;linarith [hk i]

def size (r : J → ℝ) (b : J → ℕ) := ∑ i,r i/(b i:ℝ)

theorem proportions {e : ℝ} (ep : 0 < e) (es : e ≤ 1/100)
    (r c : J → ℝ) (rp : ∀ i, 0 < r i) (cn : ∀ i, c i ≠ 0) (en : energy c ≤ 1) :
    ∃ (K : ℝ) (b : J → ℕ), 0 < K ∧ Function.Injective b ∧
    (∀ i, 0 < b i) ∧ 2*K*size r b < 1 ∧
    ∀ L : ℕ, 0 < L → ∀ i,
      (1-6*e)*c i^2 ≤ 4*r i*(K*L)/(modulus b L i:ℝ) ∧
      4*r i*(K*L)/(modulus b L i:ℝ) ≤ (1-2*e)*c i^2 := by
  have p (i : J) := sq_pos_of_ne_zero (cn i)
  have l : 0 < 1-6*e := by linarith
  have u : 0 < 1-2*e := by linarith
  obtain ⟨K,b,kp,inj,h⟩ := distinct_slopes
    (fun i => 4*r i/((1-2*e)*c i^2)) (fun i => 4*r i/((1-6*e)*c i^2))
    (fun i => by have := rp i;have := p i;positivity)
    (fun i => div_lt_div_of_pos_left (by have := rp i;positivity) (mul_pos l (p i))
      (mul_lt_mul_of_pos_right (by linarith) (p i)))
  have ub (i : J) : K*(4*r i) < b i*((1-2*e)*c i^2) := by
    have v := (h i).2.1
    rwa [← mul_div_assoc,div_lt_iff₀ (mul_pos u (p i))] at v
  refine ⟨K,b,kp,inj,fun i => (h i).1,?_,?_⟩
  · have E : (∑ i,c i^2) ≤ 2 := by unfold energy at en; linarith
    have x : 4*K*size r b ≤ (1-2*e)*∑ i,c i^2 := by
      unfold size;rw [mul_sum,mul_sum]
      apply sum_le_sum;intro i _
      have bp : (0:ℝ)<b i := by exact_mod_cast (h i).1
      rw [← mul_div_assoc,div_le_iff₀ bp]
      linarith only [ub i]
    linarith [mul_le_mul_of_nonneg_left E u.le]
  intro L Lp i
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast Lp
  have v := (h i).2.2
  rw [← mul_div_assoc,lt_div_iff₀ (mul_pos l (p i))] at v
  unfold modulus;push_cast
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left v.le (by positivity : 0 ≤ (L:ℝ)),
      mul_le_mul_of_nonneg_left L1 (mul_pos l (p i)).le]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (ub i).le (by positivity : 0 ≤ (L:ℝ)),mul_pos u (p i)]

#print axioms proportions
end NewmanGeneral.FiniteWave
