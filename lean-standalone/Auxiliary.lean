module

public import OptimalRatio

@[expose] public section
noncomputable section
namespace NewmanGeneral.Seed
open Finset Real

variable {I J : Type} [Fintype I] [Fintype J]

def phase (v : I → ℤ) (x : I → ℝ) : ℝ := ∑ i, (v i:ℝ) * x i

def value (v : J → I → ℤ) (c : J → ℝ) (x : I → ℝ) : ℝ :=
  ∑ j, c j * Real.cos (phase (v j) x)

def energy (c : J → ℝ) : ℝ := (∑ j, c j ^ 2) / 2

def Free (v : J → I → ℤ) : Prop :=
  (∀ j, ∃ i, v j i ≠ 0) ∧
  ∀ j k, j ≠ k → ∃ a b, v j a*v k b ≠ v j b*v k a

def vec (v : J → I → ℤ) (i : J × Bool) : I → ℤ := if i.2 then v i.1 else -(v i.1)
def weight (c : J → ℝ) (i : J × Bool) : ℝ := c i.1 / 2

omit [Fintype I] [Fintype J] in
lemma Free.nz {v : J → I → ℤ} (h : Free v) (i : J × Bool) : vec v i ≠ 0 := by
  obtain ⟨j,b⟩ := h.1 i.1
  intro e
  have t := congrFun e j
  unfold vec at t
  split_ifs at t <;> simp [b] at t

omit [Fintype I] [Fintype J] in
lemma Free.inj {v : J → I → ℤ} (h : Free v) : Function.Injective (vec v) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  by_cases ij : i = j
  · subst j
    obtain ⟨a,ha⟩ := h.1 i
    have z := congrFun e a
    cases s <;> cases t <;> simp [vec] at z ⊢ <;> omega
  · obtain ⟨a,b,ne⟩ := h.2 i j ij
    have ea := congrFun e a
    have eb := congrFun e b
    exfalso;apply ne
    cases s <;> cases t <;> simp [vec] at ea eb <;> first | rw [ea,eb];ring | rw [← ea,← eb];ring

lemma pair_energy (c : J → ℝ) : ∑ i, weight c i ^ 2 = energy c := by
  rw [Fintype.sum_prod_type,energy]
  simp only [Fintype.sum_bool,weight,div_pow, ← sum_div, sum_add_distrib]
  ring

lemma shifted (v : J → I → ℤ) (c : J → ℝ) (x : I → ℝ) (t : ℝ) :
    ∑ i, weight c i * Real.cos (t+phase (vec v i) x) =
      value v c x * Real.cos t := by
  rw [Fintype.sum_prod_type,value,sum_mul]
  apply sum_congr rfl
  intro j _
  have e : phase (-v j) x = -phase (v j) x := by simp [phase,neg_mul]
  simp only [Fintype.sum_bool,vec,weight,ite_true,Bool.false_eq_true,ite_false,e,
    Real.cos_add,Real.cos_neg,Real.sin_neg]
  ring

abbrev Atom (J : Type) := Option ((J × Bool) ⊕ ((J × Bool) × (J × Bool)))

def index (v : J → I → ℤ) : Atom J → I → ℤ
  | none => 0
  | some (.inl i) => vec v i
  | some (.inr (i,j)) => vec v i - vec v j

def factor (c : J → ℝ) (a b : ℝ) : Atom J → ℝ
  | none => 1
  | some (.inl i) => (b-a)*weight c i
  | some (.inr (i,j)) => -(weight c i * weight c j)

def aggregate (v : J → I → ℤ) (c : J → ℝ) (a b : ℝ) (u : I → ℤ) : ℝ := by
  classical
  exact ∑ i with index v i = u, factor c a b i

lemma aggregate_zero {v : J → I → ℤ} (c : J → ℝ) (a b : ℝ) (h : Free v) :
    aggregate v c a b 0 = 1-energy c := by
  classical
  rw [aggregate,sum_filter,Fintype.sum_option,Fintype.sum_sum_type]
  simp only [index,factor,ite_true, h.nz, ite_false, sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type]
  simp only [sub_eq_zero,h.inj.eq_iff,sum_ite_eq,mem_univ,ite_true,← sq,sum_neg_distrib,
    pair_energy]
  ring

lemma raw (v : J → I → ℤ) (c : J → ℝ) (a b : ℝ) (x : I → ℝ) (t : ℝ) :
    ∑ i, factor c a b i * Real.cos (t+phase (index v i) x) =
      (1+(b-a)*value v c x - value v c x ^ 2) * Real.cos t := by
  let P := value v c x
  have step (i : J × Bool) :
      ∑ j, -(weight c i * weight c j) * Real.cos (t+phase (vec v i-vec v j) x)
        = -(weight c i * (P * Real.cos (t+phase (vec v i) x))) := by
    have sh := shifted v c x (-(t+phase (vec v i) x))
    rw [Real.cos_neg] at sh
    unfold P
    rw [← sh,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    have e : phase (vec v i-vec v j) x = phase (vec v i) x - phase (vec v j) x := by
      simp only [phase,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]
    rw [e,show t+(phase (vec v i) x-phase (vec v j) x) =
      -(-(t+phase (vec v i) x)+phase (vec v j) x) by ring,Real.cos_neg]
    ring
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type (f:=fun a₂ : (J × Bool) × (J × Bool) => factor c a b (some (.inr a₂)) * Real.cos (t+phase (index v (some (.inr a₂))) x))]
  have z : phase (0:I → ℤ) x = 0 := by simp [phase]
  simp only [index,factor,z,add_zero,one_mul,step]
  have e := shifted v c x t
  have rr : ∑ i, weight c i*(P*Real.cos (t+phase (vec v i) x)) = P*(P*Real.cos t) := by
    conv => rhs; rw [show P*Real.cos t = _ from e.symm,mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [sum_neg_distrib,rr]
  simp only [mul_assoc, ← mul_sum,e]
  unfold P;ring

#print axioms raw
end NewmanGeneral.Seed
