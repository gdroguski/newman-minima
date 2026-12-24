module

public import SeedEnergy

@[expose] public section
noncomputable section
namespace NewmanGeneral.Seed
open Finset Real

variable {I J : Type} [Fintype I] [Fintype J]

def pool (v : J → I → ℤ) : Finset (I → ℤ) := by
  classical
  exact univ.image (index v)

lemma pool_zero (v : J → I → ℤ) : (0:I → ℤ) ∈ pool v := by
  classical
  exact mem_image.mpr ⟨none,mem_univ _,rfl⟩

def append (v : J → I → ℤ) : (J ⊕ ↥(pool v)) → Option I → ℤ
  | .inl _, none => 0
  | .inl j, some i => v j i
  | .inr _, none => 1
  | .inr u, some i => u.val i

def extend (v : J → I → ℤ) (c : J → ℝ) (a b : ℝ) : (J ⊕ ↥(pool v)) → ℝ
  | .inl j => c j
  | .inr u => aggregate v c a b u.val / (a+b)

lemma free_append {v : J → I → ℤ} (h : Free v) : Free (append v) := by
  constructor
  · rintro (j|u)
    · obtain ⟨i,hi⟩ := h.1 j
      exact ⟨some i,hi⟩
    · exact ⟨none,by simp [append]⟩
  · rintro (j|u) (k|w) ne
    · obtain ⟨a,b,e⟩ := h.2 j k (by intro t; exact ne (congrArg _ t))
      exact ⟨some a,some b,e⟩
    · obtain ⟨i,hi⟩ := h.1 j
      exact ⟨some i,none,by simp [append,hi]⟩
    · obtain ⟨i,hi⟩ := h.1 k
      exact ⟨none,some i,by simp [append,hi]⟩
    · obtain ⟨i,hi⟩ : ∃ i, u.val i ≠ w.val i := by
        by_contra! e
        exact ne (congrArg _ (Subtype.ext (funext e)))
      exact ⟨none,some i,by simpa [append] using hi.symm⟩

lemma advance (v : J → I → ℤ) (c : J → ℝ) (a b : ℝ) (x : Option I → ℝ) :
    let P := value v c (fun i => x (some i))
    value (append v) (extend v c a b) x =
      P + ((1+(b-a)*P-P^2)*Real.cos (x none))/(a+b) := by
  classical
  let y (i : I) := x (some i)
  have agg : ∑ u ∈ pool v, aggregate v c a b u * Real.cos (x none + phase u y) =
      (1+(b-a)*value v c y-value v c y^2)*Real.cos (x none) := by
    rw [← raw]
    have incl (i : Atom J) (_ : i ∈ (univ:Finset (Atom J))) : index v i ∈ pool v :=
      mem_image_of_mem _ (mem_univ _)
    rw [← sum_fiberwise_of_maps_to incl]
    apply sum_congr rfl
    intro u _
    rw [aggregate,sum_mul]
    apply sum_congr rfl;intro i hi
    rw [(mem_filter.mp hi).2]
  dsimp only
  rw [value,Fintype.sum_sum_type]
  have p (j : J) : phase (append v (.inl j)) x = phase (v j) y := by
    rw [phase,Fintype.sum_option];simp [phase,y,append]
  have q (u : ↥(pool v)) : phase (append v (.inr u)) x = x none + phase u.val y := by
    rw [phase,Fintype.sum_option];simp [phase,y,append]
  simp only [p,q,extend]
  congr 1
  rw [← agg,← sum_attach (pool v),Finset.sum_div]
  apply sum_congr rfl;intro u _
  rw [div_mul_eq_mul_div]

lemma increase {v : J → I → ℤ} (h : Free v) (c : J → ℝ) (a b : ℝ) :
    energy c + (1-energy c)^2/(2*(a+b)^2) ≤ energy (extend v c a b) := by
  let u : ↥(pool v) := ⟨0,pool_zero v⟩
  let t (j : ↥(pool v)) := aggregate v c a b j.val / (a+b)
  have e : energy (extend v c a b) = energy c + (∑ j, t j^2)/2 := by
    unfold energy
    rw [Fintype.sum_sum_type,add_div];rfl
  have eq : t u = (1-energy c)/(a+b) := aggregate_zero c a b h ▸ rfl
  have le := single_le_sum (f:=fun i => t i^2) (fun _ _ => sq_nonneg _) (mem_univ u)
  rw [eq,div_pow] at le
  rw [e,add_le_add_iff_left, mul_comm 2, ← div_div]
  exact div_le_div_of_nonneg_right le (by norm_num)

lemma preserve {a b : ℝ} (ap : 0 < a) (bp : 0 < b) (ab : a*b = 1)
    {v : J → I → ℤ} {c : J → ℝ} (rng : ∀ x, -a ≤ value v c x ∧ value v c x ≤ b) :
    ∀ x, -a ≤ value (append v) (extend v c a b) x ∧
      value (append v) (extend v c a b) x ≤ b := by
  intro x
  rw [advance]
  let P := value v c (fun i => x (some i))
  have p : -a ≤ P ∧ P ≤ b := rng _
  let f := (P+a)*(b-P)/(a+b)
  have q : 0 ≤ f := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have e : (1+(b-a)*P-P^2)*Real.cos (x none)/(a+b) = f * Real.cos (x none) := by
    unfold f;rw [div_mul_eq_mul_div,show 1+(b-a)*P-P^2=(P+a)*(b-P) by linear_combination -ab]
  have l : f ≤ P+a := by unfold f;rw [div_le_iff₀ (by linarith)];nlinarith
  have u : f ≤ b-P := by unfold f;rw [div_le_iff₀ (by linarith)];nlinarith
  have c1 := mul_le_mul_of_nonneg_left (Real.cos_le_one (x none)) q
  have c2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (x none)) q
  change -a ≤ P + _ ∧ P + _ ≤ b
  rw [e];constructor <;> linarith

#print axioms increase
end NewmanGeneral.Seed
