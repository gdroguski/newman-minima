module

public import SeedBuild

@[expose] public section
noncomputable section
namespace NewmanGeneral.Seed
open Finset Real

def Feasible (a b E : ℝ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (v : J → I → ℤ) (c : J → ℝ),
    Free v ∧ (∀ x, -a ≤ value v c x ∧ value v c x ≤ b) ∧ energy c = E

def Good (a b : ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ E : ℝ,
  Feasible a b E ∧ 1-δ ≤ E ∧ E ≤ 1

lemma step {a b E : ℝ} (ap : 0 < a) (bp : 0 < b) (ab : a*b = 1)
    (h : Feasible a b E) :
    ∃ E' : ℝ, Feasible a b E' ∧ E+(1-E)^2/(2*(a+b)^2) ≤ E' := by
  obtain ⟨I,J,fi,fj,v,c,free,rng,rfl⟩ := h
  exact ⟨_,⟨Option I, J ⊕ ↥(pool v),inferInstance,inferInstance,append v, extend v c a b,
    free_append free,preserve ap bp ab rng,rfl⟩,increase free c a b⟩

lemma cap {a b E : ℝ} (ab : a*b=1) (h : Feasible a b E) : E ≤ 1 := by
  obtain ⟨I,J,fi,fj,v,c,free,rng,rfl⟩ := h
  exact energy_cap ab free rng

theorem biased_seed {a b : ℝ} (ap : 0 < a) (bp : 0 < b) (ab : a*b=1) : Good a b := by
  intro δ dp
  by_contra! h
  let d := δ^2/(2*(a+b)^2)
  have pd : 0 < d := by unfold d;positivity
  have grow (n : ℕ) : ∃ E : ℝ, Feasible a b E ∧ n*d ≤ E := by
    induction n with
    | zero =>
      refine ⟨0,⟨Unit, Empty,inferInstance,inferInstance,Empty.elim, Empty.elim,?_,?_,?_⟩,by simp⟩
      · constructor <;> intro j <;> cases j
      · intro x;simp [value,ap.le,bp.le]
      · simp [energy]
    | succ n ih =>
      obtain ⟨E,u,lo⟩ := ih
      have nd : E < 1-δ := by
        by_contra! l;exact (h E u l).not_ge (cap ab u)
      obtain ⟨E',t,hi⟩ := step ap bp ab u
      have q : d ≤ (1-E)^2/(2*(a+b)^2) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ dp.le (by linarith) 2) (by positivity)
      refine ⟨E',t,?_⟩
      rw [Nat.cast_succ];linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/d)
  obtain ⟨E,l,r⟩ := grow k
  exact (not_lt_of_ge (r.trans (cap ab l))) ((div_lt_iff₀ pd).mp hk)

#print axioms biased_seed
end NewmanGeneral.Seed
