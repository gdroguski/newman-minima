module

public import Allocation
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Filter Finset Real Seed
open scoped BigOperators

/-- A coarse design with expected loads controlled in mean square.
X indexes vectors and is allowed to be a multiset via Y. -/
def site {I : Type} [Fintype I] (P : ℕ) (v y : I → ℤ) := (dot v y : ZMod P)

def Safe {I J X : Type} [Fintype I] (a : J → I → ℤ) (g : I → ℤ)
    (P : ℕ) (Y : X → I → ℤ) (A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ (i j : J) (σ z : ℤ), (σ = 1 ∨ σ = -1) →
    2*|dot (a i) (Y x)-σ*dot (a j) (Y y)-P*z| < |dot (a i) g| + |dot (a j) g| →
    σ = 1 ∧ i = j ∧ dot (a i) (Y x)-dot (a j) (Y y)=P*z

def FeasibleLoad : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty J] (a : J → I → ℤ)
    (g : I → ℤ) (b : J → ℕ) (K : ℝ), Free a → (∀ i, dot (a i) g ≠ 0) →
    (∀ i, 0 < b i) → 0 < K → 2*K*size (fun i => (↑|dot (a i) g|:ℝ)) b < 1 →
    ∃ (P : ℕ) (X : Type) (Y : X → I → ℤ) (A : Finset X) (D : ℝ),
      0 < P ∧ 0 < D ∧ (P:ℝ)*K*D < A.card ∧ Safe a g P Y A ∧
        ∀ i (s : ZMod P), (#{x ∈ A | site P (a i) (Y x) = s}:ℝ) ≤ b i * D

variable {I J X : Type} [Fintype I]

lemma quotient_shift {P : ℕ} (p : 0 < P) (u v z : ℤ)
    (e : u-v = P*z) : u/(P:ℤ) = v/(P:ℤ) + z := by
  rw [show u=v+P*z by omega,Int.add_mul_ediv_left _ _ (by positivity : (P:ℤ) ≠ 0)]

lemma labeled {a : J → I → ℤ} {g : I → ℤ} {P : ℕ} (pp : 0 < P)
    {Y : X → I → ℤ} {A : Finset X} (safe : Safe a g P Y A)
    {p : J → ℕ} {R : ℕ} (cap : ∀ i (s : ZMod P),
      #{x ∈ A | site P (a i) (Y x) = s} * R ≤ p i) :
    ∃ (Z : Fin (A.card * R) → I → ℤ) (m : J → Fin (A.card * R) → ℤ),
      Slots a g p P Z m := by
  classical
  let e : Fin (A.card * R) ≃ (↥A × Fin R) :=
    Fintype.equivOfCardEq (by simp)
  let S (i : J) (s : ZMod P) := {x ∈ A | site P (a i) (Y x) = s}
  let idx (i : J) (s : ZMod P) := Fintype.equivFin (↥(S i s) × Fin R)
  let u (h : Fin (A.card * R)) := (e h).1.val
  let t (i : J) (h : Fin (A.card * R)) := site P (a i) (Y (u h))
  let lab (i : J) (h : Fin (A.card * R)) : ℕ := (idx i (t i h)
    (⟨u h,mem_filter.mpr ⟨(e h).1.property,rfl⟩⟩,(e h).2)).val
  have sm (i : J) (h : Fin (A.card * R)) : lab i h < p i := by
    refine lt_of_lt_of_le (Fin.isLt _) ?_
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin];exact cap i _
  have unique (i : J) (h k : Fin (A.card * R)) (ht : t i h = t i k)
      (hl : lab i h = lab i k) : h=k := by
    have q (z : Fin (A.card * R)) (s : ZMod P) (hs : t i z = s) :
        ∃ x : ↥(S i s) × Fin R, x.1.val = u z ∧ x.2 = (e z).2 ∧
          (idx i s x).val = lab i z := by
      subst s
      exact ⟨(⟨u z,mem_filter.mpr ⟨(e z).1.property,rfl⟩⟩,(e z).2),rfl,rfl,rfl⟩
    obtain ⟨x,xe,xr,xl⟩ := q h _ ht
    obtain ⟨y,ye,yr,yl⟩ := q k _ rfl
    have eq := (idx i _).injective (Fin.ext (xl.trans (hl.trans yl.symm)))
    subst y
    exact e.injective (Prod.ext (Subtype.ext (xe.symm.trans ye)) (xr.symm.trans yr))
  refine ⟨fun h => Y (u h),fun i h => (lab i h:ℤ)-dot (a i) (Y (u h))/(P:ℤ),?_⟩
  intro i j h k σ z sg overlap
  obtain ⟨s,rfl,eq⟩ := safe (u h) (e h).1.property (u k) (e k).1.property i j σ z sg overlap
  refine ⟨s,rfl,eq,?_⟩
  intro dv
  have shift := quotient_shift pp _ _ _ eq
  have et : t i h = t i k := by
    unfold t site
    rw [← sub_eq_zero,← Int.cast_sub,eq];simp
  rw [show z + ((lab i h:ℤ) - dot (a i) (Y (u h))/(P:ℤ)) -
      ((lab i k:ℤ) - dot (a i) (Y (u k))/(P:ℤ)) = (lab i h:ℤ)-lab i k by omega] at dv
  exact unique i h k et (residue_uniqueness (sm i h) (sm i k) dv)

#print axioms labeled
end NewmanGeneral.FiniteWave
