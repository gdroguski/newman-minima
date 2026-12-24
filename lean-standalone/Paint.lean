module

public import Average

@[expose] public section
open scoped BigOperators
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped Classical

def bit (p : Prop) : ℝ := if p then 1 else 0
@[simp] lemma yes {p : Prop} (hp : p) : bit p = 1 := ite_eq_left hp
@[simp] lemma no {p : Prop} (hp : ¬p) : bit p = 0 := ite_eq_right hp
lemma b0 (p : Prop) : 0 ≤ bit p := by unfold bit;split <;> norm_num
lemma b1 (p : Prop) : bit p ≤ 1 := by unfold bit;split <;> norm_num

variable {B D T S J : Type} [Fintype B] [Fintype D] [Nonempty D] [Fintype T]

lemma fresh (i : B) (g : D → ℝ) (F : (B → D) → ℝ)
    (inv : ∀ x y, (∀ j, j ≠ i → x j = y j) → F x = F y) :
    (𝔼 x, g (x i)*F x) = (𝔼 t,g t)*(𝔼 x,F x) := by
  let e := (Equiv.piSplitAt i (fun _ => D)).symm
  let W := {j : B // j ≠ i} → D
  let H (w : W) := F (e (Classical.arbitrary D,w))
  have eq (z : D × W) : F (e z) = H z.2 := by
    apply inv
    intro j hj
    simp [e,Equiv.piSplitAt_symm_apply,hj]
  have L := Fintype.expect_equiv e (fun z => g (e z i)*F (e z)) (fun x => g (x i)*F x) (by intros;rfl)
  have R := Fintype.expect_equiv e (fun z => F (e z)) F (by intros;rfl)
  have simple (z : D × W) : e z i = z.1 := by simp [e,Equiv.piSplitAt_symm_apply]
  rw [← L,← R, avg_pair,avg_pair (fun z => F (e z))]
  simp only [eq,simple,← mul_expect, Fintype.expect_const, ← expect_mul]

omit [Fintype T] in
lemma split_product (s : Finset T) (v : T → B) (g : T → D → ℝ)
    (inj : Set.InjOn v s) :
    (𝔼 x : B → D, ∏ i ∈ s, g i (x (v i))) = ∏ i ∈ s, 𝔼 z,g i z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    have inv (x y : B → D) (e : ∀ j, j ≠ v i → x j=y j) :
        (∏ j ∈ s, g j (x (v j))) = ∏ j ∈ s,g j (y (v j)) := by
      apply prod_congr rfl
      intro j hj
      have ne : v j ≠ v i := by
        intro h
        obtain rfl := inj (mem_insert_of_mem hj) (mem_insert_self ..) h
        contradiction
      rw [e (v j) ne]
    rw [fresh (v i) (g i) _ inv,ih (inj.mono (by intro j hj;exact mem_insert_of_mem hj))]

structure Paint (J S B D : Type) where
  block : S → B
  valid : S → Prop
  test : J → S → D → Prop

def Paint.hit (p : Paint J S B D) (w : B → D) (i : J) (z : S) :=
  p.valid z ∧ p.test i z (w (p.block z))

structure Sparse (p : Paint J S B D) (f : J → ℝ) (η : ℝ) [Fintype S] : Prop where
  margin : (𝔼 s, bit (¬p.valid s)) ≤ η
  collision : (𝔼 s, 𝔼 t, bit (p.block s=p.block t)) ≤ η
  color : ∀ i s, p.valid s → (𝔼 d,bit (p.test i s d)) = f i

variable [Fintype S]

lemma product_good {p : Paint J S B D} {f : J → ℝ} {η : ℝ} (sparse : Sparse p f η)
    (r : T → J) (z : T → S) (good : ∀ i,p.valid (z i))
    (inj : Function.Injective (fun i => p.block (z i))) :
    (𝔼 w, ∏ i, bit (p.hit w (r i) (z i))) = ∏ i,f (r i) := by
  simp only [Paint.hit,good,true_and]
  rw [split_product univ (fun i => p.block (z i)) (fun i d => bit (p.test (r i) (z i) d))
    inj.injOn]
  exact prod_congr rfl fun i _ => sparse.color _ _ (good i)

#print axioms product_good
end NewmanGeneral.FiniteWave
