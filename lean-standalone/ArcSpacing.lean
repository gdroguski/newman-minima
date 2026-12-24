module

public import ArcTile

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

open Finset
def offset (t : ℝ) : ℤ := ⌊t+(1/2:ℝ)⌋
def center (t : ℝ) := (offset t:ℝ)-t

lemma center_abs (t : ℝ) : |center t| ≤ 1/2 := by
  unfold center offset
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (t+(1/2:ℝ)),Int.lt_floor_add_one (t+(1/2:ℝ))]

abbrev Cells {J : Type} (n : J → ℕ) (H : ℕ) := Σ i : J,ZMod (n i) × Fin H

variable {J : Type} [Fintype J] {H : ℕ} (n : J → ℕ) [∀ i,NeZero (n i)]
    (s : J → ℝ) (T : J → Fin H → ℝ)

def loc (w : Cells n H) := T w.1 w.2.2 + (w.2.1.val:ℝ)/n w.1
def wt (w : Cells n H) := |s w.1|

omit [Fintype J] in
lemma separation (rm : Room n (fun i => |s i|) T)
    (u v : Cells n H) (σ z : ℤ) (sg : σ=1 ∨ σ= -1) (diff : σ=1 → u ≠ v) :
    wt n s u + wt n s v ≤
      2*H* |loc n T u - σ*loc n T v - z| := by
  rcases u with ⟨i,l,h⟩
  rcases v with ⟨j,r,k⟩
  by_contra! hlt
  obtain ⟨e,rfl,rfl,eq⟩ := rm i j h k l.val r.val l.val_lt r.val_lt σ z sg hlt
  have t := ZMod.val_injective _ eq
  subst r
  exact diff e rfl

omit [Fintype J] in
lemma margins (rm : Room n (fun i => |s i|) T) (u : Cells n H) :
    wt n s u ≤ 2*H* |center (loc n T u)| ∧
    wt n s u ≤ 2*H*(1/2- |center (loc n T u)|) := by
  let t := loc n T u
  have e (z : ℤ) : wt n s u + wt n s u ≤ 2*H* |2*center t+z| := by
    have c := separation n s T rm u u (-1) (2*offset t+z) (Or.inr rfl) (by norm_num)
    have x : t-((-1:ℤ):ℝ)*t-((2*offset t+z:ℤ):ℝ) = -(2*center t+z) := by
      unfold center;push_cast;ring
    change _ ≤ 2*H* |t-((-1:ℤ):ℝ)*t-((2*offset t+z:ℤ):ℝ)| at c
    rwa [x,abs_neg] at c
  change _ ≤ 2*H* |center t| ∧ _ ≤ 2*H*(1/2- |center t|)
  constructor
  · have c := e 0;rw [Int.cast_zero,add_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at c
    linarith
  have v := center_abs t
  rcases le_total 0 (center t) with h|h
  · have p := e (-1)
    rw [abs_of_nonneg h] at v ⊢
    rw [Int.cast_neg,Int.cast_one,abs_of_nonpos (by linarith : 2*center t+(-1)≤0)] at p
    linarith
  · have p := e 1
    rw [abs_of_nonpos h] at v ⊢
    rw [Int.cast_one,abs_of_nonneg (by linarith : 0 ≤ 2*center t+1)] at p
    linarith

omit [Fintype J] in
lemma apart (rm : Room n (fun i => |s i|) T) (u v : Cells n H) (ne : u≠v) :
    wt n s u+wt n s v ≤ 2*H* abs (|center (loc n T u)| - |center (loc n T v)|) := by
  let x := loc n T u
  let y := loc n T v
  have q (σ : ℤ) (sg : σ=1 ∨ σ= -1) :
      wt n s u+wt n s v ≤ 2*H* |center x-σ*center y| := by
    have z := separation n s T rm u v σ (offset x-σ*offset y) sg (fun _ => ne)
    have e : x-σ*y-((offset x-σ*offset y:ℤ):ℝ) = -(center x-σ*center y) := by
      unfold center;push_cast;ring
    change _ ≤ 2*H* |x-σ*y-((offset x-σ*offset y:ℤ):ℝ)| at z
    rwa [e,abs_neg] at z
  have a := q 1 (Or.inl rfl)
  have b := q (-1) (Or.inr rfl)
  rw [Int.cast_one,one_mul] at a
  rw [Int.cast_neg,Int.cast_one,neg_mul,one_mul,sub_neg_eq_add] at b
  change _ ≤ 2*H* abs (|center x| - |center y|)
  rcases le_total 0 (center x) with hx|hx <;> rcases le_total 0 (center y) with hy|hy
  · rwa [abs_of_nonneg hx,abs_of_nonneg hy]
  · rwa [abs_of_nonneg hx,abs_of_nonpos hy,sub_neg_eq_add]
  · rwa [abs_of_nonpos hx,abs_of_nonneg hy,neg_sub_left,abs_neg,add_comm (center y)]
  · rwa [abs_of_nonpos hx,abs_of_nonpos hy,neg_sub_neg,abs_sub_comm]

#print axioms apart

end NewmanGeneral.Osc

