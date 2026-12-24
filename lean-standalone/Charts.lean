module

public import Amplify

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Filter Finset Real Seed
open scoped BigOperators

/-- Two coordinates suffice, regardless of the dimension of the seed. -/
structure Chart {I J : Type} [Fintype I] (P : ℕ) (a : J → I → ℤ) where
  Y : ZMod P × ZMod P → I → ℤ
  box : J → Equiv.Perm (ZMod P × ZMod P)
  on_row : ∀ i s t, site P (a i) (Y (box i (s,t))) = s
  off_row : ∀ i j, i ≠ j → ∀ s,
    Function.Bijective (fun t => site P (a j) (Y (box i (s,t))))

variable {I J : Type} [Fintype I] [Fintype J]

def cross (a : J → I → ℤ) (g v : I → ℤ) (i j : J) :=
  dot (a i) g * dot (a j) v - dot (a j) g * dot (a i) v

lemma transversal {a : J → I → ℤ} {g : I → ℤ} (fr : Free a) (gp : ∀ i, dot (a i) g ≠ 0) :
    ∃ v, ∀ i j, i ≠ j → cross a g v i j ≠ 0 := by
  classical
  let L (w : J × J) (t : I) := dot (a w.1) g * a w.2 t - dot (a w.2) g * a w.1 t
  let s : Finset (J × J) := univ.filter (fun w => w.1 ≠ w.2)
  have ex (w : J × J) (hw : w ∈ s) : ∃ t, L w t ≠ 0 := by
    rcases w with ⟨i,j⟩
    obtain ⟨x,y,h⟩ := fr.2 i j (mem_filter.mp hw).2
    by_contra! hz
    have X : dot (a i) g*a j x-dot (a j) g*a i x=0 := hz x
    have Y : dot (a i) g*a j y-dot (a j) g*a i y=0 := hz y
    apply h
    apply mul_left_cancel₀ (gp i)
    linear_combination a i x*Y-a i y*X
  obtain ⟨v,_,hk⟩ := dot_avoid L s (fun _ => True) trivial (by intros; trivial) (by
    intro w hw
    obtain ⟨l,hl⟩ := ex w hw
    exact ⟨Pi.single l 1,trivial, by simp [dot,Pi.single_apply,mul_ite,hl]⟩)
  refine ⟨v,fun i j ne => ?_⟩
  have e : cross a g v i j = dot (L (i,j)) v := by
    unfold cross
    conv => lhs; arg 1; arg 2; unfold dot
    conv => lhs; arg 2; arg 2; unfold dot
    conv => rhs; unfold dot
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl;intro t _
    unfold L;ring
  rw [e]
  exact hk _ (by simp [s,ne])

variable {P : ℕ} [Fact P.Prime]
omit [Fintype J] in
lemma create_chart (a : J → I → ℤ) (g v : I → ℤ)
    (A0 : ∀ i, (dot (a i) g:ZMod P) ≠ 0)
    (C0 : ∀ i j, i ≠ j → (cross a g v i j : ZMod P) ≠ 0) :
    Nonempty (Chart P a) := by
  let A (i : J) := (dot (a i) g:ZMod P)
  let B (i : J) := (dot (a i) v:ZMod P)
  let Y (x : ZMod P × ZMod P) (t : I) := g t*x.1.val + v t*x.2.val
  have val (i : J) (x : ZMod P × ZMod P) :
      site P (a i) (Y x) = A i*x.1+B i*x.2 := by
    have e : dot (a i) (Y x) = dot (a i) g*x.1.val+dot (a i) v*x.2.val := by
      unfold dot Y
      rw [sum_mul,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [site,e]
    simp [A,B]
  let box (i : J) : Equiv.Perm (ZMod P × ZMod P) :=
    { toFun := fun x => ((x.1-B i*x.2)/A i,x.2)
      invFun := fun x => (A i*x.1+B i*x.2,x.2)
      left_inv := by
        intro x; have nz : A i ≠ 0 := A0 i
        apply Prod.ext
        · dsimp;field_simp;ring
        · rfl
      right_inv := by
        intro x; have nz : A i ≠ 0 := A0 i
        apply Prod.ext
        · dsimp;field_simp;ring
        · rfl }
  refine ⟨Y,box,?_,?_⟩
  · intro i s t
    rw [val]
    change A i*((s-B i*t)/A i)+B i*t=s
    have nz : A i ≠ 0 := A0 i
    field_simp;ring
  intro i j ne s
  apply (Finite.injective_iff_bijective).mp
  intro x y he
  dsimp only at he
  rw [val,val] at he
  change A j*((s-B i*x)/A i)+B j*x=A j*((s-B i*y)/A i)+B j*y at he
  have nz : A i ≠ 0 := A0 i
  have cn : A i*B j - A j*B i ≠ 0 := by
    have := C0 i j ne
    unfold cross at this;push_cast at this;exact this
  apply mul_left_cancel₀ cn
  field_simp at he
  linear_combination he

omit [Fact P.Prime] in
theorem large_chart {a : J → I → ℤ} {g : I → ℤ} (fr : Free a)
    (gp : ∀ i, dot (a i) g ≠ 0) (N : ℕ) :
    ∃ P : ℕ, N < P ∧ Nonempty (Chart P a) := by
  obtain ⟨v,hv⟩ := transversal fr gp
  let M := (∑ i, (dot (a i) g).natAbs) + ∑ i, ∑ j,(cross a g v i j).natAbs
  obtain ⟨p,hp,pprime⟩ := Nat.exists_infinite_primes (M+N+1)
  have : Fact p.Prime := ⟨pprime⟩
  have lift (z : ℤ) (hz : z ≠ 0) (le : z.natAbs ≤ M) : (z:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega))
  refine ⟨p,by omega,create_chart a g v (fun i => lift _ (gp i) ?_)
    (fun i j ne => lift _ (hv i j ne) ?_)⟩
  · apply le_trans _ (Nat.le_add_right _ _)
    exact single_le_sum (f:=fun i => (dot (a i) g).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  · apply le_trans _ (Nat.le_add_left _ _)
    exact (single_le_sum (f:=fun k => (cross a g v i k).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans (single_le_sum (f:=fun k => ∑ l,(cross a g v k l).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
#print axioms large_chart
end NewmanGeneral.FiniteWave
