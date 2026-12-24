module

public import Charts

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped BigOperators

variable {X Y S T : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]

lemma avg_pair (f : X × Y → ℝ) :
    (𝔼 x, f x) = 𝔼 x : X, 𝔼 y : Y, f (x,y) := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,
    ← sum_div]
  rw [div_div, mul_comm (Fintype.card Y : ℝ)]

lemma avg_sum (f : X → Y → ℝ) : (𝔼 x, ∑ y,f x y) = ∑ y, 𝔼 x,f x y := by
  simp only [expect_eq_sum_div_card,← sum_div];rw [sum_comm]

lemma avg_ext {f g : X → ℝ} (e : ∀ x, f x = g x) :
    (𝔼 x, f x) = 𝔼 x, g x := by rw [funext e]

lemma avg_perm (f : X → ℝ) (e : Equiv.Perm X) :
    (𝔼 x, f (e x)) = 𝔼 x, f x := Fintype.expect_equiv e _ _ (by intros;rfl)

lemma avg_bij (f : X → ℝ) {v : X → X} (b : Function.Bijective v) :
    (𝔼 x,f (v x)) = 𝔼 x,f x := avg_perm f (Equiv.ofBijective _ b)

structure PairUniform (v : T → X → S) : Prop where
  one : ∀ i (f : S → ℝ), (𝔼 x, f (v i x)) = 𝔼 z, f z
  two : ∀ i j, i ≠ j → ∀ f : S → S → ℝ,
      (𝔼 x, f (v i x) (v j x)) = 𝔼 s, 𝔼 t,f s t

variable {I J : Type} [Fintype I] {P : ℕ} [NeZero P]
  {a : J → I → ℤ}

def coords (C : Chart P a) (i : J) (x : ZMod P × ZMod P) := site P (a i) (C.Y x)

theorem coords_uniform (C : Chart P a) : PairUniform (coords C) := by
  constructor
  · intro i f
    rw [← avg_perm (fun x => f (coords C i x)) (C.box i),avg_pair]
    simp only [coords,C.on_row,Fintype.expect_const]
  · intro i j ne f
    rw [← avg_perm (fun x => f (coords C i x) (coords C j x)) (C.box i),avg_pair]
    apply avg_ext;intro s
    simp only [coords,C.on_row]
    exact avg_bij _ (C.off_row i j ne s)

abbrev Twin (P : ℕ) := (ZMod P × ZMod P) × ZMod P

def sample (C : Chart P a) (i : J) (j : J) (d : Bool) (x : Twin P) :=
  coords C j (C.box i (x.1.1,if d then x.1.2 else x.2))

lemma first_avg (C : Chart P a) (i : J) (d : Bool) (f : ZMod P × ZMod P → ℝ) :
    (𝔼 x : Twin P, f (C.box i (x.1.1,if d then x.1.2 else x.2))) = 𝔼 x, f x := by
  rw [← avg_perm f (C.box i)]
  cases d
  · rw [avg_pair,avg_pair (X:=ZMod P) (Y:=ZMod P),avg_pair]
    simp only [Bool.false_eq_true,ite_false,Fintype.expect_const]
  · rw [avg_pair]
    simp only [ite_true,Fintype.expect_const]

lemma cross_avg (C : Chart P a) (i j k : J) (nj : i ≠ j) (nk : i ≠ k)
    (f : ZMod P → ZMod P → ℝ) :
    (𝔼 x : Twin P, f (sample C i j true x) (sample C i k false x)) =
    𝔼 s, 𝔼 t, f s t := by
  unfold sample coords
  rw [avg_pair,avg_pair]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  conv => rhs; rw [← Fintype.expect_const (ι:=ZMod P) (𝔼 s, 𝔼 t, f s t)]
  apply avg_ext;intro s
  rw [← avg_bij (fun u => 𝔼 t,f u t) (C.off_row i j nj s)]
  apply avg_ext;intro t
  exact avg_bij _ (C.off_row i k nk s)

abbrev Other (i : J) := {j : J // j ≠ i}

def copies (C : Chart P a) (i : J) (v : Other i × Bool) :=
  sample C i v.1.val v.2

theorem copies_uniform (C : Chart P a) (i : J) : PairUniform (copies C i) := by
  have b := coords_uniform C
  constructor
  · rintro ⟨j,d⟩ f
    exact (first_avg C i d (fun x => f (coords C j.val x))).trans (b.one _ f)
  · rintro ⟨j,d⟩ ⟨k,e⟩ h f
    by_cases same : d=e
    · subst e
      exact (first_avg C i d (fun x => f (coords C j.val x) (coords C k.val x))).trans
        (b.two _ _ (fun h' => h (Prod.ext (Subtype.ext h') rfl)) f)
    cases d <;> cases e <;> try contradiction
    · exact (cross_avg C i k.val j.val k.property.symm j.property.symm
        (fun s t => f t s)).trans (expect_comm _ _ (fun s t => f t s))
    · exact cross_avg C i j.val k.val j.property.symm k.property.symm f

#print axioms copies_uniform
end NewmanGeneral.FiniteWave
