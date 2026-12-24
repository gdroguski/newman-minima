module

public import Structure
public import Compression
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Complex
variable {ι : Type} [Fintype ι]

def realMin (a : ι → ℝ) : ℝ := ⨅ t : ℝ, ‖∑ j, Complex.exp (I * (a j:ℂ) * t)‖

lemma real_eq (a : ι → ℝ) : realMin a = floorVal a := by
  unfold realMin floorVal height E
  apply iInf_congr; intro t
  congr 1
  apply sum_congr rfl
  intro j _
  push_cast;congr 1;ring

def circleValues (g : ι → ℕ) : Set ℝ :=
  {u | ∃ z : ℂ, ‖z‖ = 1 ∧ ‖∑ j, z^(g j)‖ = u}

def natVec (g : ι → ℕ) (i : ι) : ℝ := g i

lemma circle_eq (g : ι → ℕ) (t : ℝ) :
    height (natVec g) t = ‖∑ j, (E t)^(g j)‖ := by
  unfold height natVec E
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1; ring

lemma circle_min (g : ι → ℕ) : IsLeast (circleValues g) (floorVal (natVec g)) := by
  let f (z : ℂ) := ‖∑ j, z^(g j)‖
  have hc : Continuous f := by unfold f; fun_prop
  have ne : (Metric.sphere (0:ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨z,hz,m⟩ := (isCompact_sphere _ _).exists_isMinOn ne hc.continuousOn
  have ms (x : ℂ) : x ∈ Metric.sphere (0:ℂ) 1 ↔ ‖x‖ = 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
  have low : ∀ x : ℂ, ‖x‖ = 1 → floorVal (natVec g) ≤ f x := by
    intro x hx
    have e : E x.arg = x := by
      simpa only [hx,ofReal_one,one_mul,E] using norm_mul_exp_arg_mul_I x
    have := floor_le (natVec g) x.arg
    rw [circle_eq,e] at this
    exact this
  refine ⟨⟨z,(ms z).mp hz,le_antisymm ?_ (low z ((ms z).mp hz))⟩,?_⟩
  · rw [floor_iff]
    intro t;rw [circle_eq]
    exact m ((ms _).mpr (E_norm _))
  · rintro _ ⟨x,hx,rfl⟩
    exact low _ hx

lemma translate {b : ι → ℤ} {B : ℕ} (h : b ∈ box ι B) (hb : Function.Injective (coords b)) :
    ∃ g : ι → ℕ, Function.Injective g ∧ (∀ i, g i ≤ 2*B) ∧ floorVal (natVec g) = floorVal (coords b) := by
  let g (i : ι) := (b i + B).toNat
  have bd (i : ι) := abs_le.mp (mem_box.mp h i)
  have e (i : ι) : natVec g i = coords b i + B := by
    have e' : (g i:ℤ) = b i + B := Int.toNat_of_nonneg (by have := bd i; omega)
    unfold natVec coords
    exact_mod_cast e'
  refine ⟨g,?_,?_,?_⟩
  · intro i j ij
    have eq : natVec g i = natVec g j := congrArg (fun k : ℕ => (k:ℝ)) ij
    rw [e,e] at eq
    exact hb (add_right_cancel eq)
  · intro i; unfold g; have := bd i; omega
  · unfold floorVal
    apply iInf_congr; intro t
    unfold height
    simp only [e,add_mul,E_add, ← sum_mul,norm_mul,E_norm,mul_one]

/-- Every distinct real tuple has a distinct nonnegative integer tuple
with a weakly greater minimum. No loss of precision is necessary. -/
theorem integer_dominates (a : ι → ℝ) (ha : Function.Injective a) :
    ∃ g : ι → ℕ, Function.Injective g ∧ floorVal a ≤ floorVal (natVec g) := by
  obtain ⟨T,ht⟩ := threshold ι (floorVal a)
  obtain ⟨S,hs,sol⟩ := (ht a).mp le_rfl
  let K := S.sup fun v => univ.sup fun i => (v i).natAbs
  obtain ⟨b,hb,h₁,h₂⟩ := compress a (K+1)
  have ib := h₂.injective (by omega) ha
  have inside (v : ι → ℤ) (hv : v ∈ S) : v ∈ box ι (K+1) := by
    rw [mem_box]; intro i
    have h : (v i).natAbs ≤ K :=
      (le_sup (s:=univ) (f:=fun i => (v i).natAbs) (mem_univ i)).trans
        (le_sup (f:=fun v => univ.sup fun i => (v i).natAbs) hv)
    rw [← Int.natCast_natAbs]; omega
  have h := (ht (coords b)).mpr ⟨S,hs,fun v hv => h₁ v (inside v hv) (sol v hv)⟩
  obtain ⟨g,ig,_,eg⟩ := translate hb ib
  exact ⟨g,ig,by rw [eg];exact h⟩

/-- A computable height cutoff for a specified additive error.
The power test involves only rational operations when ε is rational. -/
theorem finite_approx {p : ℕ} {ε : ℝ} (he : 0 < ε) (hp : Enough (Fintype.card ι) p ε)
    (a : ι → ℝ) (ha : Function.Injective a) :
    ∃ g : ι → ℕ, Function.Injective g ∧ (∀ i, g i ≤ 2*budget (Fintype.card ι) (2*p)) ∧
      |realMin a - floorVal (natVec g)| ≤ ε := by
  obtain ⟨b,hb,h₁,h₂⟩ := compress a (2*p)
  obtain ⟨g,ig,bd,e⟩ := translate hb (h₂.injective (by have := hp.1; omega) ha)
  refine ⟨g,ig,bd,?_⟩
  rw [e,real_eq,abs_le]
  constructor <;> linarith [stability he hp h₁, stability he hp h₂]

/-- A single Newman polynomial realizes both sharp bounds at any length. -/
theorem universal (n : ℕ) :
    ∃ (g : Fin n → ℕ) (M : ℝ), Function.Injective g ∧ IsLeast (circleValues g) M ∧
      IsGreatest {m : ℝ | ∃ a : Fin n → ℕ, Function.Injective a ∧ IsLeast (circleValues a) m} M ∧
      IsGreatest {m : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧
        (⨅ t : ℝ, ‖∑ j, Complex.exp (I * (a j:ℂ) * t)‖) = m} M := by
  have natinj {f : Fin n → ℕ} (h : Function.Injective f) : Function.Injective (natVec f) :=
    (Nat.cast_injective (R:=ℝ)).comp h
  let D := {a : Fin n → ℝ | Function.Injective a}
  have ne : D.Nonempty := ⟨natVec Fin.val, natinj Fin.val_injective⟩
  obtain ⟨x,hx,best⟩ := greatest_in D ne
  obtain ⟨g,ig,ge⟩ := integer_dominates x hx
  have ub (b : Fin n → ℝ) (h : Function.Injective b) : floorVal b ≤ floorVal (natVec g) :=
    (best b h).trans ge
  refine ⟨g,floorVal (natVec g),ig,circle_min g,⟨⟨g,ig,circle_min g⟩,?_⟩,
    ⟨⟨natVec g,natinj ig,real_eq _⟩,?_⟩⟩
  · rintro m ⟨a,ia,ma⟩
    exact (ma.2 (circle_min a).1).trans (ub _ (natinj ia))
  · rintro m ⟨a,ia,e⟩
    change realMin a = m at e
    rw [← e,real_eq]
    exact ub _ ia

#print axioms circle_min
#print axioms integer_dominates
#print axioms finite_approx
#print axioms universal
#check universal
end NewmanGeneral
