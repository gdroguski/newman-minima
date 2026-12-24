module

public import Amplify

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Key (r : J → ℕ) := Σ i : J, Bool × Fin (r i)
abbrev Color (b r : J → ℕ) := Σ k : Key r, Fin (order b k.1)

def mass (r b : J → ℕ) := size (fun i => (r i:ℝ)) b

def rate (r b : J → ℕ) (i : J) := 1/(2*(b i:ℝ)*mass r b)

omit [DecidableEq J] in
lemma mass_pos [Nonempty J] (r b : J → ℕ) (rp : ∀ i, 0 < r i) (bp : ∀ i,0 < b i) :
    0 < mass r b :=
  sum_pos (fun i _ => div_pos (by dsimp only;exact_mod_cast rp i) (by exact_mod_cast bp i)) univ_nonempty

omit [DecidableEq J] in
lemma rates [Nonempty J] (r b : J → ℕ) (rp : ∀ i, 0 < r i) (bp : ∀ i,0 < b i) (i : J) :
    0 < rate r b i ∧ rate r b i ≤ 1 := by
  have bi : 0 < (b i:ℝ) := by exact_mod_cast bp i
  have pos := mass_pos r b rp bp
  have h : (r i:ℝ)/b i ≤ mass r b :=
    single_le_sum (f:=fun i => (r i:ℝ)/b i) (fun _ _ => by positivity) (mem_univ i)
  have ri : 1 ≤ (r i:ℝ) := by exact_mod_cast rp i
  rw [div_le_iff₀ bi] at h
  unfold rate
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma color_count (r b : J → ℕ) (bp : ∀ i,0 < b i) :
    (Fintype.card (Color b r):ℝ) = 2*total b*mass r b := by
  unfold Color Key
  rw [Fintype.card_sigma,Fintype.sum_sigma]
  simp only [Fintype.card_fin,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    smul_eq_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  unfold mass size
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have bi : 0 < (b i:ℝ) := by exact_mod_cast bp i
  have eq : (order b i:ℝ) * b i = total b := by exact_mod_cast order_mul b i
  rw [← eq];field_simp

lemma color_rate (r b : J → ℕ) (bp : ∀ i,0 < b i) (k : Key r) :
    (𝔼 d : Color b r, if d.1 = k then (1:ℝ) else 0) = rate r b k.1 := by
  rw [expect_eq_sum_div_card,card_univ,color_count r b bp]
  unfold Color
  rw [Fintype.sum_sigma]
  rw [sum_eq_single k]
  · simp
    have eq : (order b k.1:ℝ) * b k.1 = total b := by exact_mod_cast order_mul b k.1
    have np : 0 < (order b k.1:ℝ) := by exact_mod_cast order_pos bp k.1
    unfold rate;rw [← eq];field_simp
  · intro j _ ne; simp [ne]
  · simp
#print axioms color_rate
end NewmanGeneral.FiniteWave
