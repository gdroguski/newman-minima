module

public import OptimalRatio

@[expose] public section
namespace NewmanGeneral
open Finset Filter Real Complex
noncomputable section

/-- Uniform near-unit lower bounds at all sufficiently large lengths
with a prescribed upper bound on the exponents. -/
def Saturates (D : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, c < 1 → ∀ᶠ n : ℕ in atTop,
    ∃ S : Finset ℕ, S.card = n ∧ (∀ j ∈ S, j ≤ D n) ∧
      ∀ z : ℂ, ‖z‖=1 → c*Real.sqrt n ≤ ‖∑ j ∈ S,z^j‖

lemma degree_obstruction {n d : ℕ} (hn : 0 < n) {S : Finset ℕ} (card : S.card=n)
    (bound : ∀ j ∈ S, j ≤ d) {c : ℝ} (cp : 0 ≤ c)
    (low : ∀ z : ℂ, ‖z‖=1 → c*Real.sqrt n ≤ ‖∑ j ∈ S,z^j‖) :
    (n:ℝ) - 1 ≤ d * (1-c^2) := by
  let f (i : ℕ) : ℝ := if i ∈ S then 1 else 0
  have sub : S ⊆ range (d+1) := fun j hj => mem_range.mpr (Nat.lt_succ_iff.mpr (bound j hj))
  have ev (z : ℂ) : meanPoly f (range (d+1)) z = ∑ j ∈ S,z^j := by
    unfold meanPoly
    rw [← sum_subset sub (fun i _ hi => by simp [f,hi])]
    exact sum_congr rfl fun i hi => by simp [f,hi]
  have en : ∑ i ∈ range (d+1),f i ^2 = (n:ℝ) := by
    rw [← sum_subset sub (fun i _ hi => by simp [f,hi])]
    have e : ∑ i ∈ S,f i ^2 = ∑ _i ∈ S,(1:ℝ) :=
      sum_congr rfl fun i hi => by simp [f,hi]
    rw [e,sum_const,nsmul_eq_mul,card,mul_one]
  let r (j : ℕ) := ‖meanPoly f (range (d+1)) (E (angle (d+1) 0 j))‖^2
  have z : r 0 = (n:ℝ)^2 := by simp [r,ev,angle,card]
  have all : ∑ j ∈ range (d+1),r j = ((d:ℝ)+1)*n := by
    have := discrete_parseval (Nat.succ_pos d) f
    rw [en,Nat.cast_succ] at this;exact this
  have small : ∑ _j ∈ range d, (c*Real.sqrt n)^2 ≤ ∑ j ∈ range d, r (j+1) := by
    apply sum_le_sum;intro j _
    unfold r
    rw [ev]
    exact pow_le_pow_left₀ (by positivity) (low _ (E_norm _)) _
  rw [sum_const,card_range,nsmul_eq_mul,mul_pow,Real.sq_sqrt (by positivity)] at small
  rw [sum_range_succ',z] at all
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<n by positivity)
  linarith

theorem unbounded_density (D : ℕ → ℕ) (s : Saturates D) :
    Tendsto (fun n : ℕ => (D n:ℝ) / n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let B := max b 1
  have bl : 1 ≤ B := le_max_right _ _
  have bp : 0 < B := by linarith
  let c := 1-1/(4*B)
  have cp : 0 ≤ c := sub_nonneg.mpr (div_le_self (by norm_num) (by linarith))
  have cl : c < 1 := sub_lt_self _ (by positivity)
  have e : B*(1-c^2) ≤ 1/2 := by
    have z : 1-c^2 ≤ 2*(1-c) := by nlinarith [sq_nonneg (1-c)]
    apply le_trans (mul_le_mul_of_nonneg_left z bp.le)
    unfold c;field_simp;linarith
  filter_upwards [s c cl,eventually_ge_atTop 2] with n ex hn
  obtain ⟨S,card,bd,low⟩ := ex
  have obs := degree_obstruction (by omega) card bd cp low
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  apply (le_max_left b (1:ℝ)).trans
  apply (le_div_iff₀ (show (0:ℝ)<n by linarith)).mpr
  linarith only [mul_le_mul_of_nonneg_left obs bp.le,
     mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ D n by positivity),
     mul_le_mul_of_nonneg_left nn bp.le]

#print axioms degree_obstruction
#print axioms unbounded_density
end
end NewmanGeneral
