module

public import Seeds
public import Algorithm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Filter Real

def mu (n : ℕ) := Classical.choose (optimum_exists n)
theorem mu_spec (n : ℕ) : Optimal n (mu n) := Classical.choose_spec (optimum_exists n)
lemma mu_nonneg (n : ℕ) : 0 ≤ mu n := (mu_spec n).bounds.1

theorem mu_support (n : ℕ) : ∃ S : Support, S.card = n ∧ Lower S (mu n) := by
  obtain ⟨a,ha,eq⟩ := (mu_spec n).1
  obtain ⟨g,ig,hg⟩ := integer_dominates a ha
  refine ⟨univ.image g,by rw [card_image_of_injective _ ig,card_univ,Fintype.card_fin],?_⟩
  intro z hz
  rw [poly,sum_image ig.injOn,← eq]
  exact hg.trans ((circle_min g).2 ⟨z,hz,rfl⟩)

theorem lower_mu {S : Support} {c : ℝ} (h : Lower S c) : c ≤ mu S.card := by
  let e := S.equivFinOfCardEq (rfl : S.card = S.card)
  let g (j : Fin S.card) := (e.symm j).val
  have ig : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have ev (z : ℂ) : (∑ i, z^(g i)) = poly S z := by
    exact (e.symm.sum_comp (fun i : S => z^i.val)).trans (sum_finset_coe _ S)
  have bd : c ≤ floorVal (natVec g) := by
    rw [floor_iff]
    intro t; rw [circle_eq,ev]; exact h _ (E_norm _)
  exact bd.trans ((mu_spec _).2 ⟨natVec g,(Nat.cast_injective (R:=ℝ)).comp ig,rfl⟩)

lemma growth_block {q : ℕ} (hq : 1 < q) {P : Support} (size : P.card=q) {ρ : ℝ}
    (hp : Lower P ρ) (hr : 1 < ρ) :
    ∃ (B K : ℕ) (c : ℝ), 0 < K ∧ 0 < c ∧ ∀ n : ℕ, B ≤ n →
      ∃ m : ℕ, n < K*q^m ∧ ρ^m*c - K ≤ mu n := by
  let C := (q:ℝ)/(ρ-1)
  have rp : 0 < ρ-1 := by linarith
  have cp : 0 ≤ C := by unfold C; positivity
  have pay : (P.card:ℝ)+C ≤ C*ρ := by
    rw [size]
    have eq : C*(ρ-1) = q := div_mul_cancel₀ _ rp.ne'
    linarith
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (C+1) hr
  have qp : 0 < q := by omega
  obtain ⟨c,hc,se⟩ := common_seed (q^(L+1)) (by positivity)
  let K := 4*q^L*q^L*q
  refine ⟨4*q^L*q^L,K,c,by unfold K; positivity,hc,?_⟩
  intro n hn
  obtain ⟨m,d,r,hd,du,small,eq,hi⟩ := round_length hq L n hn
  have sm : r < (seed d).card * P.card^m := by rw [size,seed_size hd];exact small
  obtain ⟨U,hu,h⟩ := fill (se d hd du) hp (by linarith) cp pay m L r hL.le sm
  rw [size,seed_size hd,← eq] at hu
  have le : (seed d).card ≤ K := by
    rw [seed_size hd]
    apply (Nat.mul_le_mul_left 4 du).trans
    unfold K
    rw [pow_succ]
    have t : 1 ≤ q^L := Nat.one_le_pow L q qp
    nlinarith [Nat.mul_le_mul_right (4*q^L*q) t]
  have bd := lower_mu h
  rw [hu] at bd
  exact ⟨m,hi,le_trans (sub_le_sub_left (Nat.cast_le.mpr le) _) bd⟩

lemma log_ratio {q : ℕ} (hq : 1 < q) {ρ : ℝ} (hr : 0 < ρ) :
    (q:ℝ) ^ (Real.log ρ / Real.log q) = ρ := by
  have q1 : (1:ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_def_of_pos (by linarith),mul_div_cancel₀ _ (Real.log_pos q1).ne',Real.exp_log hr]

/-- Every single seed above 1 gives its full power exponent at *all* large lengths. -/
theorem full_power {q : ℕ} (hq : 1 < q) {P : Support} (size : P.card=q) {ρ : ℝ}
    (hp : Lower P ρ) (hr : 1 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(Real.log ρ / Real.log q) ≤ mu n := by
  obtain ⟨B,K,c,kp,cp,w⟩ := growth_block hq size hp hr
  let α := Real.log ρ / Real.log q
  have q1 : (1:ℝ)<q := by exact_mod_cast hq
  have ap : 0 < α := div_pos (Real.log_pos hr) (Real.log_pos q1)
  have kpos : (0:ℝ)<K := by exact_mod_cast kp
  let t := c / (K:ℝ)^α
  have tp : 0 < t := by unfold t;positivity
  have growth : Tendsto (fun n : ℕ => t*(n:ℝ)^α) atTop atTop :=
    Tendsto.const_mul_atTop tp ((tendsto_rpow_atTop ap).comp tendsto_natCast_atTop_atTop)
  refine ⟨t/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop B,growth.eventually (eventually_ge_atTop (2*(K:ℝ)))]
    with n hn big
  obtain ⟨m,hi,lo⟩ := w n hn
  have le : t*(n:ℝ)^α ≤ ρ^m*c := by
    have ns : (n:ℝ) ≤ K*(q:ℝ)^m := by exact_mod_cast hi.le
    apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ns ap.le) tp.le)
    rw [Real.mul_rpow kpos.le (by positivity),← Real.rpow_natCast_mul (by positivity),
      mul_comm (m:ℝ),Real.rpow_mul_natCast (by positivity),show (q:ℝ)^α=ρ from log_ratio hq (by linarith)]
    unfold t
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_comm]
  change 2*(K:ℝ) ≤ t*(n:ℝ)^α at big
  change t/2*(n:ℝ)^α ≤ _
  linarith only [big,le,lo]

#print axioms mu_support
#print axioms growth_block
#print axioms full_power
#check full_power
end NewmanGeneral
