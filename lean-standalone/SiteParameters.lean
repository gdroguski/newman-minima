module

public import Margins

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset Seed
open scoped BigOperators Classical

lemma pads (d : ℕ) {η : ℝ} (pos : 0 < η) :
    ∃ R N : ℕ, 0 < R ∧ ∀ P : ℕ, N<P → ∃ M : ℕ,
      0 < M ∧ 0 < P ∧ 2*M*(R+2*d) ≤ P ∧ 1-((2:ℝ)*M*R)/P+2*R/P ≤ η := by
  obtain ⟨R,hr⟩ := exists_nat_gt ((4*(d:ℝ)+1)/η)
  have rp : 0 < R := by
    have := (show 0 < (4*(d:ℝ)+1)/η by positivity).trans hr
    exact_mod_cast this
  let W := 2*(R+2*d)
  have wp : 0 < W := by unfold W;omega
  obtain ⟨n,hn⟩ := exists_nat_gt (2*((W:ℝ)+2*R)/η)
  refine ⟨R,W+n,rp,?_⟩
  intro P large
  let M := P/W
  have Pp : 0 < P := by omega
  have mp : 0 < M := Nat.div_pos (by omega) wp
  have a : M*W ≤ P := Nat.div_mul_le_self _ _
  have b : P < (M+1)*W := by
    have s := Nat.mod_add_div P W
    have t := Nat.mod_lt P wp
    rw [Nat.add_mul,one_mul,mul_comm M W]
    unfold M;omega
  have bound : 2*M*(R+2*d) ≤ P := by
    unfold W at a;convert a using 1;ring
  refine ⟨M,mp,Pp,bound,?_⟩
  have p : 0 < (P:ℝ) := by positivity
  have r : 4*(d:ℝ)+1 < R*η := (div_lt_iff₀ pos).mp hr
  have h : 2*((W:ℝ)+2*R) < P*η :=
    (div_lt_iff₀ pos).mp (hn.trans (by exact_mod_cast (show n<P by omega)))
  have big : (P:ℝ) < ((M:ℝ)+1)*W := by exact_mod_cast b
  have le : 2*(M:ℝ)*R ≤ P := by
    exact_mod_cast (show 2*M*R ≤ P from
      (Nat.mul_le_mul_left _ (Nat.le_add_right R (2*d))).trans bound)
  have left := mul_le_mul_of_nonneg_right le pos.le
  have right := mul_le_mul_of_nonneg_left r.le (by positivity : 0 ≤ (M:ℝ))
  have sw : (W:ℝ) = 2*((R:ℝ)+2*d) := by unfold W;push_cast;rfl
  rw [sw] at big h
  field_simp
  linarith only [left,right,h,big,show 0 ≤ (M:ℝ) by positivity]

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq J]

omit [DecidableEq J] in
lemma center_rate (r b : J → ℕ) (rp : ∀ i, 0 < r i) (bp : ∀ i,0 < b i) (i : J) :
    center (rate r b) i = 2*(b i:ℝ)*mass r b * (∏ j,rate r b j) := by
  classical
  have t : rate r b i * center (rate r b) i = ∏ j,rate r b j := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    unfold center Other
    symm
    exact prod_subtype (univ.erase i) (fun x => by simp) _
  rw [← t]
  have bi : 0 < (b i:ℝ) := by exact_mod_cast bp i
  have mp := mass_pos r b rp bp
  conv => rhs;arg 2;arg 1;unfold rate
  field_simp

omit [DecidableEq J] in
lemma budget_exists (r b : J → ℕ) (rp : ∀ i, 0 < r i) (bp : ∀ i,0 < b i)
    {K : ℝ} (kp : 0 < K) (slack : 2*K*mass r b < 1) :
    ∃ d η : ℝ, 0 < d ∧ 0 < η ∧ (∀ i, center (rate r b) i < b i * d) ∧
      K*d < (∏ i,rate r b i)-penalty (rate r b) (fun i => (b i:ℝ)*d)*η := by
  let F := ∏ i,rate r b i
  have fp : 0 < F := prod_pos fun i _ => (rates r b rp bp i).1
  have s : 2*mass r b*F < F/K := by
    rw [lt_div_iff₀ kp];linarith only [mul_lt_mul_of_pos_right slack fp]
  obtain ⟨d,l,h⟩ := exists_between s
  have dp : 0 < d := (by have := mass_pos r b rp bp;positivity : 0 < 2*mass r b*F).trans l
  let X := penalty (rate r b) (fun i => (b i:ℝ)*d)
  have hp : 0 < F-K*d := by rw [lt_div_iff₀ kp] at h;linarith
  let η := (F-K*d)/(|X| + 1)
  have u : 0 < |X| + 1 := by positivity
  have yp : 0 < η := div_pos hp u
  refine ⟨d,η,dp,yp,?_,?_⟩
  · intro i
    rw [center_rate r b rp bp i]
    have bi : 0 < (b i:ℝ) := by exact_mod_cast bp i
    unfold F at l
    linarith only [mul_lt_mul_of_pos_left l bi]
  change K*d < F-X*η
  have eq : η*(|X| + 1) = F-K*d := div_mul_cancel₀ _ u.ne'
  linarith only [eq,mul_le_mul_of_nonneg_right (le_abs_self X) yp.le,yp]

#print axioms budget_exists
end NewmanGeneral.FiniteWave
