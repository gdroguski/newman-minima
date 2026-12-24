module

public import Placement

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Filter Finset Real Seed
open scoped BigOperators

lemma repeat_choices {a D K : ℝ} (ap : 0 ≤ a) (dp : 0 < D) (slack : K*D < a)
    {B : ℕ} (bp : 0 < B) :
    ∃ L R : ℕ, B ∣ L ∧ 0 < L ∧ (R:ℝ)*D ≤ L ∧ K*L < a*R := by
  have pos : 0 < (B:ℝ)*(a-K*D) := mul_pos (by positivity) (sub_pos.mpr slack)
  obtain ⟨t,th⟩ := exists_nat_gt (a*D/((B:ℝ)*(a-K*D)))
  rw [div_lt_iff₀ pos] at th
  have tp : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at th
    simp at th
    exact (mul_nonneg ap dp.le).not_gt th
  let L := B*t
  refine ⟨L,⌊(L:ℝ)/D⌋₊,dvd_mul_right _ _,Nat.mul_pos bp tp,
    (le_div_iff₀ dp).mp (Nat.floor_le (by positivity)),?_⟩
  have u := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one ((L:ℝ)/D))
  apply lt_of_mul_lt_mul_right _ dp.le
  have w := mul_le_mul_of_nonneg_left u.le ap
  have hi : L*(a-K*D) > a*D := by unfold L;push_cast;linarith
  linarith only [w,hi]

theorem amplify (t : FeasibleLoad) : Allocation := by
  intro I J fi fj ne a g b K fr gp bp kp room B hB
  obtain ⟨P,X,Y,A,D,pp,dp,hcard,safe,cap⟩ := t I J a g b K fr gp bp kp room
  obtain ⟨L,R,dv,lp,eff,large⟩ := repeat_choices (by positivity) dp hcard hB
  have small (i : J) (s : ZMod P) :
      #{x ∈ A | site P (a i) (Y x) = s} * R ≤ modulus b L i := by
    have e := mul_le_mul_of_nonneg_right (cap i s) (show 0 ≤ (R:ℝ) by positivity)
    have h := mul_le_mul_of_nonneg_left eff (show 0 ≤ (b i:ℝ) by positivity)
    unfold modulus
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast;linarith only [e,h]
  obtain ⟨Z,m,ok⟩ := labeled pp safe small
  exact ⟨L,P,A.card*R,Z,m,dv,lp,pp,by push_cast;linarith,ok⟩

#print axioms amplify
end NewmanGeneral.FiniteWave
