module

public import Placement

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped Classical
variable {P M R d : ℕ}

abbrev Place (M R : ℕ) := Fin M × Bool × Fin R

def place (d : ℕ) (u : Place M R) : ℕ := u.1.val*(R+2*d)+d+u.2.2.val

def signed (d : ℕ) (u : Place M R) : ℤ :=
  if u.2.1 then (place d u:ℤ) else -(place d u:ℤ)

def residue (P d : ℕ) (u : Place M R) : ZMod P := (signed d u:ZMod P)

lemma inside (bound : 2*M*(R+2*d) ≤ P) (u : Place M R) :
    (d:ℤ) ≤ place d u ∧ 2*(place d u:ℤ)+2*d < P := by
  have l := Nat.mul_le_mul_right (R+2*d) (show u.1.val+1 ≤ M from u.1.isLt)
  rw [Nat.add_mul,one_mul] at l
  rw [Nat.mul_assoc] at bound
  unfold place
  have := u.2.2.isLt
  omega

lemma no_wrap (bound : 2*M*(R+2*d) ≤ P) {u v : Place M R}
    {σ z : ℤ} (sg : σ=1 ∨ σ= -1)
    (close : |signed d u - σ*signed d v-P*z| < (d:ℤ)) :
    z=0 ∧ u.1=v.1 ∧ (σ=1 ↔ u.2.1=v.2.1) := by
  obtain ⟨ul,uh⟩ := inside bound u
  obtain ⟨vl,vh⟩ := inside bound v
  have U : 2*|signed d u| + 2*(d:ℤ) < P := by unfold signed;split <;> simp [uh]
  have V : 2*|σ*signed d v| + 2*(d:ℤ) < P := by
    rcases sg with rfl|rfl <;> unfold signed <;> split <;> simp [vh]
  have z0 : z=0 := by
    by_contra n
    have q : 1 ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr n)
    have h : (P:ℤ) ≤ |(P:ℤ)*z| := by
      rw [abs_mul,Int.abs_natCast]
      exact le_mul_of_one_le_right (by positivity) q
    have a := abs_lt.mp close
    have b := le_abs_self (signed d u)
    have c := neg_le_abs (signed d u)
    have m := le_abs_self (σ*signed d v)
    have n := neg_le_abs (σ*signed d v)
    rw [abs_eq_max_neg] at h
    omega
  subst z
  rw [mul_zero,sub_zero] at close
  have signs : (σ=1 ↔ u.2.1=v.2.1) ∧ |(place d u:ℤ)-place d v| < d := by
    have t := abs_lt.mp close
    unfold signed at t
    rcases sg with rfl|rfl <;> cases a : u.2.1 <;> cases b : v.2.1 <;>
      simp only [a,b,ite_true,Bool.false_eq_true,ite_false,neg_mul,one_mul] at t <;>
      simp [abs_lt] <;> omega
  have sep (u v : Place M R) (lt : u.1 < v.1) :
      (place d u:ℤ)+d ≤ place d v := by
    have h := Nat.mul_le_mul_right (R+2*d) (show u.1.val+1 ≤ v.1.val from lt)
    rw [Nat.add_mul,one_mul] at h
    unfold place
    have := u.2.2.isLt
    omega
  refine ⟨rfl,?_,signs.1⟩
  rcases lt_trichotomy u.1 v.1 with h|h|h
  · have := sep u v h; have := abs_lt.mp signs.2;omega
  · exact h
  · have := sep v u h; have := abs_lt.mp signs.2;omega

lemma residue_inj (dp : 0 < d) (bound : 2*M*(R+2*d) ≤ P) :
    Function.Injective (residue (M:=M) (R:=R) P d) := by
  intro u v eq
  have dvd : (P:ℤ) ∣ signed d u - signed d v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]; exact eq
  obtain ⟨z,hz⟩ := dvd
  have cls : |signed d u - 1*signed d v - P*z| < (d:ℤ) := by
    rw [one_mul,hz,sub_self,abs_zero];exact_mod_cast dp
  obtain ⟨rfl,eq1,eq2⟩ := no_wrap bound (Or.inl rfl) cls
  rw [mul_zero,sub_eq_zero] at hz
  have ae : place d u = place d v := by
    have := congrArg Int.natAbs hz
    unfold signed at this
    split_ifs at this <;> simpa using this
  refine Prod.ext eq1 (Prod.ext (eq2.mp rfl) (Fin.ext ?_))
  unfold place at ae;rw [eq1] at ae;omega

#print axioms residue_inj
end NewmanGeneral.FiniteWave
