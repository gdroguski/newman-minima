module

public import SiteGrid
public import Rates
public import Extract

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped BigOperators Classical

variable {P M R d : ℕ} [NeZero M] [NeZero R]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def decode (M R d : ℕ) [NeZero M] [NeZero R] (s : ZMod P) : Place M R :=
  Function.invFun (residue (M:=M) (R:=R) P d) s

def key (r : J → ℕ) (rp : ∀ i, 0 < r i) (i : J) (u : Place M R) : Key r :=
  ⟨i,u.2.1,⟨u.2.2.val % r i, Nat.mod_lt _ (rp i)⟩⟩

def paint (M R d : ℕ) [NeZero M] [NeZero R]
    (b r : J → ℕ) (rp : ∀ i,0 < r i) :
    Paint J (ZMod P) (Fin M) (Color b r) where
  block s := (decode M R d s).1
  valid s := residue P d (decode M R d s) = s
  test i s c := c.1 = key r rp i (decode M R d s)

omit [Fintype J] [DecidableEq J] [NeZero R] [NeZero M] in
lemma equal_key (r : J → ℕ) (rp : ∀ i, 0 < r i)
    {i j : J} {u v : Place M R} (e : key r rp i u = key r rp j v) :
    i=j ∧ u.2.1=v.2.1 ∧ u.2.2.val % r i = v.2.2.val % r i := by
  have h : i=j := congrArg Sigma.fst e
  subst j
  have eq := (Sigma.mk.inj_iff.mp e).2
  have q := eq_of_heq eq
  have q1 := congrArg Prod.fst q
  have q2 := congrArg Fin.val (congrArg Prod.snd q)
  exact ⟨rfl,q1,q2⟩

omit [NeZero R] [NeZero M] in
lemma coh {u v : Place M R} (h : u.1 = v.1) (sig : u.2.1 = v.2.1)
    (r : ℕ) (o : u.2.2.val % r = v.2.2.val % r) :
    (r : ℤ) ∣ signed d u-signed d v := by
  have h1 := Nat.mod_add_div u.2.2.val r
  have h2 := Nat.mod_add_div v.2.2.val r
  have e : (place d u:ℤ)-place d v = (r:ℤ)*((u.2.2.val / r:ℕ) - (v.2.2.val / r:ℕ) : ℤ) := by
    unfold place
    rw [h];simp only [Int.natCast_add,Int.natCast_mul]
    rw [mul_sub]
    omega
  unfold signed
  rw [sig]
  split
  · exact ⟨_,e⟩
  · rw [show -(place d u:ℤ) - -(place d v:ℤ) = -((place d u:ℤ)-place d v) by ring, dvd_neg]
    exact ⟨_,e⟩


theorem discipline {a : J → I → ℤ} {g : I → ℤ} (C : Chart P a)
    (b r : J → ℕ) (rp : ∀ i, 0 < r i) (rle : ∀ i,r i ≤ d)
    (rg : ∀ i, (r i:ℤ) = |dot (a i) g|) (bound : 2*M*(R+2*d) ≤ P) :
    Disciplined C (paint M R d b r rp) g := by
  intro w x y i j ix jy σ z sg overlap
  let u := decode M R d (coords C i x)
  let v := decode M R d (coords C j y)
  have e1 : (P:ℤ) ∣ dot (a i) (C.Y x)-signed d u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]; exact ix.1.symm
  have e2 : (P:ℤ) ∣ dot (a j) (C.Y y)-signed d v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]; exact jy.1.symm
  obtain ⟨l,hl⟩ := e1
  obtain ⟨t,ht⟩ := e2
  have eq : dot (a i) (C.Y x)-σ*dot (a j) (C.Y y)-P*z =
      signed d u-σ*signed d v - P*(z-l+σ*t) := by linear_combination hl-σ*ht
  rw [eq,← rg,← rg] at overlap
  have sm : |signed d u-σ*signed d v-P*(z-l+σ*t)| < (d:ℤ) := by
    have := rle i;have := rle j;omega
  obtain ⟨q,h,s⟩ := no_wrap bound sg sm
  have keyeq : key r rp i u = key r rp j v := by
    have xi : (w u.1).1 = key r rp i u := ix.2
    have yj : (w v.1).1 = key r rp j v := jy.2
    rw [h] at xi
    exact xi.symm.trans yj
  obtain ⟨rfl,sign,off⟩ := equal_key r rp keyeq
  have eqs := s.mpr sign
  subst σ
  rw [q,mul_zero,sub_zero,one_mul] at eq overlap
  have dvd := coh (d:=d) h sign _ off
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    have t : |signed d u - signed d v| < (r i:ℤ) := by linarith
    rw [Int.abs_eq_natAbs] at t
    rw [Int.natAbs_natCast];exact_mod_cast t)
  rw [one_mul,zero] at eq
  exact ⟨rfl,rfl,sub_eq_zero.mp eq⟩

#print axioms discipline
end NewmanGeneral.FiniteWave
