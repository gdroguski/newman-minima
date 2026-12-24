module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Order

@[expose] public section

/-! A finite-difference proof of the exceptional order seven. -/
namespace Newman
open ZMod

variable {n : ℕ} [NeZero n]

def Balanced (x y z : ZMod n) : Prop :=
  ∀ k : ZMod n, (k*x).valMinAbs + (k*y).valMinAbs + (k*z).valMinAbs = 0

omit [NeZero n] in
theorem Balanced.rot {x y z : ZMod n} (h : Balanced x y z) : Balanced y z x := by
  intro k
  have := h k
  omega

private theorem peak (odd : Odd n) {x : ZMod n} (hx : x ≠ 0) :
    ∃ k : ZMod n, (n : ℤ) ≤ 3 * (k*x).valMinAbs := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun t : ZMod n => (t*x).valMinAbs) Finset.univ_nonempty
  simp only [Finset.mem_univ, forall_const] at hk
  obtain ⟨m, hm⟩ := odd
  have hpos : 0 < (k*x).valMinAbs := by
    have h₁ := hk 1
    have h₂ := hk (-1)
    rw [one_mul] at h₁
    rw [neg_one_mul, valMinAbs_neg_of_ne_half (by omega)] at h₂
    have h₃ := mt (valMinAbs_eq_zero x).mp hx
    omega
  refine ⟨k, ?_⟩
  by_contra! h
  by_cases h4 : 4 * (k*x).valMinAbs ≤ n
  · have he : ((k+k)*x).valMinAbs = (k*x).valMinAbs + (k*x).valMinAbs := by
      refine (valMinAbs_spec _ _).mpr ⟨?_, by omega, by omega⟩
      rw [Int.cast_add, coe_valMinAbs, add_mul]
    have := hk (k+k)
    omega
  · have he : ((-(k+k))*x).valMinAbs = n - ((k*x).valMinAbs + (k*x).valMinAbs) := by
      refine (valMinAbs_spec _ _).mpr ⟨?_, by omega, by omega⟩
      simp [add_mul]
    have := hk (-(k+k))
    omega

private theorem kernel (odd : Odd n) {x y z : ZMod n} (hx : x ≠ 0)
    (h : Balanced x y z) {t : ZMod n} (ht : t*x = 0) : t*y = 0 := by
  by_contra hy
  obtain ⟨a, ha⟩ := peak odd hx
  obtain ⟨b, hb⟩ := peak odd hy
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ
    (fun u : ZMod n => ((a+u*t)*y).valMinAbs) Finset.univ_nonempty
  specialize hc (c-(b+b)) (Finset.mem_univ _)
  have he := h (a+c*t)
  rw [add_mul, mul_assoc, ht, mul_zero, add_zero] at he
  have hw := ((a+c*t)*z).valMinAbs_mem_Ioc.1
  have hv := (b*(t*y)).valMinAbs_mem_Ioc.2
  have hu := ((a+c*t)*y).valMinAbs_mem_Ioc.1
  obtain ⟨m, hm⟩ := odd
  have hh : ((a+(c-(b+b))*t)*y).valMinAbs =
      ((a+c*t)*y).valMinAbs + ((n : ℤ) - 2*(b*(t*y)).valMinAbs) := by
    refine (valMinAbs_spec _ _).mpr ⟨?_, by omega, by omega⟩
    simp
    ring
  omega

private theorem unit (odd : Odd n) {x y z : ZMod n} (hx : x ≠ 0)
    (h : Balanced x y z) (hp : ∀ t, t*x = 0 → t*y = 0 → t = 0) : IsUnit x := by
  have inj : Function.Injective (fun t => t*x) := by
    intro a b hab
    have e : (a-b)*x = 0 := by rw [sub_mul, show a*x = b*x from hab, sub_self]
    exact sub_eq_zero.mp (hp _ e (kernel odd hx h e))
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective inj 1
  exact ⟨⟨x, t, (mul_comm x t).trans ht, ht⟩, rfl⟩

private def diff (a : ZMod n) (f : ZMod n → ℤ) (k : ZMod n) : ℤ :=
  f (k+a) - f (k-a)

omit [NeZero n] in
private lemma commute (a b : ZMod n) (f : ZMod n → ℤ) :
    diff a (diff b f) = diff b (diff a f) := by
  funext k
  unfold diff
  rw [show k+a+b = k+b+a by ring, show k+a-b = k-b+a by ring,
      show k-a+b = k+b-a by ring, show k-a-b = k-b-a by ring]
  ring

private def tooth (x k : ZMod n) : ℤ := (k*x).valMinAbs
private def spike (n : ℕ) (k : ZMod n) : ℤ := if k = 0 then 1 - (n : ℤ) else 1

private lemma jump {m : ℕ} (hm : n = 2*m+1) {x a : ZMod n}
    (hx : IsUnit x) (ha : 2*a*x = 1) :
    diff a (tooth x) = spike n := by
  have hn : (2:ZMod n)*m+1 = 0 := by
    have := ZMod.natCast_self n
    conv at this => lhs; enter [1]; rw [hm]
    push_cast at this
    exact this
  have h2 : IsUnit (2 : ZMod n) := by
    refine ⟨⟨2, -(m:ZMod n), ?_, ?_⟩, rfl⟩ <;>
    linear_combination -hn
  have am : a*x = -(m : ZMod n) := by
    apply h2.mul_left_cancel
    linear_combination ha + hn
  funext k
  unfold diff tooth spike
  rw [add_mul, sub_mul, am]
  have lo := (k*x).valMinAbs_mem_Ioc.1
  have hi := (k*x).valMinAbs_mem_Ioc.2
  split_ifs with hk
  · subst k
    simp only [zero_mul, zero_add, zero_sub, neg_neg]
    rw [(valMinAbs_spec _ (-(m:ℤ))).mpr ⟨by simp, by omega, by omega⟩,
      (valMinAbs_spec _ (m:ℤ)).mpr ⟨by simp, by omega, by omega⟩]
    omega
  · have nz : (k*x).valMinAbs ≠ 0 := fun e => hk (hx.mul_right_cancel
      (((valMinAbs_eq_zero _).mp e).trans (zero_mul x).symm))
    rcases lt_or_gt_of_ne nz with h|h
    · have h₁ : (k*x + -(m : ZMod n)).valMinAbs = (k*x).valMinAbs - m + n := by
        refine (valMinAbs_spec _ _).mpr ⟨?_, by omega, by omega⟩
        simp [sub_eq_add_neg]
      have h₂ : (k*x - -(m : ZMod n)).valMinAbs = (k*x).valMinAbs + m := by
        refine (valMinAbs_spec _ _).mpr ⟨?_, by omega, by omega⟩
        simp
      omega
    · have h₁ : (k*x + -(m : ZMod n)).valMinAbs = (k*x).valMinAbs - m := by
        refine (valMinAbs_spec _ _).mpr ⟨?_, by omega, by omega⟩
        simp [sub_eq_add_neg]
      have h₂ : (k*x - -(m : ZMod n)).valMinAbs = (k*x).valMinAbs + m - n := by
        refine (valMinAbs_spec _ _).mpr ⟨?_, by omega, by omega⟩
        simp
      omega

private lemma sumdiff {m : ℕ} (hm : n = 2*m+1) {x y z a b c : ZMod n}
    (h : Balanced x y z) (hx : IsUnit x) (hy : IsUnit y) (hz : IsUnit z)
    (ha : 2*a*x = 1) (hb : 2*b*y = 1) (hc : 2*c*z = 1) (k : ZMod n) :
    diff a (diff b (spike n)) k + diff a (diff c (spike n)) k +
    diff b (diff c (spike n)) k = 0 := by
  have e : diff a (diff b (diff c (tooth x))) k +
      diff a (diff b (diff c (tooth y))) k +
      diff a (diff b (diff c (tooth z))) k = 0 := by
    unfold diff tooth
    linear_combination h (k+a+b+c) - h (k+a+b-c) - h (k+a-b+c) + h (k+a-b-c)
      - h (k-a+b+c) + h (k-a+b-c) + h (k-a-b+c) - h (k-a-b-c)
  rw [commute a b (diff c (tooth x)), commute a c (tooth x), jump hm hx ha,
      commute b c (tooth y), jump hm hy hb, jump hm hz hc] at e
  omega

omit [NeZero n] in
private lemma nonpos {a b k : ZMod n} (h₁ : k+a-b ≠ 0) (h₂ : k-a+b ≠ 0) :
    diff a (diff b (spike n)) k ≤ 0 := by
  simp only [diff, spike, ite_eq_right h₁, ite_eq_right h₂]
  split_ifs <;> omega

private lemma relation {m : ℕ} (hm : n = 2*m+1) {x y z a b c : ZMod n}
    (h : Balanced x y z) (sum : x+y+z = 0) (nx : x ≠ 0) (ny : y ≠ 0)
    (hx : IsUnit x) (hy : IsUnit y) (hz : IsUnit z)
    (ha : 2*a*x = 1) (hb : 2*b*y = 1) (hc : 2*c*z = 1) :
    c = 2*a+b ∨ c = a+2*b := by
  have : Nontrivial (ZMod n) := ⟨x, 0, nx⟩
  have f : a+b+a-b ≠ 0 := by
    intro e
    apply one_ne_zero (α := ZMod n)
    linear_combination -ha + x*e
  have g : a+b-a+b ≠ 0 := by
    intro e
    apply one_ne_zero (α := ZMod n)
    linear_combination -hb + y*e
  have lt : diff a (diff b (spike n)) (a+b) < 0 := by
    simp only [diff, spike, ite_eq_right f, ite_eq_right g, show a+b-a-b = 0 by ring, ite_true]
    split_ifs <;> omega
  by_contra! e
  have u : a+b+a-c ≠ 0 := by
    intro he
    apply e.1
    linear_combination -he
  have v : a+b+b-c ≠ 0 := by
    intro he
    apply e.2
    linear_combination -he
  have w : a+b-a+c ≠ 0 := by
    intro he
    apply nx
    linear_combination sum + z*hb + y*hc - 2*y*z*he
  have t : a+b-b+c ≠ 0 := by
    intro he
    apply ny
    linear_combination sum + z*ha + x*hc - 2*x*z*he
  have := sumdiff hm h hx hy hz ha hb hc (a+b)
  have := nonpos u w
  have := nonpos v t
  omega

private lemma exceptional {m : ℕ} (hm : n = 2*m+1) {x y z a b c : ZMod n}
    (h : Balanced x y z) (sum : x+y+z = 0) (nx : x ≠ 0) (nz : z ≠ 0)
    (hx : IsUnit x) (hy : IsUnit y) (hz : IsUnit z)
    (ha : 2*a*x = 1) (hb : 2*b*y = 1) (hc : 2*c*z = 1)
    (r : c = 2*a+b) : (7 : ZMod n) = 0 := by
  have h' : Balanced x z y := by
    intro k
    have := h k
    omega
  rcases relation hm h' (by linear_combination sum) nx nz hx hz hy ha hc hb with s|s
  · have hh : (2 : ZMod n) = 0 := by
      linear_combination -2*ha - x*r - x*s
    apply False.elim
    apply nx
    linear_combination -x*ha + a*x^2*hh
  · have q : b = -5*a := by linear_combination -2*r - s
    have p : c = -3*a := by linear_combination -r - s
    linear_combination 30*a*sum - 15*ha + 3*hb + 5*hc - 6*y*q - 10*z*p

theorem cyclic_seven (odd : Odd n) {x y z : ZMod n} (sum : x+y+z = 0)
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0)
    (hp : ∀ t, t*x = 0 → t*y = 0 → t = 0) (h : Balanced x y z) : n = 7 := by
  have hx := unit odd nx h hp
  have hy := unit odd ny h.rot (fun t ey ez => hp t
    (by linear_combination t*sum - ey - ez) ey)
  have hz := unit odd nz h.rot.rot (fun t ez ex => hp t ex
    (by linear_combination t*sum - ez - ex))
  obtain ⟨m, hm⟩ := odd
  have h2 : IsUnit (2 : ZMod n) := by
    have e : 2*(m:ZMod n)+1 = 0 := by
      have := ZMod.natCast_self n
      conv at this => lhs; enter [1]; rw [hm]
      push_cast at this
      exact this
    refine ⟨⟨2, -(m:ZMod n), ?_, ?_⟩, rfl⟩ <;> linear_combination -e
  have inv : ∀ u : ZMod n, IsUnit u → ∃ t, 2*t*u = 1 := by
    intro u hu
    obtain ⟨v,hv⟩ := (h2.mul hu).exists_right_inv
    exact ⟨v, by linear_combination hv⟩
  obtain ⟨a, ha⟩ := inv x hx
  obtain ⟨b, hb⟩ := inv y hy
  obtain ⟨c, hc⟩ := inv z hz
  have he : (7 : ZMod n) = 0 := by
    rcases relation hm h sum nx ny hx hy hz ha hb hc with e|e
    · exact exceptional hm h sum nx nz hx hy hz ha hb hc e
    · have h' : Balanced y x z := by intro k; have := h k; omega
      exact exceptional hm h' (by linear_combination sum) ny nz hy hx hz hb ha hc
        (by linear_combination e)
  have dv := (ZMod.natCast_eq_zero_iff 7 n).mp (by norm_num; exact he)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp dv with e|e
  · clear hm; subst n
    exact (nx (Subsingleton.elim _ _)).elim
  · exact e

#print axioms cyclic_seven
end Newman
