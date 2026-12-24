module

public import Five.Geometry

@[expose] public section

namespace Newman
open ZMod

lemma factor2 (a b : ℤ) (ha : a ≠ 0) :
    ∃ (g u v : ℤ), 0 < g ∧ a = g*u ∧ b = g*v ∧ ∃ i j : ℤ, u*i+v*j = 1 := by
  let g : ℤ := a.gcd b
  have gp : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left b ha
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left a b
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right a b
  refine ⟨g,u,v,gp,hu,hv,Int.gcdA a b,Int.gcdB a b,?_⟩
  apply mul_left_cancel₀ gp.ne'
  rw [mul_add, ← mul_assoc, ← mul_assoc g, ← hu, ← hv, mul_one]
  exact (Int.gcd_eq_gcd_ab a b).symm

lemma factor3 (a b c : ℤ) (ha : a ≠ 0) :
    ∃ (g u v w : ℤ), 0 < g ∧ a = g*u ∧ b = g*v ∧ c = g*w ∧
      ∃ i j k : ℤ, u*i+v*j+w*k = 1 := by
  obtain ⟨f,x,y,hf,e,r,i,j,h⟩ := factor2 a b ha
  obtain ⟨g,t,w,hg,s,l,p,q,k⟩ := factor2 f c hf.ne'
  refine ⟨g,t*x,t*y,w,hg,by rw [e,s,mul_assoc],by rw [r,s,mul_assoc],l,i*p,j*p,q,?_⟩
  linear_combination k + t*p*h

private lemma of_quotient {n : ℕ} {a b d : ℤ} (e : a = d*b)
    (hu : ((n:ℤ)*d) ∣ a → False) : (b : ZMod n) ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := (intCast_zmod_eq_zero_iff_dvd b n).mp h
  apply hu
  exact ⟨t, by rw [e,ht]; ring⟩

theorem Bad.seven {u a b c : ℤ} (h : Bad 0 u a b c)
    (hu : Odd u) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (h₁ : ¬u ∣ a-b) (h₂ : ¬u ∣ b-c) (h₃ : ¬u ∣ c-a) :
    ∃ g : ℤ, 0 < g ∧ |u| = 7*g ∧ g ∣ a-b ∧ g ∣ b-c := by
  have u0 : u ≠ 0 := by have := Int.odd_iff.mp hu; omega
  obtain ⟨g,v,x,y,gp,e,f,r,i,j,k,s⟩ := factor3 u (a-b) (b-c) u0
  let n := v.natAbs
  have v0 : v ≠ 0 := by intro ev; rw [ev, mul_zero] at e; contradiction
  have : NeZero n := ⟨Int.natAbs_ne_zero.mpr v0⟩
  have nv : (n:ℤ) = |v| := Int.natCast_natAbs _
  have un : |u| = (n:ℤ)*g := by rw [e,abs_mul,abs_of_pos gp,nv,mul_comm]
  have no : Odd n := by
    apply Odd.of_dvd_nat (n := u.natAbs)
    · rw [Nat.odd_iff]
      have := Int.odd_iff.mp hu
      omega
    · exact Int.natAbs_dvd_natAbs.mpr ⟨g,by rw [e,mul_comm]⟩
  have du : (n:ℤ)*g ∣ u := by rw [← un]; simp
  have ud : u ∣ (n:ℤ)*g := by rw [← un]; simp
  have z : c-a = g*(-x-y) := by linear_combination -f - r
  have nx := of_quotient (n := n) f (fun w => h₁ (ud.trans w))
  have ny := of_quotient (n := n) r (fun w => h₂ (ud.trans w))
  have nz := of_quotient (n := n) z (fun w => h₃ (ud.trans w))
  have sv : (v : ZMod n) = 0 := by
    rw [intCast_zmod_eq_zero_iff_dvd, nv]; simp
  have ss := congrArg (fun t : ℤ => (t : ZMod n)) s
  push_cast at ss
  rw [sv,zero_mul,zero_add] at ss
  have hp : ∀ t : ZMod n, t*(x:ZMod n) = 0 → t*(y:ZMod n) = 0 → t = 0 := by
    intro t tx ty
    linear_combination -t*ss + (j:ZMod n)*tx + (k:ZMod n)*ty
  have hh : n = 7 := cyclic_seven no (by push_cast; ring) nx ny nz hp
    (h.balanced hu ha hb hc gp.ne' du f r z)
  refine ⟨g,gp,?_,⟨x,f⟩,⟨y,r⟩⟩
  rw [un,hh]; norm_num

def Allowed (u i j : ℤ) : Prop :=
  u ∣ 7-i ∨ u ∣ 7-j ∨ u ∣ i-j ∨ (u ∣ 7*(7-i) ∧ u ∣ 7*(7-j))

instance (u i j : ℤ) : Decidable (Allowed u i j) := by unfold Allowed; infer_instance

lemma Bad.allowed {u a b c g i j : ℤ} (h : Bad 0 u a b c)
    (hu : Odd u) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (cop : ∃ p q : ℤ, u*p+g*q = 1) (e : a=7*g) (f : b=u+g*i) (r : c=u+g*j) :
    Allowed u i j := by
  obtain ⟨p,q,z⟩ := cop
  have strip (x : ℤ) (d : u ∣ g*x) : u ∣ x := by
    obtain ⟨t, ht⟩ := d
    exact ⟨p*x+q*t, by linear_combination -x*z + q*ht⟩
  unfold Allowed
  by_cases h₁ : u ∣ a-b
  · exact Or.inl (strip _ (by rw [show g*(7-i) = a-b+u by rw [e,f];ring]; exact dvd_add h₁ (dvd_refl _)))
  by_cases h₂ : u ∣ b-c
  · exact Or.inr (Or.inr (Or.inl (strip _ (by rw [show g*(i-j) = b-c by rw [f,r]; ring]; exact h₂))))
  by_cases h₃ : u ∣ c-a
  · right; left
    apply strip
    rw [show g*(7-j) = u-(c-a) by rw [r,e]; ring]
    exact dvd_sub (dvd_refl _) h₃
  obtain ⟨d,_,hd,dx,dy⟩ := h.seven hu ha hb hc h₁ h₂ h₃
  have div7 (x : ℤ) (dv : d ∣ x) : u ∣ 7*x := by
    rw [← abs_dvd,hd]
    exact mul_dvd_mul_left _ dv
  right; right; right
  constructor
  · apply strip
    rw [show g*(7*(7-i)) = 7*(a-b)+7*u by rw [e,f];ring]
    exact dvd_add (div7 _ dx) (dvd_mul_left _ _)
  · apply strip
    rw [show g*(7*(7-j)) = 7*((a-b)+(b-c))+7*u by rw [e,r];ring]
    exact dvd_add (div7 _ (dvd_add dx dy)) (dvd_mul_left _ _)

#print axioms Bad.seven
#print axioms Bad.allowed
end Newman
