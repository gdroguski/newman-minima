module

public import Five.Normalized

@[expose] public section

namespace Newman

def Separate {α : Type} (p a b c d : α) : Prop :=
  p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private def Candidate (a b c d : ℤ) : Prop :=
  Bad 0 a b c d ∧ Separate 0 a b c d ∧ Odd a ∧ Odd b ∧ Odd c ∧ Odd d

private lemma first {a b c d : ℤ} (h : Candidate a b c d) :
    Candidate (min a b) (max a b) c d := by
  rcases le_total a b with e|e
  · rwa [min_eq_left e,max_eq_right e]
  · rw [min_eq_right e,max_eq_left e]
    obtain ⟨hb,s,oa,ob,oc,od⟩ := h
    exact ⟨by intro t; apply rearrange (hb t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring),by unfold Separate at *;omega,ob,oa,oc,od⟩

private lemma middle {a b c d : ℤ} (h : Candidate a b c d) :
    Candidate a (min b c) (max b c) d := by
  rcases le_total b c with e|e
  · rwa [min_eq_left e,max_eq_right e]
  · rw [min_eq_right e,max_eq_left e]
    obtain ⟨hb,s,oa,ob,oc,od⟩ := h
    exact ⟨by intro t; apply rearrange (hb t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring),by unfold Separate at *;omega,oa,oc,ob,od⟩

private lemma last {a b c d : ℤ} (h : Candidate a b c d) :
    Candidate a b (min c d) (max c d) := by
  rcases le_total c d with e|e
  · rwa [min_eq_left e,max_eq_right e]
  · rw [min_eq_right e,max_eq_left e]
    obtain ⟨hb,s,oa,ob,oc,od⟩ := h
    exact ⟨by intro t; apply rearrange (hb t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring),by unfold Separate at *;omega,oa,ob,od,oc⟩

private lemma increasing {a b c d : ℤ} (h : Candidate a b c d)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) : False := by
  obtain ⟨hb,s,oa,ob,oc,od⟩ := h
  unfold Separate at s
  rcases le_total (-a) d with e|e
  · have hh : Bad 0 d a b c := by intro t; apply rearrange (hb t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
    exact sorted_impossible hh od oa ob oc (by omega) (by omega) (by omega) (by omega)
  · have hh : Bad 0 (-a) (-d) (-c) (-b) := by
      intro t
      have := hb (-t)
      simp only [Int.cast_zero,mul_zero,Int.cast_neg,mul_neg,neg_mul] at this ⊢
      apply rearrange this (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
    exact sorted_impossible hh oa.neg od.neg oc.neg ob.neg
      (by omega) (by omega) (by omega) (by omega)

private lemma impossible {a b c d : ℤ} (h : Candidate a b c d) : False := by
  apply increasing (first (middle (first (last (middle (first h)))))) <;> omega

private lemma singleton {a b c d : ℤ} (h : Bad 0 a b c d) (s : Separate 0 a b c d)
    (ha : a%2=1) (hb : b%2=0) (hc : c%2=0) (hd : d%2=0) : False := by
  have hh : Bad a 0 b c d := by intro t; apply rearrange (h t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
  exact impossible ⟨hh.shift,by unfold Separate at *;omega, Int.odd_iff.mpr (by omega),
    Int.odd_iff.mpr (by omega),Int.odd_iff.mpr (by omega),Int.odd_iff.mpr (by omega)⟩

private lemma phase_int (a : ℤ) : wave a = if a%2=1 then -1 else 1 := by
  split_ifs with h
  · exact wave_odd (Int.odd_iff.mpr h)
  · apply Eq.trans _ wave_zero
    apply wave_eq_shift (a/2)
    have e : a = 0+2*(a/2) := by omega
    exact_mod_cast e

private lemma no_bad_zero (a b c d : ℤ) (s : Separate 0 a b c d) (h : Bad 0 a b c d) :
    False := by
  by_cases some : a%2=1 ∨ b%2=1 ∨ c%2=1 ∨ d%2=1
  swap
  · have hh : Bad 0 (2*(a/2)) (2*(b/2)) (2*(c/2)) (2*(d/2)) := by
      rw [show 2*(a/2) = a by omega,show 2*(b/2) = b by omega,
          show 2*(c/2) = c by omega,show 2*(d/2) = d by omega]
      exact h
    exact no_bad_zero (a/2) (b/2) (c/2) (d/2) (by unfold Separate at *;omega)
      (hh.divide (by decide))
  have p := h 1
  simp only [Int.cast_zero,mul_zero,one_mul,wave_zero,phase_int] at p
  specialize p ⟨1,by simp,by rcases some with e|e|e|e <;> simp [e]⟩
  by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;>
    by_cases hc : c%2=1 <;> by_cases hd : d%2=1 <;>
    simp [ha,hb,hc,hd] at p
  all_goals try
    exfalso
    revert p
    norm_num
  · exact impossible ⟨h,s,Int.odd_iff.mpr ha,Int.odd_iff.mpr hb,Int.odd_iff.mpr hc,Int.odd_iff.mpr hd⟩
  · exact singleton h s ha (by omega) (by omega) (by omega)
  · have hh : Bad 0 b a c d := by intro t; apply rearrange (h t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
    exact singleton hh (by unfold Separate at *;omega) hb (by omega) (by omega) (by omega)
  · have hh : Bad 0 c a b d := by intro t; apply rearrange (h t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
    exact singleton hh (by unfold Separate at *;omega) hc (by omega) (by omega) (by omega)
  · have hh : Bad 0 d a b c := by intro t; apply rearrange (h t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
    exact singleton hh (by unfold Separate at *;omega) hd (by omega) (by omega) (by omega)
  · omega
termination_by a.natAbs
decreasing_by unfold Separate at s;omega

theorem integer_opposite {p a b c d : ℤ} (s : Separate p a b c d) :
    ∃ t : ℝ, Opp (wave (t*p)) (wave (t*a)) (wave (t*b)) (wave (t*c)) (wave (t*d)) ∧
      ‖wave (t*p) + wave (t*a) + wave (t*b) + wave (t*c) + wave (t*d)‖ ≤ 1 := by
  by_contra! h
  exact no_bad_zero _ _ _ _ (by unfold Separate at *;omega) (Bad.shift h)

theorem integer_bound {p a b c d : ℤ} (s : Separate p a b c d) :
    ∃ t : ℝ, ‖wave (t*p) + wave (t*a) + wave (t*b) + wave (t*c) + wave (t*d)‖ ≤ 1 := by
  obtain ⟨t,_,ht⟩ := integer_opposite s
  exact ⟨t,ht⟩

theorem newman_opposite {p a b c d : ℕ} (s : Separate p a b c d) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ Opp (z^p) (z^a) (z^b) (z^c) (z^d) ∧ ‖z^p + z^a + z^b + z^c + z^d‖ ≤ 1 := by
  obtain ⟨t,h⟩ := integer_opposite (p:=p) (a:=a) (b:=b) (c:=c) (d:=d)
    (by unfold Separate at *;omega)
  refine ⟨wave t,wave_norm t,?_⟩
  have eq (k : ℕ) : wave (t * ↑(k:ℤ)) = wave t ^ k := by
    unfold wave
    rw [← Complex.exp_nat_mul]
    push_cast; congr 1;ring
  simpa only [eq] using h

theorem newman_five {p a b c d : ℕ} (s : Separate p a b c d) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z^p + z^a + z^b + z^c + z^d‖ ≤ 1 := by
  obtain ⟨z,hz,_,he⟩ := newman_opposite s
  exact ⟨z,hz,he⟩

#print axioms newman_opposite
#print axioms integer_bound
#print axioms newman_five
end Newman
