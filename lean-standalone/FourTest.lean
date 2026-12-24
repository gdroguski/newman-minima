module

public import Moments

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Complex Real
open scoped ComplexConjugate
variable {n D : ℕ} {a : Fin n → ℤ} {C : ℝ}

private def u := π - π/3
private def w (i : Fin 4) := E ((i.val:ℝ)*(π/3))

private lemma third_root : 1 + E u = E (π/3) := by
  have e := Complex.add_conj (E (π/3))
  rw [show (E (π/3)).re = 1/2 by rw [E,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_three],
    show (2:ℝ)*(1/2)=1 by norm_num,ofReal_one] at e
  unfold u
  rw [sub_eq_add_neg,E_add,E_pi,E_neg]
  linear_combination -e

private lemma third_re : (E u).re = -1/2 := by
  rw [E,exp_ofReal_mul_I_re,u,Real.cos_pi_sub,Real.cos_pi_div_three];ring

private lemma diagonal (h : Diameter a D) (ha : Function.Injective a) (C : ℝ)
    (x : ℤ) (i : Fin 4) :
    entry a D C u x x (w i) (w i) = (D:ℝ)*(n-1-C) := by
  rw [entry,sub_self,moment_zero h ha,mul_conj,normSq_eq_norm_sq,w,E_norm,one_pow,
    ofReal_one,one_mul]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.add_re,Complex.sub_re,
    Complex.conj_re,Complex.ofReal_re,third_re,zero_mul,sub_zero]
  ring

private lemma offdiag (h : Diameter a D) (ha : Function.Injective a)
    (nn : ∀ t, 0 ≤ gap a C t) (strong : (n:ℝ)-3 < C)
    (x : Fin 4 → ℤ) (strict : StrictMono x) (bd : ∀ i j, x i-x j < D)
    (mem : ∀ i, ∃ l, x i = a l)
    (i j : Fin 4) (lt : j < i) (v : ℝ) (hv : 0 ≤ v)
    (cos : Real.cos (((i.val:ℝ)-j.val+1)*(π/3)) = -v) :
    entry a D C u (x i) (x j) (w i) (w j) ≤ -(D:ℝ)*v := by
  have pos := sub_pos.mpr (strict lt)
  have hc : 0 < count a (x i-x j) := by
    obtain ⟨l,hl⟩ := mem i
    obtain ⟨m,hm⟩ := mem j
    exact card_pos.mpr ⟨(l,m),mem_filter.mpr ⟨mem_univ _,by simp [diff,hl,hm]⟩⟩
  have root : w i * conj (w j) * (1+E u) = E (((i.val:ℝ)-j.val+1)*(π/3)) := by
    rw [third_root,w,w,← E_neg,← E_add,← E_add];congr 1;ring
  have eq : entry a D C u (x i) (x j) (w i) (w j) =
      (D:ℝ) * count a (x i-x j) * (-v) := by
    rw [entry,moment_pos h C u pos (bd _ _),← symmetry h ha nn strong pos (bd _ _)]
    let r : ℂ := count a (x i-x j)
    rw [show w i * conj (w j) * (D * (r + r*E u)) =
      (D:ℂ)*r*(w i*conj (w j)*(1+E u)) by ring,root]
    unfold r
    simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,
      mul_zero,add_zero,sub_zero,E,Complex.exp_ofReal_mul_I_re,cos]
  rw [eq]
  have hl : (1:ℝ) ≤ count a (x i-x j) := by exact_mod_cast hc
  nlinarith [mul_nonneg (show 0 ≤ (D:ℝ)*v by positivity) (sub_nonneg.mpr hl)]

theorem four_test (h : Diameter a D) (ha : Function.Injective a)
    (nn : ∀ t, 0 ≤ gap a C t)
    (x : Fin 4 → ℤ) (strict : StrictMono x) (bd : ∀ i j, x i-x j < D)
    (mem : ∀ i, ∃ l, x i = a l) : C ≤ (n:ℝ)-3 := by
  by_contra! strong
  let A (i j : Fin 4) := entry a D C u (x i) (x j) (w i) (w j)
  have sym (i j : Fin 4) : A i j = A j i := entry_swap _ _ _ _ _
  have diag (i : Fin 4) : A i i = (D:ℝ)*(n-1-C) := diagonal h ha C _ _
  have one (i j : Fin 4) (lt : j < i) (d : i.val = j.val + 1) :
      A i j ≤ -(D:ℝ)*(1/2) := by
    apply offdiag h ha nn strong x strict bd mem i j lt _ (by norm_num)
    rw [d];push_cast
    rw [show ((j.val:ℝ)+1-j.val+1)*(π/3) = π-π/3 by ring,
      Real.cos_pi_sub,Real.cos_pi_div_three]
  have two (i j : Fin 4) (lt : j < i) (d : i.val = j.val + 2) :
      A i j ≤ -(D:ℝ)*1 := by
    apply offdiag h ha nn strong x strict bd mem i j lt _ (by norm_num)
    rw [d];push_cast
    rw [show ((j.val:ℝ)+2-j.val+1)*(π/3) = π by ring,Real.cos_pi]
  have three : A 3 0 ≤ -(D:ℝ)*(1/2) := by
    apply offdiag h ha nn strong x strict bd mem 3 0 (by decide) _ (by norm_num)
    rw [show (((3:Fin 4).val:ℝ)-(0:Fin 4).val+1)*(π/3) = π/3+π by norm_num;ring,
      Real.cos_add_pi,Real.cos_pi_div_three]
  have ps : 0 ≤ ∑ i, ∑ j, A i j := positive_form u nn x w
  simp only [Fin.sum_univ_four,diag,sym 0 1,sym 0 2,sym 0 3,sym 1 2,sym 1 3,sym 2 3] at ps
  have dp : 0 < (D:ℝ) := by exact_mod_cast h.pos
  linarith only [ps, one 1 0 (by decide) rfl,one 2 1 (by decide) rfl,one 3 2 (by decide) rfl,
    two 2 0 (by decide) rfl,two 3 1 (by decide) rfl,three,
    mul_pos dp (sub_pos.mpr strong)]

#print axioms four_test
end NewmanGeneral
