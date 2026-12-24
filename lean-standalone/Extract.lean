module

public import Prune

@[expose] public section
open scoped BigOperators
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped Classical
variable {B D I J : Type} [Fintype B] [Fintype D] [Nonempty D]
  [Fintype I] [Fintype J] {P : ℕ} [NeZero P] {a : J → I → ℤ}

def survivors (C : Chart P a) (p : Paint J (ZMod P) B D) (b : J → ℝ)
    (w : B → D) := univ.filter (stays C p b w)

omit [Fintype B] [Fintype D] [Nonempty D] in
lemma cap_survivors (C : Chart P a) (p : Paint J (ZMod P) B D) (b : J → ℝ)
    (bp : ∀ i, 0 ≤ b i) (w : B → D) (i : J) (s : ZMod P) :
    (#{x ∈ survivors C p b w | site P (a i) (C.Y x) = s}:ℝ) ≤ b i * P := by
  let A := survivors C p b w
  have eq :
      (#{x ∈ A | site P (a i) (C.Y x) = s}:ℝ) =
      ∑ t : ZMod P, bit (stays C p b w (C.box i (s,t))) := by
    let F (x : ZMod P × ZMod P) := if site P (a i) (C.Y x) = s then bit (stays C p b w x) else 0
    rw [← sum_boole]
    unfold A survivors
    rw [sum_filter]
    trans ∑ x,F x
    · apply sum_congr rfl
      intro x _
      unfold F bit
      split_ifs <;> rfl
    rw [← Equiv.sum_comp (C.box i) F,Fintype.sum_prod_type]
    simp only [F,C.on_row]
    rw [sum_comm]
    simp
  rw [eq]
  by_cases ok : load C p i w s ≤ b i
  · have h (t : ZMod P) : bit (stays C p b w (C.box i (s,t))) ≤ layer C p i w s t := by
      unfold layer
      rw [prod01]
      by_cases good : stays C p b w (C.box i (s,t))
      · rw [yes good,yes (fun j : Other i => good.1 j.val)]
      rw [no good];exact b0 _
    apply (sum_le_sum (s:=univ) (fun t _ => h t)).trans
    unfold load at ok
    rw [expect_eq_sum_div_card, card_univ,ZMod.card] at ok
    exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P) : (0:ℝ)<P)).mp ok
  have none (t : ZMod P) : ¬stays C p b w (C.box i (s,t)) := by
    intro ht
    have := ht.2 i
    rw [coords,C.on_row] at this
    exact ok this
  rw [sum_eq_zero (fun t _ => no (none t))]
  exact mul_nonneg (bp i) (by positivity)

def Disciplined (C : Chart P a) (p : Paint J (ZMod P) B D) (g : I → ℤ) : Prop :=
  ∀ (w : B → D) (x y : ZMod P × ZMod P) (i j : J),
    p.hit w i (coords C i x) → p.hit w j (coords C j y) →
    ∀ σ z : ℤ, (σ=1 ∨ σ= -1) →
    2*|dot (a i) (C.Y x)-σ*dot (a j) (C.Y y)-P*z| < |dot (a i) g| + |dot (a j) g| →
    σ = 1 ∧ i = j ∧ dot (a i) (C.Y x)-dot (a j) (C.Y y)=P*z

theorem extract {f : J → ℝ} {η : ℝ} {p : Paint J (ZMod P) B D}
    {C : Chart P a} {g : I → ℤ} (safe : Disciplined C p g)
    (sp : Sparse p f η) (ep : 0 ≤ η) (fp : ∀ i, 0 < f i) (fu : ∀ i,f i ≤ 1)
    (b : J → ℝ) (bp : ∀ i,0 ≤ b i) (room : ∀ i,center f i < b i)
    (k : ℝ) (large : k < (∏ i,f i) - penalty f b * η) :
    ∃ A : Finset (ZMod P × ZMod P), (P:ℝ)*P*k < A.card ∧ Safe a g P C.Y A ∧
        ∀ i (s : ZMod P), (#{x ∈ A | site P (a i) (C.Y x) = s}:ℝ) ≤ b i * P := by
  obtain ⟨w,hw⟩ : ∃ w, k < 𝔼 x, bit (stays C p b w x) := by
    by_contra! h
    exact (large.trans_le (survive sp ep fp fu C b room)).not_ge
      (expect_le univ_nonempty fun w _ => h w)
  refine ⟨survivors C p b w,?_,?_,cap_survivors C p b bp w⟩
  · unfold bit at hw
    rw [expect_eq_sum_div_card,sum_boole,card_univ,Fintype.card_prod,ZMod.card] at hw
    push_cast at hw
    have pp : (0:ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hw
  intro x hx y hy i j
  exact safe w x y i j ((mem_filter.mp hx).2.1 i) ((mem_filter.mp hy).2.1 j)

#print axioms extract
end NewmanGeneral.FiniteWave
