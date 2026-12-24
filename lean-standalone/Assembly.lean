module

public import Arcs

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Complex Real

/-- All remaining inequalities for a single target length. -/
structure SizeData (n N W M b J : ℕ) (l A d r s : ℝ) : Prop where
  arcs : Arcs N W M b l A d
  np : 0 < N
  supp : N+2*W ≤ M
  rp : 0 < r
  tiny : r ≤ 1/16
  el : (N:ℝ)+W+1/2 + A + r*M ≤ n
  eu : (n:ℝ) ≤ (N:ℝ)+W+1/2 - A + 3*r*M
  room : 3*A*(2*b/M) ≤ r/2
  nd : n ≤ 2*M+1
  jp : 0 < J
  small : 2*π/(J:ℝ) ≤ 1
  sp : 0 < s
  ss : s ≤ 1
  cost : Real.exp (s^2*((2*(M:ℝ)+1)*(8*r)+4*W))*(4*(J:ℝ)) < Real.exp (s*(l/32))
  grid : (n:ℝ)*(2*M:ℕ)*(4*π/J) ≤ l/8

theorem assemble {n N W M b J : ℕ} {l A d r s : ℝ}
    (size : SizeData n N W M b J l A d r s)
    (f : ℕ → ℝ) (sg : ∀ i ≤ 2*N, f i = 1 ∨ f i = -1)
    (bd : ∀ z : ℂ, ‖z‖=1 → 4*l ≤ ‖meanPoly f (range (2*N+1)) z‖ ∧
                               ‖meanPoly f (range (2*N+1)) z‖ ≤ A) : Window n l := by
  let g := signedPart N f r
  let U := amplitude A g (cut M b)
  let η := (n - ((N:ℝ)+W+1/2) - (g 0).re) / M
  let p := prob N W M b f r η U
  have P := size.arcs
  have mp := P.wp.trans_le P.wm
  have pm : (0:ℝ) < M := by positivity
  obtain ⟨hl,osc⟩ := signed_bounds size.np P size.rp size.tiny bd
  have cap : |(g 0).re| ≤ A := (Complex.abs_re_le_norm _).trans (hl 0).2
  have el : r ≤ η := by
    unfold η; apply (le_div_iff₀ pm).mpr
    linarith only [size.el,(abs_le.mp cap).2]
  have eu : η ≤ 3*r := by
    unfold η;apply (div_le_iff₀ pm).mpr
    linarith only [size.eu,(abs_le.mp cap).1]
  have room : |U| * (2*b/M) ≤ r/2 := by
    rw [show |U| = 3*A from abs_amplitude (P.lp.trans_le P.la) _ _]
    exact size.room
  have marg : Margins N W M b f r η U :=
    ⟨mp,size.rp,size.tiny,el,eu,sg,room⟩
  refine ⟨2*M,J,moved M p,s,?_,?_,size.nd,size.jp,size.small,size.sp,size.ss,?_,size.grid,?_⟩
  · intro i _
    exact ⟨(marg.point _).1,(marg.point _).2.1⟩
  · unfold moved
    rw [translate_sum M p,prob_sum size.supp mp]
    change _ + (g 0).re + η * M = _
    unfold η
    rw [div_mul_cancel₀ _ pm.ne'];ring
  · apply lt_of_le_of_lt _ size.cost
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (marg.variance size.supp) (sq_nonneg _)))
      (by positivity)
  · intro j
    obtain ⟨t,tp,pi,e⟩ := arbitrary_phase M p (mesh J j) (E_norm _)
    have h := arc_control P (size.rp.le.trans el) (show η ≤ 1 by linarith [size.tiny]) g
      (fun t => (hl t).2) osc tp pi
    refine ⟨backing N W M η t,g t,U*wing M b t,?_,(hl t).1,h⟩
    rw [e,prob_eval size.supp mp]
    congr 1
    unfold g
    apply Complex.ext <;> simp

#print axioms assemble
end NewmanGeneral
