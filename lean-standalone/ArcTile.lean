module

public import ArcCell

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {H : ℕ} {τ v ε : ℝ}

theorem tile (h : Fin H) (c : ℝ) {A : ℂ} (nz : v ≠ 0) (ep : 0<ε)
    (amp : Real.sqrt |v| ≤ ‖A‖ ∧ ‖A‖ ≤ (1+τ)*Real.sqrt |v|) :
    ∃ η₀ : ℝ, 0<η₀ ∧ ∀ η : ℝ, η ≤ η₀ → ∀ P : Profile H τ η,
      ∃ V : Block τ, V.l = |c| - |v| *P.D ∧ V.r = |c| + |v| *P.D ∧
        ∀ᶠ m : ℕ in atTop, ∀ k : ℤ,
          |(lifted V m k).re - (mainTerm P h v c A m k).re| ≤ ε := by
  let z := modulated A v * (↑|v|:ℂ)
  have plus : 0 < ‖z‖+1 := by positivity
  obtain ⟨η₀,h₀,ok⟩ := stationary nz (div_pos ep plus)
  refine ⟨η₀,h₀,?_⟩
  intro η small P
  obtain ⟨B,bl,br,eq⟩ := one_block P h c nz amp
  have est : ∀ᶠ m : ℕ in atTop, ∀ k : ℤ,
      |(lifted B m k).re - (mainTerm P h v c A m k).re| ≤ ε := by
    filter_upwards [ok _ _ (P.ab h).le _ (P.pc h) (P.small h)
      ((P.left h).trans small) ((P.right h).trans small),eventually_gt_atTop 0] with m e mp
    intro k
    have d := e _ _ (arg_slope (m:=m) mp k v (sweep_der P h v c) (action_der P h v))
    rw [← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    rw [lifted,eq,← target_hit P h c A nz mp, mul_left_comm (↑(Real.sqrt m):ℂ)
       (modulated A v * (↑|v|:ℂ)),← mul_sub,norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left d (norm_nonneg _))
    change ‖z‖*(ε/(‖z‖+1)) ≤ ε
    rw [← mul_div_assoc,div_le_iff₀ plus];linarith
  rcases le_total 0 c with cp|cn
  · rw [abs_of_nonneg cp]; exact ⟨B,bl,br,est⟩
  obtain ⟨V,l,r,p⟩ := reflected_block B
  refine ⟨V,by rw [l,br,abs_of_nonpos cn];ring,by rw [r,bl,abs_of_nonpos cn];ring,?_⟩
  filter_upwards [est] with m e
  intro k;rw [p];exact e k

#print axioms tile

end NewmanGeneral.Osc

