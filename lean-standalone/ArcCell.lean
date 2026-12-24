module

public import ArcSweep

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {H : ℕ} {τ η v c : ℝ} (P : Profile H τ η)

theorem one_block (h : Fin H) (c : ℝ) {A : ℂ} (nz : v ≠ 0)
    (amp : Real.sqrt |v| ≤ ‖A‖ ∧ ‖A‖ ≤ (1+τ)*Real.sqrt |v|) :
    ∃ B : Block τ, B.l = c- |v| *P.D ∧ B.r = c+ |v| *P.D ∧
     ∀ m k, B.coeff m k = modulated A v * (↑|v|:ℂ) *
       seg (P.p h) (arg m k (sweep P h v c) (action P h v)) (P.a h) (P.b h) := by
  let T := sweep P h v c
  let ψ := action P h v
  let z := modulated A v
  obtain ⟨U,p,_,eq⟩ := (sweep_curve P h c nz).realize
    (twice.fixed (fun _ => z) (norm_nonneg z) (fun _ => le_rfl))
    (fun _ _ _ => modulated_band nz amp)
  have e (m k) : moment (T (P.a h)) (T (P.b h)) (U m) k = z * v *
      seg (P.p h) (arg m k T ψ) (P.a h) (P.b h) := by
    unfold T
    rw [eq,seg,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [wave,ψ]
    rw [(sweep_der P h v c x).deriv]
    push_cast;ring
  have l : T (P.a h)= c - v*P.D := by unfold T sweep;rw [P.start];ring
  have r : T (P.b h)= c + v*P.D := by unfold T sweep;rw [P.stop]
  rcases nz.lt_or_gt with vx|vx
  · have ne : T (P.b h) < T (P.a h) := by rw [l,r];nlinarith [P.dp]
    let B : Block τ := ⟨_,_,_,_,_,ne,P.ap h |>.trans (P.ab h),P.bu h,P.ap h,
      (P.ab h).trans (P.bu h),p.reverse⟩
    refine ⟨B,?_,?_,?_⟩
    · change T (P.b h) = _;rw [r,abs_of_neg vx];ring
    · change T (P.a h) = _;rw [l,abs_of_neg vx];ring
    intro m k
    change moment (T (P.b h)) (T (P.a h)) (U m) k = _
    rw [abs_of_neg vx,show moment (T (P.b h)) (T (P.a h)) (U m) k =
      -moment (T (P.a h)) (T (P.b h)) (U m) k from integral_symm _ _]
    rw [e];unfold z T ψ;push_cast;ring
  have ne : T (P.a h) < T (P.b h) := by rw [l,r];nlinarith [P.dp]
  let B : Block τ := ⟨_,_,_,_,_,ne,P.ap h,(P.ab h).trans (P.bu h),
    (P.ap h).trans (P.ab h),P.bu h,p⟩
  rw [abs_of_pos vx]
  exact ⟨B,l,r,e⟩

lemma reflected_block (B : Block τ) :
    ∃ V : Block τ,V.l = -B.r ∧ V.r = -B.l ∧
     ∀ m k,(lifted V m k).re = (lifted B m k).re := by
  let V : Block τ :=
    ⟨_,_,_,_,_,neg_lt_neg B.ord,B.vp,B.vu,B.up,B.uu,B.path.mirror⟩
  refine ⟨V,rfl,rfl,fun m k => ?_⟩
  have e : V.coeff m k = conj (B.coeff m k) := moment_reflect .. 
  rw [lifted,lifted,e]
  simp [Complex.mul_re]

#print axioms one_block

end NewmanGeneral.Osc

