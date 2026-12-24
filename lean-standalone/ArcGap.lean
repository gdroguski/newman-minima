module

public import ArcGapPrep

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {l r u v τ x y : ℝ} {F : Signal}

lemma fill {p q : ℝ} {L R : ℕ → ℂ}
    (lr : l<r) (tp : 0<τ) (ts : τ ≤ 1/4)
    (up : 0<u) (uu : u<1) (vp : 0<v) (vu : v<1)
    (pp : 0<p) (qu : q<1) (space : r-l < (q-p)*(4*τ))
    (left : ∀ m,Band τ (L m)) (right : ∀ m,Band τ (R m)) :
    ∃ U, Path τ l r u v U ∧ (∀ m,U m l=L m) ∧ (∀ m,U m r=R m) ∧
      ∀ᶠ m : ℕ in atTop, ∀ k : ℤ,
        amount l r U m k ≤ (r-l) + toll τ p q ((k:ℝ)/m) := by
  let D := (r-l)/(4*τ)
  have dp : 0 < D := div_pos (sub_pos.mpr lr) (by positivity)
  have wid : D < q-p := (div_lt_iff₀ (by positivity)).mpr space
  obtain ⟨x,⟨px,xq⟩,avoid⟩ := (Set.Ioo_infinite (show p<q-D by linarith)).exists_notMem_finset
    ({u,v-D} : Finset ℝ)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at avoid
  let y := x+D
  have xy : x < y := lt_add_of_pos_right x dp
  have yq : y < q := by unfold y;linarith
  have ux : u ≠ x := Ne.symm avoid.1
  have yv : y ≠ v := by intro e;apply avoid.2;unfold y at e;linarith
  obtain ⟨d,h,mid,lo,hi⟩ := little_sides lr ux yv
  have one (_ : ℕ) : Band τ (1:ℂ) := by simp [Band,tp.le]
  have xp := pp.trans px
  have yu := yq.trans qu
  have yp := xp.trans xy
  have xu := xy.trans yu
  obtain ⟨A,a,al,ar,ea⟩ := connector up uu xp xu ux
    (by linarith : l≠l+d) ts left one
  obtain ⟨B,b,bl,br,eb⟩ := connector xp xu yp yu xy.ne mid.ne ts one one
  obtain ⟨C,c,cl,cr,ec⟩ := connector yp yu vp vu yv
    (by linarith : r-d≠r) ts one right
  obtain ⟨U,hu,ul,ur,eq⟩ := a.join b (by linarith) mid.le (fun m => (ar m).trans (bl m).symm)
  obtain ⟨W,hw,wl,wr,eq'⟩ := hu.join c (by linarith) (by linarith)
    (fun m => (ur m).trans ((br m).trans (cl m).symm))
  refine ⟨W,hw,fun m => (wl m).trans ((ul m).trans (al m)),fun m => (wr m).trans (cr m),?_⟩
  have ratio : (r-d-(l+d))/(y-x) ≤ 4*τ := by
    rw [div_le_iff₀ (sub_pos.mpr xy),show y-x=D by unfold y;ring,
      show 4*τ*D=r-l by unfold D;field_simp]
    linarith
  filter_upwards [eventually_gt_atTop 0,
    middle_cost mid tp px xy yq ratio eb (show 0<(r-l)/2 by linarith)] with m mp e
  intro k
  have L := (ea m mp k).1.trans lo
  have R := (ec m mp k).1.trans hi
  have M := e k
  unfold amount at *
  rw [eq',eq]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (Real.sqrt_nonneg _))
  linarith only [L,R,M]

#print axioms fill

end NewmanGeneral.Osc

