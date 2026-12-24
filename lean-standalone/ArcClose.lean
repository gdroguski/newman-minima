module

public import ArcIdentify

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

open Finset
variable {J : Type} [Fintype J] {H : ℕ} {τ η ε : ℝ} (n : J → ℕ) [∀ i,NeZero (n i)]
    (s : J → ℝ) (T : J → Fin H → ℝ) (A : ∀ i,ZMod (n i) → ℂ)

theorem realize_all (hp : 0 < H) (tp : 0<τ) (ts : τ ≤ 1/4)
    (nz : ∀ i, s i ≠ 0)
    (amp : ∀ i l, Real.sqrt |s i| ≤ ‖A i l‖ ∧ ‖A i l‖ ≤ (1+τ)*Real.sqrt |s i|)
    (ep : 0<ε) :
    ∃ (y : ℝ) (P : Profile H τ y) (V : Cells n H → Block τ),
    (∀ w,(V w).l = |center (loc n T w)| - wt n s w*P.D) ∧
    (∀ w,(V w).r = |center (loc n T w)| + wt n s w*P.D) ∧
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, ∀ w,
      |(lifted (V w) m k).re - (expected n s T A P m k w).re| ≤ ε := by
  have item (w : Cells n H) :=
    tile w.2.2 (center (loc n T w)) (v:=-s w.1) (A:=A w.1 w.2.1)
      (neg_ne_zero.mpr (nz w.1)) ep (by rw [abs_neg];exact amp _ _)
  choose δ dp each using item
  have common : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ w, y < δ w :=
    eventually_all.mpr fun w => (eventually_lt_nhds (dp w)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,yp,u⟩ := ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0<y from self_mem_nhdsWithin).and common).exists
  obtain ⟨P⟩ := profile_exists hp tp ts yp
  choose V L R hit using (fun w => each w y (u w).le P)
  refine ⟨y,P,V,?_,?_,?_⟩
  · intro w;rw [L,abs_neg];rfl
  · intro w;rw [R,abs_neg];rfl
  filter_upwards [eventually_all.mpr hit] with m e
  exact fun k w => e w k

theorem arc_bounds : ArcBounds := by
  intro τ tp ts J fj H hp n nn s T A rm nz cover _ amp
  let N := (Fintype.card (Cells n H):ℝ)
  let ε := τ/(N+1)
  have np : 0 ≤ N := Nat.cast_nonneg _
  have ep : 0<ε := by unfold ε;positivity
  have ne : N*ε ≤ τ := by
    unfold ε;rw [← mul_div_assoc,div_le_iff₀ (by positivity)];linarith
  obtain ⟨y,P,V,L,R,bound⟩ := realize_all n s T A hp tp ts nz amp ep
  obtain ⟨lay,short⟩ := coverage n s T hp ts P rm nz cover V L R
  obtain ⟨C,cp,good⟩ := circle_of_layout tp ts V lay short
  refine ⟨C,cp,?_⟩
  filter_upwards [good,bound] with m wave close
  obtain ⟨F,sym,band,ext,point⟩ := wave
  refine ⟨F,sym,band,ext,?_⟩
  intro k _
  obtain ⟨h,z,χ,c0,c1,ex⟩ := leading n s T A P hp nz m k
  refine ⟨h,z,1,χ,term n s T A k h z 1 χ,zero_le_one,le_rfl,c0,c1,?_,?_⟩
  · simp [tp.le]
  have sumerr : |(∑ w,2*(lifted (V w) m k).re) - ∑ w,2*(expected n s T A P m k w).re| ≤
      2*τ := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_sum (g:=fun _ => 2*ε) ?_)
    · rw [sum_const,card_univ,nsmul_eq_mul]
      change N*(2*ε) ≤ 2*τ
      linarith
    intro w _
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (close k w) (by norm_num)
  rw [← ex]
  apply le_trans (abs_sub_le _ (∑ w, 2*(lifted (V w) m k).re) _)
  linarith only [point k,sumerr,tp,Real.sqrt_nonneg τ]

#print axioms arc_bounds

end NewmanGeneral.Osc

