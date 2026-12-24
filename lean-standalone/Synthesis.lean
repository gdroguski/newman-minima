module

public import SeedLimit

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Filter Real Complex

/-- The outstanding analytic principle. Each scaled Fourier coefficient
is within δ of a nonnegative contraction of an auxiliary value. The
polynomial is also within δ in normalized supremum norm of the joined waves.
See PROOF.md sections 3 and 4 for the written argument. -/
def OrientedSynthesis : Prop :=
  ∀ a b : ℝ, 0 < a → 1 ≤ b → a*b=1 → Seed.Good a b →
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∃ f : ℕ → ℝ,
    (∀ i ∈ range m, ∃ r y : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ -a ≤ y ∧ y ≤ b ∧ |f i-r*y| ≤ δ) ∧
    ∀ z : ℂ, ‖z‖=1 → ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 1+δ ∧
      ‖meanPoly f (range m) z - (Real.sqrt m:ℂ)*w‖ ≤ δ*Real.sqrt m

lemma shrink_range {a b d x r y : ℝ} (ap : 0 < a) (b1 : 1 ≤ b) (ab : a*b=1)
    (dp : 0 < d) (r0 : 0 ≤ r) (r1 : r ≤ 1) (ya : -a ≤ y) (yb : y ≤ b)
    (err : |x - r*y| ≤ d) :
    -1 ≤ b/(1+b*d)*x ∧ b/(1+b*d)*x ≤ b^2 := by
  have bp : 0 < b := by linarith
  have small := mul_le_mul_of_nonneg_left ya r0
  have big := mul_le_mul_of_nonneg_left yb r0
  have lower : -a-d ≤ x := by nlinarith [(abs_le.mp err).1]
  have upper : x ≤ b+d := by nlinarith [(abs_le.mp err).2]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have g : b ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_right b1 (sq_nonneg b)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left lower bp.le]
  · linarith [mul_le_mul_of_nonneg_left upper bp.le,mul_le_mul_of_nonneg_right g dp.le]

theorem projected_wave (synthesis : OrientedSynthesis) {q : ℕ} (qp : 0 < q) : Wave q := by
  let b := Real.sqrt (2*(q:ℝ)-1)
  let a := b⁻¹
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qp
  have b1 : 1 ≤ b := by apply Real.le_sqrt_of_sq_le;linarith
  have bp : 0 < b := by linarith
  have bq : b^2=2*q-1 := Real.sq_sqrt (by linarith)
  have ap : 0 < a := inv_pos.mpr bp
  have ab : a*b=1 := inv_mul_cancel₀ bp.ne'
  intro ε ep
  let d := min (ε/(b+b^2)) (1/(2*b))
  have dp : 0 < d := lt_min (by positivity) (by positivity)
  have de : d*(b+b^2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have db : d*(2*b) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let l := b/(1+b*d)
  have lp : 0 < l := div_pos bp (by positivity)
  filter_upwards [synthesis a b ap b1 ab (Seed.biased_seed ap bp ab) d dp] with m hm
  obtain ⟨f,fe,fw⟩ := hm
  refine ⟨fun i => l*f i,?_,?_⟩
  · intro i hi
    obtain ⟨r,y,r0,r1,ya,yb,e⟩ := fe i hi
    rw [← bq]
    exact shrink_range ap b1 ab dp r0 r1 ya yb e
  intro z hz
  obtain ⟨w,wl,wu,e⟩ := fw z hz
  have eq : meanPoly (fun i => l*f i) (range m) z =
      (l:ℂ)*meanPoly f (range m) z := by simp [meanPoly,mul_sum,mul_assoc]
  have ne : ‖(Real.sqrt m:ℂ)*w‖ = Real.sqrt m * ‖w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have lo : (1-d)*Real.sqrt m ≤ ‖meanPoly f (range m) z‖ := by
    have le := norm_sub_norm_le ((Real.sqrt m:ℂ)*w) (meanPoly f (range m) z)
    rw [norm_sub_rev,ne] at le
    linarith [mul_le_mul_of_nonneg_left wl (Real.sqrt_nonneg (m:ℝ))]
  have hi : ‖meanPoly f (range m) z‖ ≤ (1+2*d)*Real.sqrt m := by
    have le := norm_sub_norm_le (meanPoly f (range m) z) ((Real.sqrt m:ℂ)*w)
    rw [ne] at le
    linarith [mul_le_mul_of_nonneg_left wu (Real.sqrt_nonneg (m:ℝ))]
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp]
  change (b-ε)*Real.sqrt m ≤ _ ∧ _ ≤ (b+1)*Real.sqrt m
  have x : b-ε ≤ l*(1-d) := by
    unfold l; rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [show 0 ≤ ε*b*d by positivity]
  have y : l*(1+2*d) ≤ b+1 := by
    unfold l;rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ (b+1)*b*d by positivity]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right x (Real.sqrt_nonneg (m:ℝ)),
       mul_le_mul_of_nonneg_left lo lp.le]
  · linarith only [mul_le_mul_of_nonneg_right y (Real.sqrt_nonneg (m:ℝ)),
       mul_le_mul_of_nonneg_left hi lp.le]

lemma wave_family (h : OrientedSynthesis) : SparseWaves :=
  fun Q => ⟨Q+1,Nat.lt_succ_self Q,projected_wave h (by omega)⟩

#print axioms projected_wave
end NewmanGeneral
