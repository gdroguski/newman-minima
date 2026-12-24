module

public import RealSection
public import Waves

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Filter Finset Real Complex
open scoped Topology ComplexConjugate

/-- Curvature and the phase of a single leading integral, before simplification.
The parameter t is k(T + l/n) + s*y, expressed in turns. -/
def saddle (A : ℂ) (s G χ t : ℝ) :=
  (A / (Real.sqrt |s|:ℂ) * turn ((if 0 < s then (1:ℝ) else -1) / 8)) *
  ((G:ℂ) * Real.sqrt |s| * χ * turn (t-(if 0 < s then (1:ℝ) else -1) / 8))

lemma saddle_eval (A : ℂ) (s G χ t : ℝ) (nz : s ≠ 0) :
    saddle A s G χ t = ((G*χ:ℝ):ℂ) * (A*turn t) := by
  have sp : (Real.sqrt |s|:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr nz)).ne'
  have eq (b : ℝ) : turn b * turn (t-b) = turn t := by
    unfold turn;rw [← E_add];congr 1;ring
  unfold saddle
  conv => rhs; rw [← eq ((if 0 < s then (1:ℝ) else -1) / 8)]
  push_cast
  field_simp

variable {J : Type} [Fintype J] {H : ℕ} (n : J → ℕ) [∀ i,NeZero (n i)]
    (s : J → ℝ) (T : J → Fin H → ℝ) (A : ∀ i, ZMod (n i) → ℂ)

def term (k : ℕ) (h : Fin H) (y G χ : ℝ) (i : J) (l : ZMod (n i)) : ℂ :=
  saddle (A i l) (s i) G χ (k*(T i h + (l.val:ℝ)/n i) + s i*y)

def paired (n : J → ℕ) [∀ i,NeZero (n i)] (v : ∀ i, ZMod (n i) → ℂ) :=
  ∑ i, 2 * (∑ l,v i l).re

theorem collapse (nz : ∀ i,s i ≠ 0) (k : ℕ) (h : Fin H) (y G χ : ℝ) :
    paired n (term n s T A k h y G χ) = (G*χ)*principal n s T A k h y := by
  unfold paired term principal
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [saddle_eval _ _ _ _ _ (nz i),← mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma pair_lipschitz (u v : ∀ i, ZMod (n i) → ℂ) :
    |paired n u - paired n v| ≤ 2*∑ i,∑ l, ‖u i l-v i l‖ := by
  unfold paired
  rw [← sum_sub_distrib,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum;intro i _
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← Complex.sub_re,← sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans (norm_sum_le _ _)) (by norm_num)

def localized (F : UC) (m k : ℕ) (τ : ℝ) : Prop :=
  ∃ (h : Fin H) (y G χ : ℝ) (u : ∀ i, ZMod (n i) → ℂ),
    0 ≤ G ∧ G ≤ 1 ∧ 0 ≤ χ ∧ χ ≤ 1 ∧
    (∑ i, ∑ l, ‖u i l - term n s T A k h y G χ i l‖) ≤ 2*τ ∧
    |realPart F m k - paired n u| ≤ 161*τ + 320*Real.sqrt τ

/-- A purely continuous Fourier estimate, with no polynomial approximation
or integer frequency optimization in its conclusion. -/
def ArcBounds : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/4 →
  ∀ (J : Type) [Fintype J] (H : ℕ), 0 < H →
  ∀ (n : J → ℕ) [∀ i, NeZero (n i)] (s : J → ℝ)
    (T : J → Fin H → ℝ) (A : ∀ i, ZMod (n i) → ℂ),
    Room n (fun i => |s i|) T →
    (∀ i, s i ≠ 0) →
    1-τ ≤ 2*∑ i, (n i:ℝ)* |s i| →
    2*(∑ i, (n i:ℝ)* |s i|) < 1 →
    (∀ i l, Real.sqrt |s i| ≤ ‖A i l‖ ∧ ‖A i l‖ ≤ (1+τ)*Real.sqrt |s i|) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∃ F : UC,
      (∀ x, F (-x)=conj (F x)) ∧ (∀ x, 1 ≤ ‖F x‖ ∧ ‖F x‖ ≤ 1+τ) ∧
      exterior F m C ∧ ∀ k ∈ range m, localized n s T A F m k τ

theorem join_of_bounds (analytic : ArcBounds) : Joined := by
  intro δ dp
  let t := min (δ/500) (1/2)
  have tp : 0 < t := by unfold t;positivity
  have t1 : t ≤ 1/2 := min_le_right _ _
  have t2 : t ≤ δ/500 := min_le_left _ _
  have ts : t^2 ≤ t := by nlinarith
  have cost : 165*t^2+320*Real.sqrt (t^2) ≤ δ := by rw [Real.sqrt_sq tp.le];linarith
  refine ⟨t^2,by positivity,?_⟩
  intro J fj H hp n nn s T A dis nz cov up amp
  obtain ⟨C,cp,full⟩ := analytic (t^2) (by positivity) (by nlinarith) J H hp n s T A dis nz cov up amp
  filter_upwards [full,finite_projection cp dp] with m hm proj
  obtain ⟨F,sym,mag,out,inside⟩ := hm
  refine ⟨realPart F m,?_,proj F sym (fun x => ⟨(mag x).1,by linarith [(mag x).2]⟩) out⟩
  intro k hk
  obtain ⟨h,y,G,χ,u,g0,g1,c0,c1,main,gap⟩ := inside k hk
  refine ⟨h,y,G*χ,mul_nonneg g0 c0,(mul_le_of_le_one_left c0 g1).trans c1,?_⟩
  rw [← collapse n s T A nz]
  apply le_trans (abs_sub_le _ (paired n u) _)
  linarith only [cost,main,gap,pair_lipschitz n u (term n s T A k h y G χ)]

#print axioms collapse
#print axioms join_of_bounds
end NewmanGeneral.FiniteWave
