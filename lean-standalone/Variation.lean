module

public import Taper
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Metric Complex Real

/-- The uniform two-sided Littlewood result, stated with the degree convention. -/
def FlatLittlewood : Prop := ∃ δ Δ : ℝ, 0 < δ ∧ 0 < Δ ∧
  ∀ n : ℕ, 2 ≤ n → ∃ f : ℕ → ℝ,
    (∀ i ≤ n, f i = 1 ∨ f i = -1) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      δ * Real.sqrt n ≤ ‖∑ i ∈ range (n+1), (f i:ℂ)*z^i‖ ∧
      ‖∑ i ∈ range (n+1), (f i:ℂ)*z^i‖ ≤ Δ * Real.sqrt n

private lemma in_disc {f : ℂ → ℂ} {B : ℝ} (hd : Differentiable ℂ f)
    (bd : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ B := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U:=closedBall (0:ℂ) 1) isBounded_closedBall hd.diffContOnCl
  · intro w hw
    apply bd
    simpa only [Metric.mem_sphere,dist_zero_right] using frontier_closedBall_subset_sphere hw
  exact subset_closure (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)

private lemma reversed (n : ℕ) (f : ℕ → ℝ) {z : ℂ} (nz : z ≠ 0) :
    z^n * (∑ i ∈ range (n+1), (f i:ℂ)*(z⁻¹)^i) =
      ∑ i ∈ range (n+1), (f i:ℂ)*z^(n-i) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [pow_sub₀ z nz (Nat.le_of_lt_succ (mem_range.mp hi)),inv_pow]
  ring

lemma disk_deriv {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) {B : ℝ} (bp : 0 ≤ B)
    (bd : ∀ z : ℂ, ‖z‖ = 1 → ‖meanPoly f (range (n+1)) z‖ ≤ B)
    (x : ℂ) (hx : ‖x‖ ≤ 1) :
    ‖deriv (meanPoly f (range (n+1))) x‖ ≤ Real.exp 1 * B * n := by
  have np : (0:ℝ) < n := by positivity
  have dif : Differentiable ℂ (meanPoly f (range (n+1))) := by unfold meanPoly;fun_prop
  let g (z : ℂ) := ∑ i ∈ range (n+1), (f i:ℂ)*z^(n-i)
  have gd : Differentiable ℂ g := by unfold g;fun_prop
  have gb (z : ℂ) (hz : ‖z‖ = 1) : ‖g z‖ ≤ B := by
    have nz : z ≠ 0 := by intro e;rw [e,norm_zero] at hz;norm_num at hz
    unfold g
    rw [← reversed n f nz,norm_mul,norm_pow,hz,one_pow,one_mul]
    exact bd _ (by rw [norm_inv,hz,inv_one])
  rw [show Real.exp 1*B*n=Real.exp 1*B/((n:ℝ)⁻¹) by simp]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) dif.diffContOnCl
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  rcases le_or_gt ‖z‖ 1 with h|h
  · exact (in_disc dif bd h).trans (le_mul_of_one_le_left bp (Real.one_le_exp_iff.mpr zero_le_one))
  have nz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1 := in_disc gd gb (z:=z⁻¹) (by rw [norm_inv];exact inv_le_one_of_one_le₀ h.le)
  have h2 : z^n*g (z⁻¹) = meanPoly f (range (n+1)) z := by
    unfold g meanPoly
    rw [← reversed n f (inv_ne_zero nz),inv_inv,← mul_assoc,← mul_pow,mul_inv_cancel₀ nz,
      one_pow,one_mul]
  have low : ‖z‖ ≤ Real.exp ((n:ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp ((n:ℝ)⁻¹),norm_le_norm_sub_add z x]
  have pw := pow_le_pow_left₀ (norm_nonneg z) low n
  rw [← Real.exp_nat_mul,mul_inv_cancel₀ np.ne'] at pw
  rw [← h2,norm_mul,norm_pow]
  exact mul_le_mul pw h1 (norm_nonneg _) (Real.exp_pos _).le

lemma poly_variation {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) {B : ℝ} (bp : 0 ≤ B)
    (bd : ∀ z : ℂ, ‖z‖ = 1 → ‖meanPoly f (range (n+1)) z‖ ≤ B)
    (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖meanPoly f (range (n+1)) y - meanPoly f (range (n+1)) x‖ ≤
      Real.exp 1 * B * n * ‖y-x‖ := by
  have dif : Differentiable ℂ (meanPoly f (range (n+1))) := by unfold meanPoly;fun_prop
  have ball (z : ℂ) : z ∈ closedBall (0:ℂ) 1 ↔ ‖z‖ ≤ 1 := by rw [mem_closedBall,dist_zero_right]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => dif z) (fun z hz => disk_deriv hn f bp bd z ((ball _).mp hz))
    (convex_closedBall _ _) ((ball _).mpr hx.le) ((ball _).mpr hy.le)

lemma E_diff (t s : ℝ) (h : |t-s| ≤ 1) : ‖E t - E s‖ ≤ 2*|t-s| := by
  rw [show E t - E s = (E (t-s)-1)*E s by rw [sub_mul,one_mul,← E_add,sub_add_cancel],
      norm_mul,E_norm,mul_one]
  have e : ‖((↑(t-s):ℂ)*I)‖ = |t-s| := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one]
  simpa only [E,e] using Complex.norm_exp_sub_one_le (x:=((↑(t-s):ℂ)*I)) (e.le.trans h)

lemma centered_eq (N : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    trig N (fun i => f (i+N).toNat) t * tone N t = meanPoly f (range (2*N+1)) (E t) := by
  rw [← mean_eq]
  unfold moved
  simp only [sub_add_cancel,Int.toNat_natCast]

lemma center_sign {N : ℕ} (hn : 0 < N) (f : ℕ → ℝ) {B : ℝ} (bp : 0 ≤ B)
    (bd : ∀ z : ℂ, ‖z‖ = 1 → ‖meanPoly f (range (2*N+1)) z‖ ≤ B)
    (t s : ℝ) (h : |t-s| ≤ 1) :
    let F := trig N (fun i => f (i+N).toNat)
    ‖F t - F s‖ ≤ (4 * Real.exp 1 + 2)*B*N*|t-s| := by
  let F := trig N (fun i => f (i+N).toNat)
  have ident (u : ℝ) : F u*tone N u = meanPoly f (range (2*N+1)) (E u) := centered_eq _ _ _
  have small : ‖F s‖ ≤ B := by
    have e := bd _ (E_norm s)
    rwa [← ident,norm_mul,tone_norm,mul_one] at e
  have l := poly_variation (by omega : 0 < 2*N) f bp bd _ _ (E_norm s) (E_norm t)
  rw [← ident,← ident] at l
  have e (x : ℝ) : tone N x = (E x)^N := by
    unfold tone E;rw [← Complex.exp_nat_mul];push_cast;congr 1;ring
  have b : ‖tone N s - tone N t‖ ≤ (N:ℝ)*(2*|t-s|) := by
    rw [norm_sub_rev,e,e]
    exact (pow_lipschitz (E_norm t) (E_norm s) N).trans
      (mul_le_mul_of_nonneg_left (E_diff _ _ h) (by positivity))
  change ‖F t-F s‖ ≤ _
  conv_lhs => rw [← mul_one ‖F t - F s‖,← tone_norm N t,← norm_mul]
  rw [
      show (F t-F s)*tone N t = (F t*tone N t-F s*tone N s)+F s*(tone N s-tone N t) by ring]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul]
  apply le_trans (add_le_add (l.trans (mul_le_mul_of_nonneg_left (E_diff _ _ h) (by positivity)))
    (mul_le_mul small b (norm_nonneg _) bp))
  push_cast;exact le_of_eq (by ring)

#print axioms center_sign
end NewmanGeneral
