module

public import CoefficientEnergy

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Filter Real Topology

theorem wave_bias (color : ColorLaw) {q : ℕ} (qp : 0 < q)
    (wave : Wave q) {c : ℝ} (cp : 0 < c)
    (cu : 2*c^2*q < 2*(q:ℝ)-1) : Bias q c := by
  let b := Real.sqrt (2*(q:ℝ)-1)
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast qp
  have bp : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have bq : b^2 = 2*(q:ℝ)-1 := Real.sq_sqrt (by linarith)
  let t := c*Real.sqrt (2*(q:ℝ))
  have tp : 0 < t := by unfold t;positivity
  have lt : t < b := by
    have e : t^2 = c^2*(2*q) := by unfold t;rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith
  let ε := (b-t)/4
  have ep : 0 < ε := by unfold ε;linarith
  obtain ⟨δ,dp,rr⟩ := round_interval color qp ep
  let d := min ε (δ/(4*b))
  have pd : 0 < d := lt_min ep (by positivity)
  have dl : d ≤ ε := min_le_left _ _
  have db : d ≤ b := by unfold ε at dl;linarith
  have de : 4*b*d ≤ δ := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have grow : Tendsto (fun m : ℕ => δ*Real.sqrt m) atTop atTop :=
    Tendsto.const_mul_atTop dp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun i => i) (fun i => by omega) tendsto_id
  refine ⟨2*(b+1+ε),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,odd.eventually rr,odd.eventually (wave d pd),
    odd.eventually (grow.eventually (eventually_ge_atTop (2*(2*q-2)*(b+1))))] with N hn rs instance_ large
  let m := 2*N+1
  obtain ⟨f,fe,fb⟩ := instance_
  have fm : ∀ z : ℂ, ‖z‖=1 → (b-d)*Real.sqrt m ≤ ‖meanPoly f (range m) z‖ ∧
        ‖meanPoly f (range m) z‖ ≤ (b+1)*Real.sqrt m := fb
  have sum := energy_defect (m:=m) (by unfold m;omega) qp bp bq pd db de large f fm
  obtain ⟨g,sg,bd⟩ := rs f fe sum
  refine ⟨g,fun i hi => sg i (mem_range.mpr (by omega)),?_⟩
  intro z hz
  have diff : ‖meanPoly g (range m) z-meanPoly f (range m) z‖ ≤ ε*Real.sqrt m := bd _ hz
  obtain ⟨fl,fu⟩ := fm z hz
  constructor
  · have a : 2*c*Real.sqrt ((q:ℝ)*N) ≤ t*Real.sqrt m := by
      have l : (0:ℝ) ≤ N := by positivity
      have e : (2*c*Real.sqrt ((q:ℝ)*N))^2 ≤ (t*Real.sqrt m)^2 := by
        unfold t
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,
          Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        unfold m;push_cast
        nlinarith [mul_nonneg (sq_nonneg c) (by positivity : 0 ≤ (q:ℝ))]
      exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) e
    have loss := norm_sub_norm_le (meanPoly f (range m) z) (meanPoly g (range m) z)
    rw [norm_sub_rev] at loss
    have eq : t ≤ b-d-ε := by unfold ε at *;linarith
    change _ ≤ ‖meanPoly g (range m) z‖
    linarith only [a,loss,diff,fl,mul_le_mul_of_nonneg_right eq (Real.sqrt_nonneg (m:ℝ))]
  · have l : Real.sqrt m ≤ 2*Real.sqrt N := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      unfold m;push_cast
      linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
    change ‖meanPoly g (range m) z‖ ≤ _
    linarith only [diff,fu,norm_sub_norm_le (meanPoly g (range m) z) (meanPoly f (range m) z),
      mul_le_mul_of_nonneg_left l (show 0 ≤ b+1+ε by positivity)]

def ratio (n : ℕ) := mu n / Real.sqrt n

lemma ratio_ceiling (n : ℕ) (hn : 5 ≤ n) : ratio n ≤ 1 := by
  have p : 0 < n := by omega
  have e := optimum_ceiling hn (mu_spec n)
  rw [ratio,div_le_iff₀ (by positivity),one_mul]
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem ratio_from_blocks {q : ℕ} (qp : 0 < q) {c x : ℝ} (cp : 0 < c) (cu : c ≤ 1)
    (bias : Bias q c) (xc : x < c) : ∀ᶠ n : ℕ in atTop, x < ratio n := by
  filter_upwards [eventually_gt_atTop 0,near_bias qp cp cu bias
    (show (x+c)/2 < c by linarith)] with n np h
  have s : 0 < Real.sqrt n := by positivity
  exact (lt_div_iff₀ s).mpr (lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) s) h)

def SparseWaves : Prop := ∀ Q : ℕ, ∃ q : ℕ, Q < q ∧ Wave q

theorem ratio_of_waves (color : ColorLaw) (waves : SparseWaves) :
    Tendsto ratio atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    let c := (max 0 x+1)/2
    have ml : max 0 x < 1 := max_lt zero_lt_one hx
    have cp : 0 < c := by unfold c;linarith [le_max_left (0:ℝ) x]
    have cu : c < 1 := by unfold c;linarith
    have xc : x < c := by unfold c;linarith [le_max_right (0:ℝ) x]
    have hp : 0 < 2*(1-c^2) := by nlinarith
    obtain ⟨Q,hQ⟩ := exists_nat_gt (1/(2*(1-c^2)))
    obtain ⟨q,hq,w⟩ := waves Q
    have qp : 0 < q := by omega
    have h' : 1/(2*(1-c^2)) < q := hQ.trans (by exact_mod_cast hq)
    have h : 2*c^2*q < 2*(q:ℝ)-1 := by rw [div_lt_iff₀ hp] at h';linarith
    exact ratio_from_blocks qp cp cu.le (wave_bias color qp w cp h) xc
  · intro x hx
    filter_upwards [eventually_ge_atTop 5] with n hn
    exact (ratio_ceiling n hn).trans_lt hx

#print axioms wave_bias
#print axioms ratio_of_waves
end NewmanGeneral
