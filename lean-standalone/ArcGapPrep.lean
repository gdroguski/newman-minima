module

public import ArcConnector

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {l r u v τ x y : ℝ} {F : Signal}

lemma little_sides (lr : l<r) (ux : u ≠ x) (yv : y ≠ v) :
    ∃ d : ℝ, 0<d ∧ l+d<r-d ∧
       64*Real.sqrt |((l+d)-l)/(x-u)| ≤ (r-l)/4 ∧
       64*Real.sqrt |(r-(r-d))/(v-y)| ≤ (r-l)/4 := by
  have a : Continuous (fun d : ℝ => 64*Real.sqrt |((l+d)-l)/(x-u)|) := by
    have := sub_ne_zero.mpr ux.symm;fun_prop
  have b : Continuous (fun d : ℝ => 64*Real.sqrt |(r-(r-d))/(v-y)|) := by
    have := sub_ne_zero.mpr yv.symm;fun_prop
  have p := show 0 < (r-l)/4 by linarith
  have s := (a.tendsto 0).eventually_lt_const (u:=(r-l)/4) (by simp;linarith)
  have t := (b.tendsto 0).eventually_lt_const (u:=(r-l)/4) (by simp;linarith)
  obtain ⟨d,h,q,i,j⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0,0 < z from self_mem_nhdsWithin).and
    (((eventually_lt_nhds p).and (s.and t)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,h,by linarith,i.le,j.le⟩

def toll (τ lo hi t : ℝ) : ℝ := if t ∈ Ioo lo hi then 128*Real.sqrt τ else 0
lemma toll_nn (τ lo hi t : ℝ) : 0 ≤ toll τ lo hi t := by unfold toll;split <;> positivity

lemma toll_separate {z p q : ℝ} (pz : p ≤ z) (zq : z ≤ q) (t τ : ℝ) :
    toll τ p z t + toll τ z q t ≤ toll τ p q t := by
  unfold toll
  simp only [Set.mem_Ioo]
  have := Real.sqrt_nonneg τ
  split_ifs <;> grind

lemma middle_cost {p q : ℝ} (lr : l < r) (_tp : 0 < τ)
    (px : p < x) (xy : x < y) (yq : y < q) (size : (r-l)/(y-x) ≤ 4*τ)
    (cost : restricted l r x y F) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℤ,
      amount l r F m k ≤ ε + toll τ p q ((k:ℝ)/m) := by
  let d := min (x-p) (q-y)
  have dp : 0 < d := lt_min (sub_pos.mpr px) (sub_pos.mpr yq)
  have tend : Tendsto (fun m : ℕ => 32/(d*Real.sqrt m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop dp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [tend.eventually_lt_const ep,eventually_gt_atTop 0] with m small mp
  intro k
  unfold toll;split_ifs with h
  · apply (cost m mp k).1.trans
    rw [abs_of_pos (div_pos (sub_pos.mpr lr) (sub_pos.mpr xy))]
    have b := Real.sqrt_le_sqrt size
    rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)] ] at b
    linarith
  rw [add_zero]
  apply le_trans _ small.le
  apply (cost m mp k).2 d dp
  rw [uIcc_of_le xy.le]
  intro t ht
  change ¬ (p < (k:ℝ)/m ∧ (k:ℝ)/m < q) at h
  by_cases e : p < (k:ℝ)/m
  · apply le_trans (min_le_right _ _) (le_trans _ (neg_le_abs _))
    linarith [ht.2,not_lt.mp (fun h' => h ⟨e,h'⟩)]
  apply le_trans (min_le_left _ _) (le_trans _ (le_abs_self _))
  linarith [ht.1]

#print axioms middle_cost

end NewmanGeneral.Osc

