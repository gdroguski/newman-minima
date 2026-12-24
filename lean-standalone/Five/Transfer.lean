module

public import Five.Integer
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

noncomputable section
namespace Newman
open Filter Topology Complex Real
variable {ι : Type} [Fintype ι]

/-- Simultaneous approximation with distinct integer outputs. -/
theorem approximate (f : ι → ℝ) (hf : Function.Injective f) {δ : ℝ} (hd : 0 < δ) :
    ∃ (T : ℝ) (g : ι → ℤ), 1 ≤ T ∧ Function.Injective g ∧ ∀ i, |T*f i-g i| < δ := by
  have sep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → r < |f i - f j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have e : 0 < |f i - f j| := abs_pos.mpr (sub_ne_zero.mpr (hf.ne h))
    have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, r < |f i - f j| :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)
    exact ev.mono (fun _ hr _ => hr)
  have ep0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hsep⟩ := (ep0.and sep).exists
  have rp : 0 < r := hr
  let ε := min δ (r/2)
  have ep : 0 < ε := lt_min hd (by linarith)
  let x (n : ℕ) (i : ι) := Int.fract ((n:ℝ)*f i)
  have comp : IsCompact {y : ι → ℝ | ∀ i, y i ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨y,_,s,inc,lim⟩ := comp.tendsto_subseq (x:=x)
    (fun _ _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have close : ∀ᶠ k in atTop, ∀ i, |x (s k) i - y i| < ε/2 := by
    refine eventually_all.mpr fun i => ?_
    simpa only [Real.dist_eq,Function.comp_apply] using
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp lim i) _ (half_pos ep))
  obtain ⟨k, hk⟩ := eventually_atTop.mp close
  let T : ℝ := (s (k+1) : ℝ) - s k
  let g (i : ι) : ℤ := ⌊(s (k+1) : ℝ)*f i⌋ - ⌊(s k : ℝ)*f i⌋
  have t1 : 1 ≤ T := by
    change 1 ≤ (s (k+1) : ℝ) - s k
    rw [le_sub_iff_add_le]
    have he := inc (show k < k+1 by omega)
    exact_mod_cast (show 1 + s k ≤ s (k+1) by omega)
  have err (i : ι) : |T*f i-g i| < ε := by
    have e : T*f i-g i = (x (s (k+1)) i - y i) - (x (s k) i - y i) := by
      unfold T g x
      rw [Int.cast_sub,← Int.self_sub_fract,← Int.self_sub_fract]
      ring
    rw [e]
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith [hk k le_rfl i, hk (k+1) (by omega) i])
  refine ⟨T,g,t1,?_,fun i => (err i).trans_le (min_le_left _ _)⟩
  intro i j e
  by_contra h
  have e₁ := err i
  rw [e] at e₁
  have ee : |T*(f i - f j)| < r := by
    rw [show T*(f i-f j) = (T*f i-g j)-(T*f j-g j) by ring]
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith [err j,show ε ≤ r/2 from min_le_right _ _])
  rw [abs_mul,abs_of_pos (by linarith : 0 < T)] at ee
  nlinarith [hsep i j h, abs_nonneg (f i-f j)]

def level (f : ι → ℝ) (t : ℝ) : ℝ :=
  ‖∑ i, Complex.exp (I * (f i : ℂ) * t)‖

lemma level_wave (f : ι → ℝ) (t : ℝ) : level f (t*π) = ‖∑ i, wave (t*f i)‖ := by
  unfold level wave
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  congr 1;ring

private theorem bounded_phase {g : ι → ℤ} {B : ℝ}
    (h : ∃ t : ℝ, ‖∑ i, wave (t*g i)‖ ≤ B) :
    ∃ t : ℝ, |t| ≤ 2 ∧ ‖∑ i, wave (t*g i)‖ ≤ B := by
  obtain ⟨t,ht⟩ := h
  refine ⟨2 * Int.fract (t/2), ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (t/2),Int.fract_lt_one (t/2)]
  · have eq (i : ι) : wave (2 * Int.fract (t/2)*g i) = wave (t*g i) := by
      symm
      apply wave_eq_shift (⌊t/2⌋ * g i)
      push_cast
      linear_combination -2*(g i:ℝ)*Int.floor_add_fract (t/2)
    simpa only [eq] using ht

private lemma wave_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, |x-y| < δ → ‖wave x - wave y‖ < ε := by
  have hc : Continuous wave := by unfold wave; fun_prop
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε he
  refine ⟨δ,hd,fun x y h => ?_⟩
  have w := hδ (x:=x-y) (by simpa only [Real.dist_eq,sub_zero] using h)
  rw [dist_eq_norm,wave_zero] at w
  rw [show wave x-wave y = (wave (x-y)-1)*wave y by
    rw [sub_mul,one_mul,← wave_add,sub_add_cancel], norm_mul, wave_norm, mul_one]
  exact w

/-- A uniform upper bound for any fixed positive length transfers to real frequencies. -/
theorem transfer [Nonempty ι] {B : ℝ}
    (h : ∀ g : ι → ℤ, Function.Injective g → ∃ t : ℝ, ‖∑ i, wave (t*g i)‖ ≤ B)
    (f : ι → ℝ) (hf : Function.Injective f) :
    (⨅ t : ℝ, level f t) ≤ B := by
  apply le_of_forall_pos_lt_add
  intro ε he
  have cp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨δ,hd,hδ⟩ := wave_uniform (div_pos he cp)
  obtain ⟨T,g,_,hg,err⟩ := approximate f hf (half_pos hd)
  obtain ⟨t,ht,hb⟩ := bounded_phase (h g hg)
  have ne (i : ι) : ‖wave (t*T*f i) - wave (t*g i)‖ < ε/Fintype.card ι := by
    apply hδ
    rw [mul_assoc, ← mul_sub, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) (by linarith [err i])
  have d : ‖(∑ i, wave (t*T*f i)) - ∑ i, wave (t*g i)‖ < ε := by
    rw [← Finset.sum_sub_distrib]
    apply lt_of_le_of_lt (norm_sum_le _ _)
    have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun i _ => ne i)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ cp.ne'] using hlt
  have bd : BddBelow (Set.range (level f)) := by
    refine ⟨0,?_⟩; rintro _ ⟨x,rfl⟩; exact norm_nonneg _
  apply lt_of_le_of_lt (ciInf_le bd (t*T*π))
  rw [level_wave]
  linarith [norm_le_norm_sub_add (∑ i, wave (t*T*f i)) (∑ i, wave (t*g i))]

lemma distinct5 {α : Type} {g : Fin 5 → α} (hg : Function.Injective g) :
    Separate (g 0) (g 1) (g 2) (g 3) (g 4) := by
  unfold Separate
  repeat' first | constructor | exact hg.ne (by decide)

theorem real_five (f : Fin 5 → ℝ) (hf : Function.Injective f) :
    (⨅ t : ℝ, ‖∑ j, Complex.exp (I * (f j : ℂ) * t)‖) ≤ 1 := by
  apply transfer _ f hf
  intro g hg
  simpa only [Fin.sum_univ_five] using integer_bound (distinct5 hg)

#print axioms approximate
#print axioms transfer
#print axioms real_five
end Newman
