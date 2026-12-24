module

public import Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Complex Real

lemma chord (t : ℝ) (h : |t| ≤ π) : |t|/2 ≤ ‖E t - 1‖ := by
  have p := Real.pi_pos
  have a := Real.mul_le_sin (x:=|t|/2) (by positivity) (by linarith)
  have b : |t| / 4 ≤ Real.sin (|t|/2) := by
    have e : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ p]; linarith [Real.pi_lt_four]
    nlinarith [mul_le_mul_of_nonneg_right e (abs_nonneg t)]
  have eq : ‖E t - 1‖^2 = (2 * Real.sin (|t|/2))^2 := by
    rw [← normSq_eq_norm_sq,normSq_sub,normSq_eq_norm_sq,E_norm,normSq_one]
    rw [map_one,mul_one,E,exp_ofReal_mul_I_re]
    have c := Real.cos_two_mul (|t|/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_abs] at c
    nlinarith [Real.sin_sq_add_cos_sq (|t|/2)]
  nlinarith [abs_nonneg t,norm_nonneg (E t-1)]

private lemma step_bound {x : ℝ} (h : 1 ≤ x) :
    16/x^2 + 32/(x+1) ≤ 32/x := by
  have p : 0 < x := by linarith
  field_simp
  linarith

private lemma half_tail (S : Finset ℕ) (f : ℕ → ℝ)
    (sep : ∀ i j : ℕ, i ≠ j → 1 ≤ |f i - f j|) (d : ℝ) (dp : 1 ≤ d)
    (bd : ∀ i ∈ S, d ≤ f i) : (∑ i ∈ S, 16/(f i)^2) ≤ 32/d := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S; rw [sum_empty]; have : 0 < d := by linarith
      positivity
    obtain ⟨j,hj,mj⟩ := S.exists_min_image f h
    have jd := bd j hj
    have e : ∀ i ∈ S.erase j, f j + 1 ≤ f i := by
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have z := sep i j ne
      rw [abs_of_nonneg (sub_nonneg.mpr (mj i mem))] at z
      linarith
    have u := ih _ (erase_ssubset hj) (f j+1) (by linarith) e
    rw [← add_sum_erase _ _ hj]
    exact (add_le_add_right u _).trans ((step_bound (dp.trans jd)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) jd))

lemma both_tail (S : Finset ℕ) (f : ℕ → ℝ)
    (sep : ∀ i j : ℕ, i ≠ j → 1 ≤ |f i - f j|) (d : ℝ) (dp : 1 ≤ d)
    (bd : ∀ i ∈ S, d ≤ |f i|) : (∑ i ∈ S, 16/(f i)^2) ≤ 64/d := by
  let T := S.filter fun i => 0 ≤ f i
  let U := S.filter fun i => ¬0 ≤ f i
  have e := half_tail T f sep d dp (by
    intro i hi
    have h := mem_filter.mp hi
    simpa only [abs_of_nonneg h.2] using bd _ h.1)
  have g : ∀ i j : ℕ, i ≠ j → 1 ≤ |(-f i)-(-f j)| := by
    intro i j ij
    rw [neg_sub_neg,abs_sub_comm];exact sep i j ij
  have u := half_tail U (fun i => -f i) g d dp (by
    intro i hi
    have h := mem_filter.mp hi
    simpa only [abs_of_neg (not_le.mp h.2)] using bd _ h.1)
  simp only [neg_sq] at u
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 ≤ f i)]
  exact (add_le_add e u).trans (by rw [← add_div];norm_num)

lemma separated {M : ℕ} (hm : 0 < M) (t : ℝ) (i j : ℕ) (ne : i ≠ j) :
    1 ≤ |(M:ℝ)*(t - angle M 0 i) - M*(t - angle M 0 j)| := by
  have mp : (0:ℝ) < M := by positivity
  rw [show (M:ℝ)*(t - angle M 0 i) - M*(t-angle M 0 j) =
       ((j:ℝ)-i)*(2*π) by unfold angle;field_simp;ring,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  have ht : (1:ℝ) ≤ |(j:ℝ)-i| := by
    rcases lt_or_gt_of_ne ne with l|l
    · have h : (i:ℝ)+1 ≤ j := by exact_mod_cast l
      linarith [le_abs_self ((j:ℝ)-i)]
    · have h : (j:ℝ)+1 ≤ i := by exact_mod_cast l
      linarith [neg_le_abs ((j:ℝ)-i)]
  nlinarith [Real.pi_gt_three]

private lemma tail_term {M : ℕ} (hm : 0 < M) {r x : ℝ}
    (c : |x|/2 ≤ ‖E r - 1‖) (nx : 0 < |x|) :
    mass M r ≤ 16 / ((M:ℝ)*x)^2 := by
  have q : 0 < x^2 := sq_pos_of_ne_zero (abs_pos.mp nx)
  have l := pow_le_pow_left₀ (by positivity) c 2
  rw [div_pow,sq_abs] at l
  have g := mul_le_mul_of_nonneg_left l (mass_nonneg M r)
  have b := g.trans (mass_tail_point r)
  have mp : (0:ℝ) < M := by positivity
  rw [mul_pow,le_div_iff₀ (by positivity)]
  field_simp at b
  linarith

lemma tail {M : ℕ} (hm : 0 < M) (S : Finset ℕ) (t d : ℝ) (md : 1 ≤ (M:ℝ)*d)
    (dist : ∀ j ∈ S, -(2*π)+d ≤ t-angle M 0 j ∧ t-angle M 0 j ≤ π ∧ d ≤ |t-angle M 0 j|) :
    ∑ j ∈ S, mass M (t-angle M 0 j) ≤ 128/((M:ℝ)*d) := by
  have mp : (0:ℝ) < M := by positivity
  have dp : 0 < d := by nlinarith
  let f (s : ℝ) (j : ℕ) := (M:ℝ)*(s-angle M 0 j)
  have b (s : ℝ) (h : ∀ j ∈ S, d ≤ |s-angle M 0 j|) :
      ∑ j ∈ S, 16/(f s j)^2 ≤ 64/((M:ℝ)*d) := by
    apply both_tail S _ (separated hm s) _ md
    intro j hj
    rw [abs_mul,abs_of_pos mp]
    exact mul_le_mul_of_nonneg_left (h _ hj) mp.le
  have b₁ := b t (fun j hj => (dist j hj).2.2)
  have b₂ := b (t+2*π) (fun j hj => by
    linarith [(dist j hj).1,le_abs_self (t+2*π-angle M 0 j)])
  apply le_trans _ ((add_le_add b₁ b₂).trans (by rw [← add_div];norm_num))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  obtain ⟨lo,hi,ab⟩ := dist j hj
  by_cases e : -π ≤ t - angle M 0 j
  · exact (tail_term hm (chord _ (abs_le.mpr ⟨e,hi⟩)) (dp.trans_le ab)).trans
      (le_add_of_nonneg_right (by positivity))
  · have c := chord (t+2*π-angle M 0 j) (by rw [abs_le];constructor <;> linarith [Real.pi_pos])
    have pe : E (t+2*π-angle M 0 j) = E (t-angle M 0 j) := by
      rw [show t+2*π-angle M 0 j=t-angle M 0 j+(π+π) by ring,E_add,E_add,E_pi];ring
    rw [pe] at c
    exact (tail_term hm c (abs_pos.mpr (by linarith))).trans (le_add_of_nonneg_left (by positivity))


def posWing (M b : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range b, mass M (t-angle M 0 j)
def wing (M b : ℕ) (t : ℝ) : ℝ := posWing M b t - posWing M b (-t)
def cut (M b : ℕ) := angle M 0 b

variable {M b : ℕ} {d t : ℝ}

lemma theta_mono (hm : 0 < M) : Monotone (angle M 0) := by
  intro i j ij
  simp only [angle]
  gcongr

lemma wing_bounds (hm : 0 < M) (hb : b ≤ M) (md : 1 ≤ (M:ℝ)*d)
    (low : d ≤ t) (high : t ≤ π) (small : cut M b + d ≤ π) :
    let e := 128 / ((M:ℝ)*d)
    (-e ≤ wing M b t) ∧ (t ≤ cut M b - d → 1 - 2*e ≤ wing M b t) ∧
    (cut M b + d ≤ t → |wing M b t| ≤ e) := by
  have mp : (0:ℝ) < M := by positivity
  have dp : 0 < d := by nlinarith
  have an (j : ℕ) : 0 ≤ angle M 0 j := by unfold angle;positivity
  have al (j : ℕ) (hj : j ∈ range b) : angle M 0 j ≤ cut M b :=
    theta_mono hm (mem_range.mp hj).le
  have neg : posWing M b (-t) ≤ 128/((M:ℝ)*d) := by
    apply tail hm _ _ _ md
    intro j hj
    have := al j hj
    exact ⟨by linarith, by linarith [an j], by linarith [neg_le_abs (-t-angle M 0 j),an j]⟩
  have nn (x : ℝ) : 0 ≤ posWing M b x := sum_nonneg (fun _ _ => mass_nonneg _ _)
  dsimp only [wing]
  refine ⟨by linarith [nn t],?_,?_⟩
  · intro l
    have rem := tail hm (Ico b M) t d md (by
      intro j hj
      have u : angle M 0 j ≤ 2*π := by
        have h := theta_mono hm (mem_Ico.mp hj).2.le
        simpa [angle,mul_div_cancel₀ _ mp.ne'] using h
      have z : cut M b ≤ angle M 0 j := theta_mono hm (mem_Ico.mp hj).1
      exact ⟨by linarith, by linarith [an j], by linarith [neg_le_abs (t-angle M 0 j)]⟩)
    have all : posWing M b t + (∑ j ∈ Ico b M,mass M (t-angle M 0 j)) = 1 :=
      (sum_range_add_sum_Ico _ hb).trans (mass_partition hm t)
    linarith
  · intro l
    have pos : posWing M b t ≤ 128/((M:ℝ)*d) := by
      apply tail hm _ _ _ md
      intro j hj
      have := al j hj
      exact ⟨by linarith [Real.pi_pos],by linarith [an j],by linarith [le_abs_self (t-angle M 0 j)]⟩
    rw [abs_le]
    constructor <;> linarith [nn t,nn (-t)]

#print axioms tail
#print axioms wing_bounds
end NewmanGeneral
