module

public import Growth

@[expose] public section

/-! Deterministic simultaneous rounding via conditional exponential potentials. -/
noncomputable section
namespace NewmanGeneral
open Finset Real
variable {J : Type} [Fintype J]

private lemma mgf {p s x : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (ss : |s| ≤ 1)
    (xx : |x| ≤ 1) :
    (1-p)*Real.exp (s*((0-p)*x)) + p*Real.exp (s*((1-p)*x)) ≤
      Real.exp (s^2*(p*(1-p))) := by
  have sm : |s*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ss xx (abs_nonneg _) one_pos.le).trans (by norm_num)
  have bd (y : ℝ) (hy : |y| ≤ 1) : Real.exp (s*(y*x)) ≤ 1+s*(y*x)+(s*(y*x))^2 := by
    have e : |s*(y*x)| ≤ 1 := by
      rw [show s*(y*x) = y*(s*x) by ring,abs_mul]
      exact (mul_le_mul hy sm (abs_nonneg _) one_pos.le).trans (by norm_num)
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le e)).2]
  have x2 : x^2 ≤ 1 := by obtain ⟨_,_⟩ := abs_le.mp xx; nlinarith
  have v : 0 ≤ s^2*(p*(1-p)) := mul_nonneg (sq_nonneg _) (mul_nonneg p0 (by linarith))
  apply le_trans _ (Real.add_one_le_exp _)
  have h0 := mul_le_mul_of_nonneg_left (bd (0-p) (by rw [abs_le];constructor <;> linarith))
    (sub_nonneg.mpr p1)
  have h1 := mul_le_mul_of_nonneg_left (bd (1-p) (by rw [abs_le];constructor <;> linarith)) p0
  linarith only [h0,h1,mul_le_mul_of_nonneg_left x2 v]

private def pot (s : ℝ) (u : J → ℝ) := ∑ j, Real.exp (s*u j)

private lemma pick {p s : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (ss : |s| ≤ 1)
    (u g : J → ℝ) (gg : ∀ j, |g j| ≤ 1) :
    ∃ b : ℝ, (b=0 ∨ b=1) ∧
      pot s (fun j => u j + (b-p)*g j) ≤ Real.exp (s^2*(p*(1-p)))*pot s u := by
  let f (b : ℝ) := pot s (fun j => u j + (b-p)*g j)
  let t := Real.exp (s^2*(p*(1-p)))*pot s u
  have avg : (1-p)*f 0+p*f 1 ≤ t := by
    unfold f t pot
    rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    apply sum_le_sum;intro j _
    rw [mul_add s (u j),mul_add s (u j),Real.exp_add,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right (mgf p0 p1 ss (gg j)) (Real.exp_pos (s*u j)).le]
  rcases le_total (f 0) (f 1) with e|e
  · exact ⟨0,Or.inl rfl,show f 0 ≤ t by linarith [mul_le_mul_of_nonneg_left e p0]⟩
  · exact ⟨1,Or.inr rfl,show f 1 ≤ t by linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr p1)]⟩

def variance (p : ℕ → ℝ) (U : Support) := ∑ i ∈ U, p i*(1-p i)

private lemma potential_bound (p : ℕ → ℝ) (g : ℕ → J → ℝ) (U : Support)
    (hp : ∀ i ∈ U, 0 ≤ p i ∧ p i ≤ 1) (hg : ∀ i ∈ U, ∀ j, |g i j| ≤ 1)
    {s : ℝ} (ss : |s| ≤ 1) (u : J → ℝ) :
    ∃ S ⊆ U, pot s (fun j => u j + (∑ i ∈ S, g i j) - ∑ i ∈ U, p i*g i j) ≤
      Real.exp (s^2*variance p U)*pot s u := by
  induction U using Finset.induction_on generalizing u with
  | empty => exact ⟨∅,by simp,by simp [variance]⟩
  | @insert i T hi ih =>
    rw [forall_mem_insert] at hp hg
    obtain ⟨b,eb,v⟩ := pick hp.1.1 hp.1.2 ss u (g i) hg.1
    obtain ⟨S,st,bs⟩ := ih hp.2 hg.2 (fun j => u j + (b-p i)*g i j)
    obtain ⟨R,sub,e⟩ : ∃ R ⊆ insert i T, ∀ j, (∑ l ∈ R,g l j) = b*g i j + ∑ l ∈ S, g l j := by
      rcases eb with rfl|rfl
      · exact ⟨S,st.trans (subset_insert _ _),by simp⟩
      · exact ⟨insert i S,insert_subset_insert i st,fun j => by
          rw [sum_insert (show i ∉ S from fun e => hi (st e)),one_mul]⟩
    refine ⟨R,sub,?_⟩
    have eq : (fun j => u j + (∑ l ∈ R,g l j) - ∑ l ∈ insert i T,p l*g l j) =
        (fun j => (u j+(b-p i)*g i j)+(∑ l ∈ S,g l j)-∑ l ∈ T,p l*g l j) := by
      funext j
      rw [e,sum_insert hi];ring
    rw [eq]
    apply bs.trans
    have ev : variance p (insert i T) = variance p T + p i*(1-p i) := by
      rw [variance,sum_insert hi,add_comm];rfl
    rw [ev,mul_add,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left v (Real.exp_pos _).le

theorem finite_round (p : ℕ → ℝ) (g : ℕ → J → ℝ) (U : Support)
    (hp : ∀ i ∈ U, 0 ≤ p i ∧ p i ≤ 1) (hg : ∀ i ∈ U, ∀ j, |g i j| ≤ 1)
    {s E₀ : ℝ} (sp : 0 < s) (ss : s ≤ 1)
    (cost : Real.exp (s^2*variance p U)*Fintype.card J < Real.exp (s*E₀)) :
    ∃ S ⊆ U, ∀ j, (∑ i ∈ S, g i j) - ∑ i ∈ U, p i*g i j < E₀ := by
  obtain ⟨S,sub,h⟩ := potential_bound p g U hp hg (by rwa [abs_of_pos sp] : |s| ≤ 1) (fun _ => 0)
  simp only [zero_add] at h
  have e : pot s (fun _ : J => 0) = Fintype.card J := by simp [pot]
  rw [e] at h
  refine ⟨S,sub,fun j => ?_⟩
  apply lt_of_mul_lt_mul_left _ sp.le
  apply Real.exp_lt_exp.mp
  apply lt_of_le_of_lt _ (h.trans_lt cost)
  exact Finset.single_le_sum (f:=fun i => Real.exp (s*((∑ l ∈ S,g l i)-∑ l ∈ U,p l*g l i)))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)

#print axioms finite_round

def meanPoly (p : ℕ → ℝ) (U : Support) (z : ℂ) := ∑ i ∈ U, (p i:ℂ)*z^i

private def observable (x : J → ℂ) (i : ℕ) (u : J × Bool × Bool) :=
  let v := if u.2.1 then (x u.1 ^ i).re else (x u.1 ^ i).im
  if u.2.2 then v else -v

lemma complex_round (p : ℕ → ℝ) (U : Support) (x : J → ℂ)
    (hp : ∀ i ∈ U, 0 ≤ p i ∧ p i ≤ 1) (hx : ∀ j, ‖x j‖ = 1)
    {s E₀ : ℝ} (sp : 0 < s) (ss : s ≤ 1)
    (cost : Real.exp (s^2*variance p U)*(4*Fintype.card J) < Real.exp (s*E₀)) :
    ∃ S ⊆ U, ∀ j, |(poly S (x j)-meanPoly p U (x j)).re| < E₀ ∧
                    |(poly S (x j)-meanPoly p U (x j)).im| < E₀ := by
  have bound (i : ℕ) (_ : i ∈ U) (t : J × Bool × Bool) : |observable x i t| ≤ 1 := by
    rcases t with ⟨j,b,c⟩
    have e : ‖x j^i‖ = 1 := by rw [norm_pow,hx,one_pow]
    have r := (Complex.abs_re_le_norm _).trans e.le
    have l := (Complex.abs_im_le_norm _).trans e.le
    cases b <;> cases c <;> simp only [observable,Bool.false_eq_true,ite_false,ite_true,abs_neg]
    all_goals assumption
  have ch : (↑(Fintype.card (J × Bool × Bool)):ℝ) = 4*Fintype.card J := by
    simp [Fintype.card_prod]; ring
  obtain ⟨S,sub,h⟩ := finite_round p (observable x) U hp bound sp ss (by rw [ch];exact cost)
  refine ⟨S,sub,fun j => ?_⟩
  have r := h (j,true,true)
  have r' := h (j,true,false)
  have m := h (j,false,true)
  have m' := h (j,false,false)
  simp only [observable,ite_true,ite_false,Bool.false_eq_true, mul_neg,sum_neg_distrib] at r r' m m'
  simp only [poly,meanPoly,Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    add_zero,abs_lt]
  constructor <;> constructor <;> linarith

private lemma repair_mono {A B : Support} (h : A ⊆ B) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖poly B z-poly A z‖ ≤ (B.card:ℝ)-A.card := by
  have e : poly B z - poly A z = poly (B \ A) z := by
    exact sub_eq_of_eq_add (by rw [add_comm]; exact (sum_sdiff h).symm.trans (add_comm _ _))
  rw [e]
  have bd := poly_bound (B \ A) hz
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)] at bd
  exact bd

lemma repair {U S : Support} {n : ℕ} (h : S ⊆ U) (hn : n ≤ U.card) :
    ∃ R ⊆ U, R.card = n ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖poly S z - poly R z‖ ≤ |(S.card:ℝ) - n| := by
  rcases le_total n S.card with e|e
  · obtain ⟨R,sub,c⟩ := exists_subset_card_eq e
    refine ⟨R,sub.trans h,c,fun z hz => ?_⟩
    have := repair_mono sub hz
    rw [c] at this
    exact this.trans (le_abs_self _)
  · obtain ⟨R,sub,rs,c⟩ := exists_subsuperset_card_eq h e hn
    refine ⟨R,rs,c,fun z hz => ?_⟩
    have := repair_mono sub hz
    rw [c] at this
    rw [norm_sub_rev,abs_sub_comm]
    exact this.trans (le_abs_self _)

theorem exact_length_round (p : ℕ → ℝ) (U : Support) (x : J → ℂ)
    (hp : ∀ i ∈ U, 0 ≤ p i ∧ p i ≤ 1) (hx : ∀ j, ‖x j‖ = 1)
    (j₀ : J) (e : x j₀ = 1) {n : ℕ} (hn : n ≤ U.card) (size : ∑ i ∈ U,p i = (n:ℝ))
    {s E₀ : ℝ} (sp : 0 < s) (ss : s ≤ 1)
    (cost : Real.exp (s^2*variance p U)*(4*Fintype.card J) < Real.exp (s*E₀)) :
    ∃ R ⊆ U, R.card = n ∧ ∀ j, ‖meanPoly p U (x j)‖ - 3*E₀ ≤ ‖poly R (x j)‖ := by
  obtain ⟨S,sub,h⟩ := complex_round p U x hp hx sp ss cost
  have k := (h j₀).1
  rw [e] at k
  simp only [poly,meanPoly,one_pow,mul_one,sum_const,nsmul_eq_mul,← Complex.ofReal_sum,
    size,Complex.sub_re,Complex.ofReal_re,Complex.natCast_re] at k
  obtain ⟨R,r,c,b⟩ := repair sub hn
  refine ⟨R,r,c,fun j => ?_⟩
  have val := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h j).1.le (h j).2.le)
  have l := norm_sub_norm_le (meanPoly p U (x j)) (poly S (x j))
  rw [norm_sub_rev] at l
  linarith only [l,val,k,b _ (hx j),norm_sub_norm_le (poly S (x j)) (poly R (x j))]

#print axioms exact_length_round
end NewmanGeneral
