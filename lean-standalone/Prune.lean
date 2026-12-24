module

public import RowMoments

@[expose] public section
open scoped BigOperators
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped Classical
variable {B D I J : Type} [Fintype B] [Fintype D] [Nonempty D]
  [Fintype I] [Fintype J] {P : ℕ} [NeZero P] {a : J → I → ℤ}

def stays (C : Chart P a) (p : Paint J (ZMod P) B D) (b : J → ℝ)
    (w : B → D) (x : ZMod P × ZMod P) :=
  (∀ i,p.hit w i (coords C i x)) ∧ ∀ i, load C p i w (coords C i x) ≤ b i

def penalty (f b : J → ℝ) :=
  overhead J + ∑ i,errCoeff i f / (b i-center f i)^2

lemma discard (q : J → Prop) (L f b : J → ℝ)
    (room : ∀ i,center f i < b i) :
    (∏ i, bit (q i)) - (∑ i, (L i-center f i)^2 / (b i-center f i)^2) ≤
      bit ((∀ i,q i) ∧ ∀ i,L i ≤ b i) := by
  have nn (i : J) : 0 ≤ (L i-center f i)^2 / (b i-center f i)^2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [prod01]
  by_cases ok : ∀ i, L i ≤ b i
  · rw [and_iff_left ok]
    exact sub_le_self _ (sum_nonneg fun i _ => nn i)
  push Not at ok
  obtain ⟨i,hi⟩ := ok
  have cost : 1 ≤ (L i-center f i)^2/(b i-center f i)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr (room i))), one_mul]
    exact pow_le_pow_left₀ (sub_pos.mpr (room i)).le (sub_le_sub hi.le le_rfl) 2
  have full := cost.trans (single_le_sum (s:=univ)
    (f:=fun i => (L i-center f i)^2/(b i-center f i)^2) (fun i _ => nn i) (mem_univ i))
  exact le_trans (sub_nonpos.mpr ((b1 _).trans full)) (b0 _)


theorem survive {f : J → ℝ} {η : ℝ} {p : Paint J (ZMod P) B D}
    (sp : Sparse p f η) (ep : 0 ≤ η) (fp : ∀ i, 0 < f i) (fu : ∀ i,f i ≤ 1)
    (C : Chart P a) (b : J → ℝ) (room : ∀ i,center f i < b i) :
    (∏ i,f i) - penalty f b * η ≤ 𝔼 w, 𝔼 x, bit (stays C p b w x) := by
  have lo : (∏ i,f i) - overhead J*η ≤
      𝔼 w, 𝔼 x, ∏ i, bit (p.hit w i (coords C i x)) := by
    linarith only [(abs_le.mp (controlled sp ep fp fu (fun i => i) (coords_uniform C))).1]
  let cost (i : J) (w : B → D) (x : ZMod P × ZMod P) :=
    (load C p i w (coords C i x)-center f i)^2 / (b i-center f i)^2
  have hi (i : J) : (𝔼 w, 𝔼 x, cost i w x) ≤ errCoeff i f/(b i-center f i)^2 * η := by
    unfold cost
    simp only [div_eq_mul_inv,← expect_mul]
    have eq (w : B → D) := (coords_uniform C).one i
        (fun s => (load C p i w s-center f i)^2)
    simp_rw [eq]
    have m := mul_le_mul_of_nonneg_right (concentration sp ep fp fu C i)
      (by positivity : 0 ≤ ((b i-center f i)^2)⁻¹)
    linarith only [m]
  have budget := sum_le_sum (s:=univ) (fun i _ => hi i)
  apply le_trans _ (expect_le_expect (s:=univ) (fun w _ =>
    expect_le_expect (s:=univ) (fun x _ => discard (fun i => p.hit w i (coords C i x)) (fun i => load C p i w (coords C i x)) f b room)))
  simp only [expect_sub_distrib, avg_sum]
  unfold penalty
  rw [add_mul,sum_mul]
  unfold cost at budget
  linarith only [lo,budget]

#print axioms survive
end NewmanGeneral.FiniteWave
