module

public import ArcGap

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

structure Block (τ : ℝ) where
  l : ℝ
  r : ℝ
  u : ℝ
  v : ℝ
  F : Signal
  ord : l < r
  up : 0 < u
  uu : u < 1
  vp : 0 < v
  vu : v < 1
  path : Path τ l r u v F

variable {τ : ℝ} {ι : Type}
def Block.width (t : Block τ) := t.r-t.l
def Block.coeff (t : Block τ) (m : ℕ) (k : ℤ) := moment t.l t.r (t.F m) k
def spare (T : ι → Block τ) (s : Finset ι) (a b : ℝ) :=
  b-a-∑ i ∈ s,(T i).width

structure Layout (T : ι → Block τ) (s : Finset ι) (a b : ℝ) : Prop where
  lt : a<b
  left : ∀ i ∈ s, a < (T i).l
  right : ∀ i ∈ s, (T i).r < b
  free : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (T i).r < (T j).l ∨ (T j).r < (T i).l

variable {T : ι → Block τ} {s : Finset ι} {a b : ℝ}

lemma Layout.cut [DecidableEq ι] (lay : Layout T s a b) (ne : s.Nonempty) :
    ∃ i ∈ s, Layout T (s.erase i) (T i).r b := by
  obtain ⟨i,hi,low⟩ := Finset.exists_min_image s (fun i => (T i).l) ne
  refine ⟨i,hi,lay.right i hi,?_,fun j hj => lay.right j (Finset.mem_erase.mp hj).2,
    fun j hj k hk => lay.free j (Finset.mem_erase.mp hj).2 k (Finset.mem_erase.mp hk).2⟩
  intro j hj
  obtain ⟨d,h⟩ := Finset.mem_erase.mp hj
  exact (lay.free _ hi _ h d.symm).resolve_right (not_lt.mpr ((low _ h).trans (T j).ord.le))

lemma spare_cut [DecidableEq ι] {i : ι} (hi : i ∈ s) :
    spare T s a b = ((T i).l-a)+spare T (s.erase i) (T i).r b := by
  unfold spare
  rw [← Finset.add_sum_erase _ _ hi,Block.width]
  ring

lemma Layout.positive (lay : Layout T s a b) : 0 < spare T s a b := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s;simp [spare,lay.lt]
    obtain ⟨i,hi,w⟩ := lay.cut ne
    rw [spare_cut hi]
    exact add_pos (sub_pos.mpr (lay.left _ hi)) (ih _ (Finset.erase_ssubset hi) w)

def cost (T : ι → Block τ) (s : Finset ι) (a b : ℝ) (U : Signal) (m : ℕ) (k : ℤ) :=
  Real.sqrt m * ‖moment a b (U m) k - ∑ i ∈ s,(T i).coeff m k‖

set_option maxHeartbeats 650000 in
theorem chain (tp : 0 < τ) (ts : τ ≤ 1/4) (lay : Layout T s a b)
    {u v p q : ℝ} (up : 0<u) (uu : u<1) (vp : 0<v) (vu : v<1)
    (pp : 0<p) (qu : q<1) (space : spare T s a b ≤ (q-p)*(3*τ))
    {L R : ℕ → ℂ} (left : ∀ m,Band τ (L m)) (right : ∀ m,Band τ (R m)) :
    ∃ U, Path τ a b u v U ∧ (∀ m,U m a=L m) ∧ (∀ m,U m b=R m) ∧
      ∀ᶠ m : ℕ in atTop, ∀ k : ℤ,
        cost T s a b U m k ≤ spare T s a b + toll τ p q ((k:ℝ)/m) := by
  classical
  induction s using Finset.strongInductionOn generalizing a u p L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      simp only [spare,Finset.sum_empty,sub_zero] at space
      have l := lay.lt
      have t : 0 < (q-p)*τ := by linarith
      obtain ⟨U,h,l,r,c⟩ := fill lay.lt tp ts up uu vp vu pp qu (by linarith) left right
      exact ⟨U,h,l,r,by simpa only [cost,spare,Finset.sum_empty,sub_zero,amount] using c⟩
    obtain ⟨i,hi,w⟩ := lay.cut ne
    let B := T i
    have d : 0 < B.l-a := sub_pos.mpr (lay.left i hi)
    have h := spare_cut (T:=T) (a:=a) (b:=b) hi
    let z := p+(B.l-a)/(3*τ)
    have paid : (z-p)*(3*τ)=B.l-a := by
      unfold z;rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
    have pz : p<z := lt_add_of_pos_right _ (by positivity)
    have rem : spare T (s.erase i) B.r b ≤ (q-z)*(3*τ) := by
      change spare T s a b = (B.l-a)+spare T (s.erase i) B.r b at h
      linarith
    have zq : z<q := by
      have pos := w.positive.trans_le rem
      exact sub_pos.mp (pos_of_mul_pos_left pos (by positivity))
    have endL (m) : Band τ (B.F m B.l) := B.path.size m _ left_mem_uIcc
    have endR (m) : Band τ (B.F m B.r) := B.path.size m _ right_mem_uIcc
    obtain ⟨W,hw,wl,wr,small⟩ := fill (lay.left i hi) tp ts up uu B.up B.uu pp (zq.trans qu)
      (by change B.l-a < _;linarith) left endL
    obtain ⟨V,hv,vl,vr,rest⟩ := ih _ (Finset.erase_ssubset hi) w B.vp B.vu (pp.trans pz) rem endR
    obtain ⟨X,hx,xl,xr,cx⟩ := hw.join B.path (lay.left i hi).le B.ord.le wr
    obtain ⟨U,hu,ul,ur,cu⟩ := hx.join hv (by linarith [B.ord]) w.lt.le
      (fun m => (xr m).trans (vl m).symm)
    refine ⟨U,hu,fun m => (ul m).trans ((xl m).trans (wl m)),fun m =>
      (ur m).trans (vr m),?_⟩
    filter_upwards [small,rest] with m e f
    intro k
    have eq : moment a b (U m) k - ∑ j ∈ s,(T j).coeff m k =
        moment a B.l (W m) k + (moment B.r b (V m) k - ∑ j ∈ s.erase i,(T j).coeff m k) := by
      rw [cu,cx,← Finset.add_sum_erase _ _ hi]; unfold Block.coeff B; ring
    rw [cost,eq,h]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _))
    rw [mul_add]
    apply le_trans (add_le_add (e k) (f k))
    linarith only [toll_separate pz.le zq.le ((k:ℝ)/m) τ]

#print axioms chain

end NewmanGeneral.Osc

