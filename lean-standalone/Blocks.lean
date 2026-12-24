module

public import General

@[expose] public section

/-! A mixed-radix construction. Auxiliary polynomials need only be
small relative to a shorter product. No bound on their degree is assumed. -/
noncomputable section
namespace NewmanGeneral
open Finset
abbrev Support := Finset ℕ
def poly (S : Support) (z : ℂ) : ℂ := ∑ i ∈ S, z^i
def Lower (S : Support) (c : ℝ) : Prop := ∀ z : ℂ, ‖z‖ = 1 → c ≤ ‖poly S z‖

lemma poly_bound (S : Support) {z : ℂ} (hz : ‖z‖ = 1) : ‖poly S z‖ ≤ S.card := by
  apply le_trans (norm_sum_le _ _)
  simp [norm_pow,hz]

private lemma width (S : Support) : ∃ d : ℕ, ∀ i ∈ S, i < d :=
  ⟨S.sup id + 1, fun _ hi => Nat.lt_succ_of_le (le_sup (f:=id) hi)⟩

lemma product_set (S P : Support) :
    ∃ (B : Support) (d : ℕ), B.card = S.card * P.card ∧
      ∀ z : ℂ, poly B z = poly S z * poly P (z^d) := by
  obtain ⟨d,hd⟩ := width S
  let f (v : ℕ × ℕ) := v.1+d*v.2
  have inj : Set.InjOn f ↑(S ×ˢ P) := by
    rintro ⟨i,j⟩ hi ⟨k,l⟩ hk eq
    have h := hd i (mem_product.mp hi).1
    have k' := hd k (mem_product.mp hk).1
    change i+d*j = k+d*l at eq
    have e : j = l := by
      rcases lt_trichotomy j l with a|a|a
      · have := Nat.mul_le_mul_left d (show j+1 ≤ l from a);nlinarith
      · exact a
      · have := Nat.mul_le_mul_left d (show l+1 ≤ j from a);nlinarith
    subst l
    exact Prod.ext (show i=k by omega) rfl
  refine ⟨(S ×ˢ P).image f,d,by rw [card_image_of_injOn inj,card_product],?_⟩
  intro z
  unfold poly
  rw [sum_image inj,sum_product,sum_mul]
  simp only [f,pow_add,pow_mul,mul_sum]

lemma join (A R : Support) : ∃ B : Support, B.card = A.card+R.card ∧
    ∀ z : ℂ, ‖z‖=1 → ‖poly A z‖-‖poly R z‖ ≤ ‖poly B z‖ ∧
      ‖poly B z‖ ≤ ‖poly A z‖+‖poly R z‖ := by
  obtain ⟨d,hd⟩ := width A
  let f (i : ℕ) := d+i
  have inj : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
  have dis : Disjoint A (R.image f) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (Nat.not_lt_of_ge (Nat.le_add_right d j)) (hd (d+j) hi)
  refine ⟨A ∪ R.image f,by rw [card_union_of_disjoint dis,card_image_of_injective _ inj],?_⟩
  intro z hz
  have e : poly (A ∪ R.image f) z = poly A z + z^d * poly R z := by
    unfold poly
    rw [sum_union dis,sum_image inj.injOn]
    simp [f,pow_add,mul_sum]
  have en : ‖z^d * poly R z‖ = ‖poly R z‖ := by simp [norm_pow,hz]
  rw [e,← en]
  exact ⟨by simpa only [norm_neg,sub_neg_eq_add] using norm_sub_norm_le (poly A z) (-(z^d*poly R z)),
    norm_add_le _ _⟩

/-- All smaller lengths have a representative bounded pointwise relative to S,
up to the fixed additive error A. -/
def Pad (C A : ℝ) (S : Support) : Prop := ∀ r : ℕ, r < S.card →
  ∃ R : Support, R.card = r ∧ ∀ z : ℂ, ‖z‖=1 → ‖poly R z‖ ≤ C*‖poly S z‖ + A

lemma pad_base (S : Support) {C : ℝ} (hc : 0 ≤ C) : Pad C S.card S := by
  intro r hr
  refine ⟨range r,card_range _,?_⟩
  intro z hz
  have h := poly_bound (range r) hz
  rw [card_range] at h
  have l : (r:ℝ) ≤ S.card := by exact_mod_cast hr.le
  exact le_trans (h.trans l) (le_add_of_nonneg_left (mul_nonneg hc (norm_nonneg _)))

lemma pad_step {C A ρ : ℝ} {S P : Support} (p : Pad C A S) (hp : Lower P ρ)
    (hc : 0 ≤ C) (h : P.card + C ≤ C*ρ) :
    ∃ B : Support, B.card = S.card*P.card ∧ Pad C A B ∧
      ∀ z : ℂ, ‖z‖=1 → ρ*‖poly S z‖ ≤ ‖poly B z‖ := by
  obtain ⟨B,d,hB,e⟩ := product_set S P
  have ge (z : ℂ) (hz : ‖z‖=1) : ρ*‖poly S z‖ ≤ ‖poly B z‖ := by
    rw [e,norm_mul,mul_comm ρ]
    exact mul_le_mul_of_nonneg_left (hp _ (by rw [norm_pow,hz,one_pow])) (norm_nonneg _)
  refine ⟨B,hB,?_,ge⟩
  intro r hr
  rw [hB,mul_comm] at hr
  have pos : 0 < S.card := Nat.pos_of_ne_zero (by intro l; rw [l,mul_zero] at hr;omega)
  have div := (Nat.div_lt_iff_lt_mul pos).mpr hr
  obtain ⟨T,dt,ht⟩ := product_set S (range (r/S.card))
  obtain ⟨Tcard,et⟩ := ht
  obtain ⟨U,hu,eu⟩ := p _ (Nat.mod_lt r pos)
  obtain ⟨R,hrc,er⟩ := join T U
  refine ⟨R,by rw [hrc,Tcard,card_range,hu,Nat.div_add_mod],?_⟩
  intro z hz
  have tt := poly_bound (range (r/S.card)) (show ‖z^dt‖ = 1 by rw [norm_pow,hz,one_pow])
  rw [card_range] at tt
  have le : ‖poly (range (r/S.card)) (z^dt)‖ ≤ P.card := tt.trans (by exact_mod_cast div.le)
  have left : ‖poly T z‖ ≤ P.card*‖poly S z‖ := by
    rw [et,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
  apply le_trans (er z hz).2
  linarith only [left,eu z hz,mul_le_mul_of_nonneg_left (ge z hz) hc,
    mul_le_mul_of_nonneg_right h (norm_nonneg (poly S z))]

theorem padded_product {C ρ : ℝ} (S : Support) {P : Support} (hp : Lower P ρ)
    (hr : 0 ≤ ρ) (hc : 0 ≤ C) (h : P.card + C ≤ C*ρ) (m : ℕ) :
    ∃ B : Support, B.card = S.card*P.card^m ∧ Pad C S.card B ∧
      ∀ z : ℂ, ‖z‖=1 → ρ^m*‖poly S z‖ ≤ ‖poly B z‖ := by
  induction m with
  | zero => exact ⟨S,by simp,pad_base S hc,by simp⟩
  | succ m ih =>
    obtain ⟨B,b,p,e⟩ := ih
    obtain ⟨D,d,q,f⟩ := pad_step p hp hc h
    refine ⟨D,by rw [d,b,pow_succ,mul_assoc],q,?_⟩
    intro z hz
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (e z hz) hr).trans (f z hz)

/-- L reserved factors pay for an arbitrary remainder smaller than the shorter block. -/
theorem fill {C ρ c : ℝ} {S P : Support} (hs : Lower S c) (hp : Lower P ρ)
    (hr : 0 ≤ ρ) (hc : 0 ≤ C) (h : P.card + C ≤ C*ρ) (m L r : ℕ)
    (hl : C + 1 ≤ ρ^L) (small : r < S.card * P.card^m) :
    ∃ U : Support, U.card = S.card*P.card^m*P.card^L + r ∧
      Lower U (ρ^m*c - S.card) := by
  obtain ⟨B,b,p,e⟩ := padded_product S hp hr hc h m
  obtain ⟨F,f,_,v⟩ := padded_product B hp hr hc h L
  obtain ⟨R,cr,er⟩ := p r (b.symm ▸ small)
  obtain ⟨U,cu,w⟩ := join F R
  refine ⟨U,by rw [cu,cr,f,b],?_⟩
  intro z hz
  apply le_trans _ (w z hz).1
  have l := mul_le_mul_of_nonneg_left (hs z hz) (pow_nonneg hr m)
  linarith only [l,e z hz,v z hz,er z hz,mul_le_mul_of_nonneg_right hl (norm_nonneg (poly B z))]

#print axioms fill
end NewmanGeneral
