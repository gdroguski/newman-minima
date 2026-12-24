module

public import DiscreteLaw

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Real Finset Filter

/-- Two rounds suffice. The first restricts the support of the nonzero
probabilities. The second pays discrepancy only on this reduced support. -/
theorem rare_round (color : ColorLaw) {J : Type} [Fintype J] (g : ℕ → J → ℝ)
    (base : J) (hb : ∀ i, g i base = 1) (hg : ∀ i j, |g i j| ≤ 1)
    (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    {r L : ℝ} (rp : 0 < r) (ru : r ≤ 1/4) (lp : 0 ≤ L)
    (small : ∑ i ∈ s, p i ≤ r^2*s.card) (big : 1 ≤ r*s.card)
    (cost : (Fintype.card J : ℝ)*Real.exp (-L^2/196) ≤ r*s.card/16)
    (slack : (L+30)*Real.sqrt s.card ≤ r*s.card) :
    ∃ z : ℕ → ℝ, (∀ i, z i = 0 ∨ z i = 1) ∧
      ∀ j, |∑ i ∈ s,(z i-p i)*g i j| ≤
        (r+2*Real.sqrt r)*(L+30)*Real.sqrt s.card := by
  classical
  have rn : r*s.card ≤ (s.card:ℝ) := mul_le_of_le_one_left (by positivity) (by linarith)
  let x (i : ℕ) := min (p i / r) 1
  have hx (i : ℕ) (hi : i ∈ s) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨le_min (div_nonneg (hp i hi).1 rp.le) zero_le_one,min_le_right _ _⟩
  obtain ⟨y,sy,_,good⟩ := color J s g x L lp hx (fun i _ => hg i) (cost.trans (by linarith))
  have xs : ∑ i ∈ s, x i ≤ r*s.card := by
    apply le_of_mul_le_mul_right _ rp
    rw [sum_mul]
    apply le_trans (b:=∑ i ∈ s, p i)
    · apply sum_le_sum;intro i _
      exact (le_div_iff₀ rp).mp (min_le_left _ _)
    · linarith
  have ys : ∑ i ∈ s,y i ≤ 2*r*s.card := by
    have e := (abs_le.mp (good base)).2
    simp only [hb,mul_one,sum_sub_distrib] at e
    linarith
  let u (i : ℕ) := p i + r*(y i-x i)
  have hu (i : ℕ) (hi : i ∈ s) : 0 ≤ u i ∧ u i ≤ 1 := by
    obtain ⟨l,h⟩ := hp i hi
    have lo : r*x i ≤ p i := by
      rw [mul_comm];exact (le_div_iff₀ rp).mp (min_le_left _ _)
    have y₁ : 0 ≤ y i ∧ y i ≤ 1 := by rcases sy i with e|e <;> simp [e]
    unfold u
    by_cases q : p i ≤ r
    · have eq : r*x i = p i := by
        unfold x
        rw [min_eq_left ((div_le_iff₀ rp).mpr (by linarith)),mul_div_cancel₀ _ rp.ne']
      constructor <;> nlinarith
    · have eq : x i = 1 := min_eq_right ((le_div_iff₀ rp).mpr (by linarith))
      rw [eq]
      constructor <;> nlinarith
  let S := s.filter (fun i => u i ≠ 0)
  have ss : (S.card:ℝ) ≤ 3*r*s.card := by
    have pp : (S.card:ℝ)*r ≤ ∑ i ∈ s, (p i + r*y i) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans (b:=∑ i ∈ S,(p i+r*y i))
      · apply sum_le_sum
        intro i hi
        obtain ⟨mem,ne⟩ := mem_filter.mp hi
        rcases sy i with e|e
        · by_contra! h
          apply ne
          have pi : p i ≤ r := by rw [e] at h;linarith
          unfold u x
          rw [e,min_eq_left ((div_le_iff₀ rp).mpr (by linarith))]
          field_simp;ring
        · rw [e]; linarith [(hp i mem).1]
      · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i hi _
        have y0 : 0 ≤ y i := by rcases sy i with e|e <;> simp [e]
        exact add_nonneg (hp i hi).1 (mul_nonneg rp.le y0)
    rw [sum_add_distrib,← mul_sum] at pp
    apply le_of_mul_le_mul_right _ rp
    linarith only [pp,small,mul_le_mul_of_nonneg_left ys rp.le]
  let K := ⌊4*r*s.card⌋₊
  have kl := Nat.floor_le (show 0 ≤ 4*r*s.card by positivity)
  have ku := Nat.lt_floor_add_one (4*r*s.card)
  have sk : S.card ≤ K := by
    have : (S.card:ℝ) ≤ K := by unfold K;linarith
    exact_mod_cast this
  have ks : K ≤ s.card := by
    have : (K:ℝ) ≤ s.card := le_trans kl (mul_le_of_le_one_left (by positivity) (by linarith))
    exact_mod_cast this
  obtain ⟨T,st,ts,tc⟩ := exists_subsuperset_card_eq (show S ⊆ s from filter_subset _ _) sk ks
  have enough : (Fintype.card J : ℝ)*Real.exp (-L^2/196) ≤ T.card/16 := by
    rw [tc];unfold K;linarith
  obtain ⟨z,sz,zero,v⟩ := color J T g u L lp (fun i h => hu i (ts h)) (fun i _ => hg i) enough
  refine ⟨z,sz,fun j => ?_⟩
  have eq : ∑ i ∈ s, (z i-u i)*g i j = ∑ i ∈ T, (z i-u i)*g i j := by
    symm;apply sum_subset ts
    intro i hi no
    have ui : u i = 0 := by
      by_contra ne;exact no (st (mem_filter.mpr ⟨hi,ne⟩))
    rw [zero i no,ui,sub_self,zero_mul]
  have e : ∑ i ∈ s,(z i-p i)*g i j =
      (∑ i ∈ s,(z i-u i)*g i j) + r*∑ i ∈ s,(y i-x i)*g i j := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro i _
    unfold u;ring
  have rt : Real.sqrt T.card ≤ 2*Real.sqrt r*Real.sqrt s.card := by
    rw [tc]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt rp.le,Real.sq_sqrt (by positivity)]
    unfold K;linarith
  rw [e,eq]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos rp]
  apply le_trans (add_le_add ((v j).trans (mul_le_mul_of_nonneg_left rt (by linarith)))
    (mul_le_mul_of_nonneg_left (good j) rp.le))
  exact le_of_eq (by ring)
#print axioms rare_round
end NewmanGeneral
