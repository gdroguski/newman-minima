module

public import Paint

@[expose] public section
open scoped BigOperators
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped Classical
variable {B D T S J X : Type} [Fintype B] [Fintype D] [Nonempty D]
  [Fintype T] [Fintype S] [Fintype X] [Nonempty X]

def conflict (p : Paint J S B D) (z : T → S) : ℝ :=
  (∑ i, bit (¬p.valid (z i))) + ∑ i,∑ j,bit (i ≠ j ∧ p.block (z i)=p.block (z j))

omit [Fintype B] [Nonempty D] in
lemma small_conflict {p : Paint J S B D} {f : J → ℝ} {η : ℝ} (sp : Sparse p f η)
    (ep : 0 ≤ η) {v : T → X → S} (pair : PairUniform v) :
    (𝔼 x, conflict p (fun i => v i x)) ≤
      ((Fintype.card T:ℝ) + (Fintype.card T:ℝ)^2)*η := by
  have one (i : T) : (𝔼 x, bit (¬p.valid (v i x))) ≤ η :=
    (pair.one i (fun s => bit (¬p.valid s))).le.trans sp.margin
  have two (i j : T) : (𝔼 x,bit (i ≠ j ∧ p.block (v i x) = p.block (v j x))) ≤ η := by
    by_cases ne : i=j
    · subst j
      simp only [ne_eq,not_true_eq_false,false_and,bit,ite_false,Fintype.expect_const]
      exact ep
    simp only [ne_eq,ne,not_false_eq_true,true_and]
    exact (pair.two i j ne (fun s t => bit (p.block s=p.block t))).le.trans sp.collision
  unfold conflict
  rw [expect_add_distrib,avg_sum,avg_sum]
  have C := add_le_add (sum_le_sum (s:=univ) (fun i _ => one i))
    (sum_le_sum (s:=univ) (fun i _ => (avg_sum (fun x j =>
      bit (i ≠ j ∧ p.block (v i x) = p.block (v j x)))).le.trans
        (sum_le_sum (s:=univ) (fun j _ => two i j))))
  refine C.trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul];exact le_of_eq (by ring)

omit [Fintype B] [Fintype S] [Fintype D] [Nonempty D] in
lemma conflict_or {p : Paint J S B D} (z : T → S) :
    ((∀ i, p.valid (z i)) ∧ Function.Injective (fun i => p.block (z i))) ∨
       1 ≤ conflict p z := by
  by_cases h : ∀ i,p.valid (z i)
  · by_cases d : Function.Injective (fun i => p.block (z i))
    · exact Or.inl ⟨h,d⟩
    right;unfold conflict
    unfold Function.Injective at d;push Not at d
    obtain ⟨i,j,e,ne⟩ := d
    apply le_trans _ (le_add_of_nonneg_left (sum_nonneg (fun _ _ => b0 _)))
    apply le_trans _ (single_le_sum (f:=fun i => ∑ j,bit (i ≠ j ∧ p.block (z i)=p.block (z j)))
       (fun _ _ => sum_nonneg fun _ _ => b0 _) (mem_univ i))
    apply le_trans _ (single_le_sum (f:=fun j => bit (i ≠ j ∧ p.block (z i)=p.block (z j)))
      (fun _ _ => b0 _) (mem_univ j))
    exact (yes ⟨ne,e⟩).ge
  right;unfold conflict
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply le_trans _ (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sum_nonneg fun _ _ => b0 _)))
  exact (yes hi).ge.trans (single_le_sum (f:=fun j => bit (¬p.valid (z j)))
    (fun _ _ => b0 _) (mem_univ i))

lemma prod01 (q : T → Prop) :
    (∏ i, bit (q i)) = bit (∀ i,q i) := by
  by_cases h : ∀ i,q i
  · rw [yes h];exact prod_eq_one fun i _ => yes (h i)
  rw [no h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (no hi)

def overhead (T : Type) [Fintype T] := (Fintype.card T:ℝ) + (Fintype.card T:ℝ)^2

lemma controlled {p : Paint J S B D} {f : J → ℝ} {η : ℝ} (sp : Sparse p f η)
    (ep : 0 ≤ η) (fp : ∀ i, 0 < f i) (fu : ∀ i,f i ≤ 1) (r : T → J)
    {v : T → X → S} (pair : PairUniform v) :
    |(𝔼 w, 𝔼 x, ∏ i, bit (p.hit w (r i) (v i x))) - ∏ i, f (r i)| ≤ overhead T*η := by
  let F (x : X) := 𝔼 w, ∏ i, bit (p.hit w (r i) (v i x))
  let C (x : X) := conflict p (fun i => v i x)
  let A := ∏ i, f (r i)
  have bd (x : X) : |F x-A| ≤ C x := by
    rcases conflict_or (p:=p) (fun i => v i x) with ⟨h,hh⟩ | b
    · have eq : F x = A := product_good sp r _ h hh
      rw [eq,sub_self,abs_zero]
      exact add_nonneg (sum_nonneg fun _ _ => b0 _)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => b0 _)
    have a1 : F x ≤ 1 := expect_le univ_nonempty (fun w _ => by rw [prod01];exact b1 _)
    have a0 : 0 ≤ F x := expect_nonneg (fun w _ => by rw [prod01];exact b0 _)
    have u : 0 ≤ A := prod_nonneg fun i _ => (fp _).le
    have d : A ≤ 1 := by
      exact prod_le_one₀ (fun i _ => (fp _).le) (fun i _ => fu _)
    exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) b
  rw [expect_comm]
  change |(𝔼 x,F x) - A| ≤ _
  apply le_trans _ (small_conflict sp ep pair)
  have one := expect_le_expect (s:=univ) (f:=fun x => F x-A) (g:=C)
    (fun x _ => (abs_le.mp (bd x)).2)
  have two := expect_le_expect (s:=univ) (f:=fun x => A-F x) (g:=C)
    (fun x _ => by linarith [(abs_le.mp (bd x)).1])
  rw [expect_sub_distrib,Fintype.expect_const] at one two
  change |(𝔼 x,F x)-A| ≤ 𝔼 x,C x
  exact abs_le.mpr ⟨by linarith,one⟩

#print axioms controlled
end NewmanGeneral.FiniteWave
