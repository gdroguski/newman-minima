module

public import Powers

@[expose] public section

/-! Integer realizations of all short linear equalities and inequalities. -/
noncomputable section
namespace NewmanGeneral
open Finset
variable {ι : Type}

/-- Explicit recursive height bound. -/
def budget : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1,k => ((n+1)*k+1) * budget n (2*k*k+k)

def coords (b : ι → ℤ) (i : ι) : ℝ := b i

private def L (s : Finset ι) (v : ι → ℤ) (a : ι → ℝ) :=
  ∑ i ∈ s, (v i:ℝ)*a i

private lemma small_sum (s : Finset ι) (v b : ι → ℤ) (k M : ℕ)
    (hv : ∀ i ∈ s, |v i| ≤ (k:ℤ)) (hb : ∀ i ∈ s, |b i| ≤ (M:ℤ)) :
    |∑ i ∈ s, v i*b i| ≤ (s.card:ℤ)*k*M := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  have f (i : ι) (h : i ∈ s) : |v i*b i| ≤ (k:ℤ)*M := by
    rw [abs_mul]
    exact mul_le_mul (hv i h) (hb i h) (abs_nonneg _) (by positivity)
  simpa only [nsmul_eq_mul,mul_assoc] using sum_le_card_nsmul s _ _ f

private lemma replace_row [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (v : ι → ℤ) (a : ι → ℝ) :
    L s v a = (v i : ℝ)*a i + L (s.erase i) v a :=
  (add_sum_erase _ _ hi).symm

private lemma restricted (a : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∃ b : ι → ℤ, (∀ i ∈ s, |b i| ≤ (budget s.card k : ℤ)) ∧
      ∀ v : ι → ℤ, (∀ i ∈ s, |v i| ≤ (k:ℤ)) → (L s v a = 0 ↔ L s v (coords b) = 0) := by
  classical
  by_cases em : s = ∅
  · subst s; exact ⟨0,by simp,by simp [L]⟩
  let k' := 2*k*k+k
  have aux (i : ι) (hi : i ∈ s) : s.card = (s.erase i).card + 1 :=
    (card_erase_add_one hi).symm
  have lower (i : ι) (hi : i ∈ s) :
      budget s.card k = (((s.erase i).card+1)*k+1)*budget (s.erase i).card k' := by
    conv => lhs; arg 1; rw [aux i hi]
    rfl
  by_cases dep : ∃ w : ι → ℤ, (∀ i ∈ s, |w i| ≤ (k:ℤ)) ∧
        L s w a = 0 ∧ ∃ i ∈ s, w i ≠ 0
  · obtain ⟨w,hw,wa,i,hi,wi⟩ := dep
    let T := s.erase i
    let M := budget T.card k'
    obtain ⟨b,hb,matchb⟩ := restricted a T k'
    let z := ∑ j ∈ T, w j*b j
    let c (j : ι) := if j = i then -z else w i*b j
    have ts : T ⊆ s := erase_subset _ _
    refine ⟨c,?_,?_⟩
    · intro j hj
      rw [lower i hi]
      change |c j| ≤ (↑(((T.card+1)*k+1)*M):ℤ)
      push_cast
      dsimp only [c]
      split_ifs with ji
      · rw [abs_neg]
        apply le_trans (small_sum T w b k M (fun j hj => hw j (ts hj)) hb)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      · have jt : j ∈ T := mem_erase.mpr ⟨ji,hj⟩
        rw [abs_mul]
        apply le_trans (mul_le_mul (hw i hi) (hb j jt) (abs_nonneg _) (by positivity))
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
    · intro v hv
      let u (j : ι) := w i * v j - v i * w j
      have hu (j : ι) (hj : j ∈ T) : |u j| ≤ (k':ℤ) := by
        unfold u
        apply le_trans (abs_sub _ _)
        rw [abs_mul,abs_mul]
        have e₁ := mul_le_mul (hw i hi) (hv j (ts hj)) (abs_nonneg _) (by positivity)
        have e₂ := mul_le_mul (hv i hi) (hw j (ts hj)) (abs_nonneg _) (by positivity)
        unfold k';push_cast;linarith
      have identity (x : ι → ℝ) : L T u x = (w i:ℝ) * L T v x - (v i:ℝ)*L T w x := by
        simp only [u,L,Int.cast_sub,Int.cast_mul,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
      have ea : L T u a = (w i:ℝ) * L s v a := by
        rw [identity,replace_row s i hi v a]
        rw [replace_row s i hi w a] at wa
        change (w i:ℝ) * a i + L T w a = 0 at wa
        change _ = _ * (_ + L T v a)
        linear_combination -(v i:ℝ)*wa
      have ez : (z:ℝ) = L T w (coords b) := by simp [z,L,coords]
      have ec : L s v (coords c) = L T u (coords b) := by
        rw [replace_row s i hi, identity]
        have eq : L T v (coords c) = (w i:ℝ)*L T v (coords b) := by
          unfold L
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          simp only [coords,c,ite_eq_right (mem_erase.mp hj).1,Int.cast_mul]
          ring
        change (v i:ℝ) * (↑(c i):ℝ) + L T v (coords c) = _
        rw [eq,show c i = -z by simp [c],Int.cast_neg,ez]
        ring
      rw [ec,← matchb u hu,ea,mul_eq_zero,or_iff_right (by exact_mod_cast wi : (w i:ℝ) ≠ 0)]
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr em
    let T := s.erase i
    let M := budget T.card k'
    obtain ⟨b,hb,matchb⟩ := restricted a T k'
    let z : ℤ := T.card*k*(M:ℤ) + 1
    let c (j : ι) := if j = i then z else b j
    have ts : T ⊆ s := erase_subset _ _
    have mp : 0 < M := by
      have pos (n r : ℕ) : 0 < budget n r := by
        induction n generalizing r with
        | zero => simp [budget]
        | succ n ih => rw [budget]; exact Nat.mul_pos (by omega) (ih _)
      exact pos _ _
    refine ⟨c,?_,?_⟩
    · intro j hj
      rw [lower i hi]
      change |c j| ≤ (↑(((T.card+1)*k+1)*M):ℤ)
      push_cast
      dsimp only [c]
      split_ifs with ji
      · unfold z
        rw [abs_of_pos (by positivity)]
        nlinarith
      · have h : |b j| ≤ (M:ℤ) := hb j (mem_erase.mpr ⟨ji,hj⟩)
        nlinarith [show 0 ≤ ((T.card:ℤ)+1)*k*M by positivity]
    · intro v hv
      rw [replace_row s i hi,replace_row s i hi v (coords c)]
      have eq : L T v (coords c) = L T v (coords b) := by
        exact sum_congr rfl fun j hj => by simp only [coords,c,ite_eq_right (mem_erase.mp hj).1]
      change _ + L T v a = 0 ↔ _ + L T v (coords c) = 0
      rw [eq]
      by_cases vz : v i = 0
      · simp only [vz, Int.cast_zero,zero_mul,zero_add]
        exact matchb v (fun j hj => (hv j (ts hj)).trans (by unfold k';push_cast;nlinarith))
      · have left : L s v a ≠ 0 := fun h => dep ⟨v,hv,h,i,hi,vz⟩
        rw [replace_row s i hi] at left
        refine iff_of_false left ?_
        intro h
        have hci : coords c i = (z:ℝ) := by simp [coords,c]
        rw [hci] at h
        have e : v i*z + ∑ j ∈ T, v j*b j = 0 := by
          unfold L coords at h
          exact_mod_cast h
        have zz : |v i*z| = |∑ j ∈ T, v j*b j| := by
          rw [eq_neg_of_add_eq_zero_left e,abs_neg]
        have ub := small_sum T v b k M (fun j hj => hv j (ts hj)) hb
        have zp : 0 < z := by unfold z;positivity
        rw [abs_mul,abs_of_pos zp] at zz
        have vi : 1 ≤ |v i| := by have := abs_pos.mpr vz;omega
        have zl := mul_le_mul_of_nonneg_right vi zp.le
        unfold z at zz zl
        linarith
termination_by s.card
decreasing_by all_goals exact Nat.lt_of_succ_le (aux i hi).symm.le

variable [Fintype ι]

theorem compress (a : ι → ℝ) (k : ℕ) :
    ∃ b ∈ box ι (budget (Fintype.card ι) k), Keeps k a (coords b) ∧ Keeps k (coords b) a := by
  obtain ⟨b,hb,h⟩ := restricted a univ k
  rw [card_univ] at hb
  refine ⟨b,mem_box.mpr fun i => hb _ (mem_univ i),?_,?_⟩
  · intro v hv; exact (h v (fun i _ => mem_box.mp hv i)).mp
  · intro v hv; exact (h v (fun i _ => mem_box.mp hv i)).mpr

lemma Keeps.injective {a b : ι → ℝ} {k : ℕ} (h : Keeps k b a) (hk : 0 < k)
    (ha : Function.Injective a) : Function.Injective b := by
  classical
  intro i j e
  have sm : (Pi.single i 1 - Pi.single j 1 : ι → ℤ) ∈ box ι k := by
    rw [mem_box]; intro t
    simp only [Pi.sub_apply,Pi.single_apply]
    split_ifs <;> norm_num <;> omega
  have eq (x : ι → ℝ) : row (Pi.single i 1 - Pi.single j 1) x = x i - x j := by
    rw [row_sub];simp [row,Pi.single_apply,ite_mul]
  apply ha
  have := h _ sm (by rw [eq,e,sub_self])
  exact sub_eq_zero.mp ((eq a).symm.trans this)

#print axioms compress
end NewmanGeneral
