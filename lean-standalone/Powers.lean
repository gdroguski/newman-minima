module

public import Character
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Real Complex Filter
open scoped ComplexConjugate
variable {ι J : Type} [Fintype ι] [Fintype J]

def row (v : ι → ℤ) (a : ι → ℝ) : ℝ := ∑ i, (v i : ℝ)*a i

def box (ι : Type) [Fintype ι] (k : ℕ) : Finset (ι → ℤ) := by
  classical
  exact Fintype.piFinset fun _ => Icc (-(k:ℤ)) k

lemma mem_box {v : ι → ℤ} {k : ℕ} : v ∈ box ι k ↔ ∀ i, |v i| ≤ (k:ℤ) := by
  classical
  simp only [box,Fintype.mem_piFinset,mem_Icc,abs_le]

lemma box_card (ι : Type) [Fintype ι] (p : ℕ) :
    (box ι p).card = (2*p+1)^Fintype.card ι := by
  classical
  rw [box,Fintype.card_piFinset,prod_const,card_univ,Int.card_Icc]
  congr 1;omega

lemma row_sub (v w : ι → ℤ) (a : ι → ℝ) : row (v-w) a = row v a - row w a := by
  simp only [row,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

lemma row_sum (u : J → ι → ℤ) (a : ι → ℝ) :
    row (∑ j, u j) a = ∑ j, row (u j) a := by
  simp only [row,Finset.sum_apply,Int.cast_sum,sum_mul]
  rw [sum_comm]

def Keeps (k : ℕ) (a b : ι → ℝ) : Prop :=
  ∀ v ∈ box ι k, row v a = 0 → row v b = 0

def height (a : ι → ℝ) (t : ℝ) : ℝ := ‖∑ i, E (a i*t)‖

lemma height_le (a : ι → ℝ) (t : ℝ) : height a t ≤ Fintype.card ι := by
  unfold height
  apply le_trans (norm_sum_le _ _)
  simp

def floorVal (a : ι → ℝ) : ℝ := ⨅ t : ℝ, height a t

lemma floor_nonneg (a : ι → ℝ) : 0 ≤ floorVal a := le_ciInf (fun _ => norm_nonneg _)

lemma floor_le (a : ι → ℝ) (t : ℝ) : floorVal a ≤ height a t := by
  have b : BddBelow (Set.range (height a)) := by
    refine ⟨0,?_⟩; rintro _ ⟨x,rfl⟩; exact norm_nonneg _
  exact ciInf_le b t

lemma floor_iff {a : ι → ℝ} {C : ℝ} : C ≤ floorVal a ↔ ∀ t, C ≤ height a t :=
  ⟨fun h t => le_trans h (floor_le a t),fun h => le_ciInf h⟩

def freq [DecidableEq ι] : Option (ι × ι) → ι → ℤ
  | none => 0
  | some (i,j) => Pi.single i 1 - Pi.single j 1

def wt : Option (ι × ι) → ℂ
  | none => (Fintype.card ι : ℂ)^2
  | some _ => -1

lemma deficit [DecidableEq ι] (a : ι → ℝ) (t : ℝ) :
    series (fun j => row (freq j) a) wt t =
    (↑((Fintype.card ι : ℝ)^2 - height a t ^ 2) : ℂ) := by
  have er (i : ι) : row (Pi.single i 1) a = a i := by
    simp [row,Pi.single_apply,ite_mul]
  have ez : row 0 a = 0 := by simp [row]
  have ec : (↑(height a t ^ 2) : ℂ) = (∑ i, E (a i*t)) * (∑ j, E (-(a j*t))) := by
    simp only [E_neg, ← map_sum, Complex.mul_conj,Complex.normSq_eq_norm_sq,height]
  rw [series,Fintype.sum_option,Fintype.sum_prod_type,Complex.ofReal_sub,ec]
  simp only [freq,wt,ez,zero_mul,E_zero,mul_one,row_sub,er,sub_mul]
  rw [Finset.sum_mul]
  simp only [sub_eq_add_neg, E_add, neg_one_mul, sum_neg_distrib, Finset.mul_sum,
    Complex.ofReal_pow,Complex.ofReal_natCast]

def total {p : ℕ} (u : J → ι → ℤ) (f : Fin p → J) : ι → ℤ :=
  ∑ r, u (f r)

lemma power_expand (p : ℕ) (u : J → ι → ℤ) (c : J → ℂ) (a : ι → ℝ) (t : ℝ) :
    series (fun j => row (u j) a) c t ^ p =
    series (fun f : Fin p → J => row (total u f) a) (fun f => ∏ i, c (f i)) t := by
  classical
  unfold series
  have e := Fintype.prod_sum (κ:=fun _ : Fin p => J)
    (fun (_ : Fin p) (j : J) => c j * E (row (u j) a * t))
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [e]
  apply sum_congr rfl
  intro f _
  dsimp only [total]
  rw [Finset.prod_mul_distrib,row_sum,Finset.sum_mul]
  simp only [E,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

lemma total_mem [DecidableEq ι] {p : ℕ} (f : Fin p → Option (ι × ι)) :
    total freq f ∈ box ι p := by
  rw [mem_box]
  intro i
  rw [total,Finset.sum_apply]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have bd (j : Option (ι × ι)) : |freq j i| ≤ 1 := by
    rcases j with _|⟨j,k⟩
    · simp [freq]
    · simp only [freq,Pi.sub_apply,Pi.single_apply]
      split_ifs <;> norm_num
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
    sum_le_card_nsmul (univ : Finset (Fin p)) (fun k => |freq (f k) i|) 1 (fun k _ => bd _)

lemma pow_compare {p : ℕ} {a b : ι → ℝ} (keep : Keeps (2*p) a b) (t : ℝ) :
    ((Fintype.card ι : ℝ)^2 - height b t ^ 2)^p ≤
    (2*(p:ℝ)+1)^Fintype.card ι * ((Fintype.card ι : ℝ)^2 - floorVal a ^ 2)^p := by
  classical
  let J := Fin p → Option (ι × ι)
  let u (x : ι → ℝ) (f : J) := row (total freq f) x
  let c (f : J) := ∏ j, wt (f j)
  let N := (Fintype.card ι : ℝ)
  have eq (x : ι → ℝ) (s : ℝ) : ‖series (u x) c s‖ = (N^2-height x s ^ 2)^p := by
    unfold u c N
    rw [← power_expand,deficit,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (height_le _ _) 2)
  have merge (f g : J) (e : u a f = u a g) : u b f = u b g := by
    have sm : total freq f - total freq g ∈ box ι (2*p) := by
      rw [mem_box]
      intro i
      rw [Pi.sub_apply]
      have h := mem_box.mp (total_mem f) i
      have l := mem_box.mp (total_mem g) i
      apply le_trans (abs_sub _ _); omega
    rw [← sub_eq_zero]
    unfold u at *
    rw [← row_sub]
    exact keep _ sm (by rw [row_sub,e,sub_self])
  have card : (univ.image (u a)).card ≤ (2*p+1)^Fintype.card ι := by
    rw [← box_card]
    apply le_trans _ (card_image_le (s:=box ι p) (f:=fun v => row v a))
    apply card_le_card
    intro w hw
    obtain ⟨f,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨_,total_mem f,rfl⟩
  have bd (s : ℝ) : ‖series (u a) c s‖ ≤ (N^2-floorVal a ^ 2)^p := by
    rw [eq]
    apply pow_le_pow_left₀
    · exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (height_le _ _) 2)
    · exact sub_le_sub_left (pow_le_pow_left₀ (floor_nonneg _) (floor_le a s) 2) _
  change (N^2-height b t ^ 2)^p ≤ _
  rw [← eq]
  apply le_trans (merge_bound _ _ c _ t merge bd)
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans (bd 0))
  exact_mod_cast card

#print axioms pow_compare
end NewmanGeneral
