module

public import Tails

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Complex Real
open scoped ComplexConjugate

def band (M : ℕ) := Icc (-(M:ℤ)) M

lemma mem_band {j : ℤ} {M : ℕ} : j ∈ band M ↔ |j| ≤ (M:ℤ) := by
  simp [band,abs_le]

lemma band_card (M : ℕ) : (band M).card = 2*M+1 := by rw [band,Int.card_Icc];omega

lemma band_incl {N M : ℕ} (h : N ≤ M) : band N ⊆ band M := by
  intro i hi
  exact mem_band.mpr ((mem_band.mp hi).trans (by omega))

def trig (M : ℕ) (f : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑ j ∈ band M, (f j : ℂ) * tone j t

lemma trig_add (M : ℕ) (f g : ℤ → ℝ) (t : ℝ) :
    trig M (fun j => f j + g j) t = trig M f t + trig M g t := by
  simp [trig,add_mul,sum_add_distrib]

lemma trig_scale (M : ℕ) (c : ℝ) (f : ℤ → ℝ) (t : ℝ) :
    trig M (fun j => c*f j) t = (c:ℂ)*trig M f t := by
  simp [trig,mul_sum,mul_assoc]

lemma trig_zero (M : ℕ) (f : ℤ → ℝ) :
    trig M f 0 = (↑(∑ k ∈ band M, f k):ℂ) := by simp [trig,tone]

lemma tone_flip (k : ℤ) (t : ℝ) : tone k (-t) = conj (tone k t) := by simp [tone,E_neg]
lemma tone_plus (k : ℤ) (t u : ℝ) : tone k (t+u) = tone k t*tone k u := by simp [tone,mul_add,E_add]
lemma trig_flip (M : ℕ) (f : ℤ → ℝ) (t : ℝ) : trig M f (-t) = conj (trig M f t) := by
  simp [trig,tone_flip,map_sum]

def moved (M : ℕ) (f : ℤ → ℝ) (j : ℕ) : ℝ := f ((j:ℤ)-M)

lemma translate_sum {α : Type} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    ∑ i ∈ range (2*M+1), f ((i:ℤ)-M) = ∑ k ∈ band M, f k := by
  refine sum_bij' (fun i _ => (i:ℤ)-M) (fun k _ => (k+M).toNat) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi;rw [band,mem_Icc];rw [mem_range] at hi;omega
  · intro k hk;rw [band,mem_Icc] at hk;rw [mem_range];omega
  · intro i _;omega
  · intro k hk;rw [band,mem_Icc] at hk;omega

lemma mean_eq (M : ℕ) (f : ℤ → ℝ) (t : ℝ) :
    meanPoly (moved M f) (range (2*M+1)) (E t) = trig M f t * tone M t := by
  unfold meanPoly trig
  rw [← translate_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,← tone_add,sub_add_cancel]
  unfold moved tone E
  rw [← Complex.exp_nat_mul]
  push_cast;congr 2;ring

variable {α : Type}
def mult (S : Finset α) (f : α → ℤ) (k : ℤ) := (S.filter fun x => f x = k).card

lemma collect (M : ℕ) (S : Finset α) (f : α → ℤ) (h : ∀ i ∈ S, f i ∈ band M)
    (g : ℤ → ℂ) : ∑ i ∈ S, g (f i) = ∑ k ∈ band M, (mult S f k:ℂ) * g k := by
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro k _
  rw [show (∑ i ∈ S with f i=k, g (f i)) = ∑ _i ∈ S with f _i=k, g k by
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]]
  rw [sum_const,nsmul_eq_mul];rfl

def fw (M : ℕ) (k : ℤ) : ℝ :=
  (mult (univ : Finset (Fin M × Fin M)) ix k:ℝ) / M

lemma ix_band (M : ℕ) (i : Fin M × Fin M) (_ : i ∈ (univ : Finset (Fin M × Fin M))) :
    ix i ∈ band M := by rw [band,mem_Icc,ix];omega

lemma fw_range {M : ℕ} (hm : 0 < M) (k : ℤ) : 0 ≤ fw M k ∧ fw M k ≤ 1 := by
  unfold fw
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr ?_⟩
  rw [one_mul]
  suffices mult (univ : Finset (Fin M × Fin M)) ix k ≤ M by exact_mod_cast this
  have b : mult (univ : Finset (Fin M × Fin M)) ix k ≤ (univ : Finset (Fin M)).card := by
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro x hx y hy e
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp hy).2
    unfold ix at u v
    exact Prod.ext e (Fin.ext (by rw [e] at u;omega))
  simpa using b

lemma fw_eval {M : ℕ} (hm : 0 < M) (t : ℝ) :
    trig M (fw M) t = (↑((M:ℝ)*mass M t):ℂ) := by
  have p := mass_fourier M t
  rw [collect M _ ix (ix_band M) (fun k => tone k t)] at p
  have mp : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  apply mul_right_cancel₀ mp
  rw [trig,Finset.sum_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
      show (M:ℂ) * ↑(mass M t) * M = ↑(mass M t)*(M:ℂ)^2 by ring,p]
  refine sum_congr rfl fun k _ => ?_
  unfold fw;push_cast;field_simp

lemma fw_sum {M : ℕ} (hm : 0 < M) : ∑ k ∈ band M, fw M k = (M:ℝ) := by
  have h := fw_eval hm 0
  rw [trig_zero] at h
  have eq : mass M 0 = 1 := by
    simp [mass,hm.ne']
  rw [eq,mul_one] at h
  exact Complex.ofReal_injective h

/-- Modulate only the positive wing. Subtraction of the reflected wing
turns the imaginary parts of the modes into real coefficients. -/
def modes (M b : ℕ) (k : ℤ) : ℂ := ∑ j ∈ range b, tone k (-angle M 0 j)
def vc (M b : ℕ) (k : ℤ) : ℝ := -2 * (modes M b k).im / M * fw M k

lemma vc_bound {M : ℕ} (hm : 0 < M) (b : ℕ) (k : ℤ) :
    |vc M b k| ≤ (2*(b:ℝ)/M)*fw M k := by
  have bd : ‖modes M b k‖ ≤ (b:ℝ) := by
    apply le_trans (norm_sum_le _ _);simp
  have bi := (Complex.abs_im_le_norm _).trans bd
  rw [vc,abs_mul,abs_of_nonneg (fw_range hm k).1,abs_div,abs_mul,abs_neg,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (by positivity : (0:ℝ) ≤ M)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) (by positivity)) (fw_range hm k).1

private lemma weighted_wing {M : ℕ} (hm : 0 < M) (b : ℕ) (t : ℝ) :
    (↑(posWing M b t):ℂ) * M =
      ∑ k ∈ band M, (fw M k:ℂ) * modes M b k * tone k t := by
  unfold posWing
  rw [Complex.ofReal_sum,Finset.sum_mul]
  have e (j : ℕ) : (↑(mass M (t-angle M 0 j)):ℂ) * M =
      ∑ k ∈ band M, (fw M k:ℂ) * tone k (-angle M 0 j) * tone k t := by
    rw [mul_comm,← Complex.ofReal_natCast,← Complex.ofReal_mul,← fw_eval hm,trig]
    apply sum_congr rfl;intro k _
    rw [show t-angle M 0 j = -angle M 0 j+t by ring,tone_plus,mul_assoc]
  simp only [e]
  rw [sum_comm]
  simp only [modes,mul_sum,sum_mul]

lemma vc_eval {M : ℕ} (hm : 0 < M) (b : ℕ) (t : ℝ) :
    trig M (vc M b) t = I * (↑(wing M b t):ℂ) := by
  have flip := congrArg (starRingEnd ℂ) (weighted_wing hm b (-t))
  simp only [map_mul,conj_ofReal,map_natCast,map_sum,tone_flip,starRingEnd_self_apply] at flip
  have nz : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  apply mul_right_cancel₀ nz
  rw [trig,Finset.sum_mul,wing,Complex.ofReal_sub,mul_assoc I,sub_mul,weighted_wing hm,flip,
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro k _
  have aux : I * (modes M b k - conj (modes M b k)) = -2 * ((modes M b k).im:ℂ) := by
    apply Complex.ext <;> simp; ring
  unfold vc
  push_cast
  field_simp
  linear_combination -(fw M k:ℂ)*tone k t*aux

#print axioms vc_eval
end NewmanGeneral
