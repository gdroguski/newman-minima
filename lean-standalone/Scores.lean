module

public import General

@[expose] public section

/-! A purely integer finite minimax quantity bounding the sharp real value.
The size is deliberately secondary to explicit termination and correctness. -/
namespace NewmanGeneral
open Finset Complex
variable {n p : ℕ}

abbrev Letter (n : ℕ) := Option (Fin n × Fin n)
abbrev Word (n p : ℕ) := Fin p → Letter n

def price : Letter n → ℤ
  | none => (n:ℤ)^2
  | some _ => -1

def cost (w : Word n p) : ℤ := ∏ j, price (w j)

def indexOf (b : Fin n → ℤ) (w : Word n p) : ℤ :=
  ∑ j, match w j with
       | none => 0
       | some (i,k) => b i - b k

def fiber (b : Fin n → ℤ) (w : Word n p) : ℤ :=
  ∑ f : Word n p with indexOf b f = indexOf b w, cost f

/-- Maximum absolute Laurent coefficient of the p-th power of the deficit. -/
def score (p : ℕ) (b : Fin n → ℤ) : ℕ :=
  univ.sup (fun w : Word n p => (fiber b w).natAbs)

noncomputable section

def evalWord (a : Fin n → ℝ) (w : Word n p) := row (total freq w) a
def coeff (w : Word n p) : ℂ := ∏ j, wt (w j)

lemma eval_int (b : Fin n → ℤ) (w : Word n p) :
    evalWord (coords b) w = (indexOf b w:ℝ) := by
  unfold evalWord total indexOf
  rw [row_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  cases w i with
  | none => simp [freq,row]
  | some a =>
    rcases a with ⟨j,k⟩
    rw [freq,row_sub]
    simp [row,coords,Pi.single_apply,ite_mul]

lemma price_int (w : Word n p) : coeff w = (cost w:ℂ) := by
  unfold coeff cost
  rw [Int.cast_prod]
  apply prod_congr rfl
  intro i _
  cases w i <;> simp [wt,price]

lemma keep_word {a b : Fin n → ℝ} (k : Keeps (2*p) a b) {u v : Word n p}
    (h : evalWord a u = evalWord a v) : evalWord b u = evalWord b v := by
  have sm : total freq u - total freq v ∈ box (Fin n) (2*p) := by
    rw [mem_box]; intro i
    rw [Pi.sub_apply]
    have := mem_box.mp (total_mem u) i
    have := mem_box.mp (total_mem v) i
    apply le_trans (abs_sub _ _); omega
  unfold evalWord at *
  rw [← sub_eq_zero,← row_sub]
  exact k _ sm (by rw [row_sub,h,sub_self])

lemma fiber_eq {b : Fin n → ℤ} {a : Fin n → ℝ}
    (u : Keeps (2*p) a (coords b)) (v : Keeps (2*p) (coords b) a)
    (w : Word n p) :
    ‖∑ j : Word n p with evalWord a j = evalWord a w, coeff j‖ = ((fiber b w).natAbs:ℝ) := by
  have hf : (univ.filter (fun j : Word n p => evalWord a j = evalWord a w)) =
      univ.filter (fun j : Word n p => indexOf b j = indexOf b w) := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    have e : evalWord a j = evalWord a w ↔ evalWord (coords b) j = evalWord (coords b) w :=
      ⟨keep_word u, keep_word v⟩
    simpa only [eval_int,Int.cast_inj] using e
  rw [hf]
  simp only [price_int, ← Int.cast_sum, Complex.norm_intCast]
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  simp [fiber]

lemma word_series (a : Fin n → ℝ) (s : ℝ) (p : ℕ) :
    ‖series (evalWord (p:=p) a) coeff s‖ = ((n:ℝ)^2-height a s^2)^p := by
  unfold evalWord coeff
  rw [← power_expand,deficit,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg,
    Fintype.card_fin]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (height_le _ _) 2)

lemma floor_le_n (a : Fin n → ℝ) : floorVal a ≤ n :=
  (floor_le a 0).trans (by simpa using height_le a 0)

lemma score_lower {b : Fin n → ℤ} {a : Fin n → ℝ}
    (u : Keeps (2*p) a (coords b)) (v : Keeps (2*p) (coords b) a) :
    (score p b:ℝ) ≤ ((n:ℝ)^2 - floorVal a^2)^p := by
  have hb (s : ℝ) : ‖series (evalWord (p:=p) a) coeff s‖ ≤ ((n:ℝ)^2-floorVal a^2)^p := by
    rw [word_series]
    apply pow_le_pow_left₀
    · exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (by simpa [height] using height_le a s) 2)
    · exact sub_le_sub_left (pow_le_pow_left₀ (floor_nonneg _) (floor_le a s) 2) _
  have nw : (univ : Finset (Word n p)).Nonempty := ⟨fun _ => none, mem_univ _⟩
  obtain ⟨w,_,hw⟩ := exists_max_image _ (fun j => (fiber b j).natAbs) nw
  have h : score p b ≤ (fiber b w).natAbs := Finset.sup_le hw
  apply le_trans (Nat.cast_le.mpr h)
  rw [← fiber_eq u v]
  exact coefficient_bound _ _ _ _ hb

lemma score_upper (b : Fin n → ℤ) (t : ℝ) (p : ℕ) :
    ((n:ℝ)^2 - height (coords b) t^2)^p ≤ (2*(p:ℝ)+1)^n * (score p b:ℝ) := by
  classical
  let a := coords b
  let u := evalWord (p:=p) a
  let T := univ.image u
  have part : series u coeff t = ∑ r ∈ T, ∑ j with u j = r, coeff j * E (u j*t) := by
    exact (sum_fiberwise_of_maps_to (s:=univ) (t:=T) (g:=u)
      (fun i _ => mem_image_of_mem u (mem_univ i)) _).symm
  have each (r : ℝ) (hr : r ∈ T) : ‖∑ j with u j = r, coeff j * E (u j*t)‖ ≤ (score p b:ℝ) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    have e : (∑ j with u j = u i, coeff j * E (u j*t)) =
        (∑ j with u j = u i, coeff j) * E (u i*t) := by
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    have k : Keeps (2*p) (coords b) (coords b) := fun _ _ h => h
    rw [e,norm_mul,E_norm,mul_one,fiber_eq k k i]
    exact Nat.cast_le.mpr (le_sup (s:=univ) (f:=fun j => (fiber b j).natAbs) (mem_univ i))
  have card : T.card ≤ (2*p+1)^n := by
    have hc := box_card (Fin n) p
    rw [Fintype.card_fin] at hc
    rw [← hc]
    apply le_trans _ (card_image_le (s:=box (Fin n) p) (f:=fun v => row v a))
    apply card_le_card
    intro w hw
    obtain ⟨f,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨_,total_mem f,rfl⟩
  rw [← word_series,part]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_card_nsmul _ _ _ each)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

#print axioms score_lower
#print axioms score_upper
end
end NewmanGeneral
