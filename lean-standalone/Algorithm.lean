module

public import Scores

@[expose] public section

namespace NewmanGeneral
open Finset Filter
variable {n p q : ℕ} {M : ℝ}

/-- The finite set can be constructed using only integer arithmetic. -/
def candidates (n p : ℕ) : Finset (Fin n → ℤ) :=
  let H := budget n (2*p)
  (Fintype.piFinset (fun _ : Fin n => Icc (-(H:ℤ)) H)).filter
    (fun b => ∀ i j, b i = b j → i = j)

def bestScore (n p : ℕ) : ℕ :=
  if h : (candidates n p).Nonempty then (candidates n p).inf' h (score p) else 0

def grid (n p q : ℕ) : Finset ℕ :=
  (range (n*q+1)).filter (fun k => bestScore n p * (q^2)^p ≤ ((n*q)^2-k^2)^p)

def answer (n p q : ℕ) : ℕ := (grid n p q).sup id

/-- A rational input test with denominators cleared, using ε = 1/q. -/
def powerTest (n q p : ℕ) : Prop :=
  0 < p ∧ (2*p+1)^n * (q^2*(n^2+1))^p < (q^2*(n^2+1)+1)^p

instance (n q p : ℕ) : Decidable (powerTest n q p) := by unfold powerTest;infer_instance

noncomputable section

def Optimal (n : ℕ) (M : ℝ) : Prop :=
  IsGreatest {m : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧ floorVal a = m} M

lemma optimum_exists (n : ℕ) : ∃ M, Optimal n M := by
  obtain ⟨_,m,_,_,_,h⟩ := universal n
  refine ⟨m,?_⟩
  change IsGreatest {y : ℝ | ∃ a : Fin n → ℝ, Function.Injective a ∧ realMin a = y} m at h
  simp only [real_eq] at h
  exact h

lemma Optimal.bounds (h : Optimal n M) : 0 ≤ M ∧ M ≤ n := by
  obtain ⟨a,_,rfl⟩ := h.1
  exact ⟨floor_nonneg _,floor_le_n _⟩

private lemma cand_iff {b : Fin n → ℤ} :
    b ∈ candidates n p ↔ b ∈ box (Fin n) (budget n (2*p)) ∧ Function.Injective (coords b) := by
  rw [candidates,mem_filter]
  refine and_congr ?_ ?_
  · simp only [mem_box,Fintype.mem_piFinset,mem_Icc,abs_le]
  · unfold Function.Injective coords
    simp only [Int.cast_inj]

private lemma exists_cand {a : Fin n → ℝ} (hp : 0 < p) (ha : Function.Injective a) :
    ∃ b ∈ candidates n p, (score p b:ℝ) ≤ ((n:ℝ)^2 - floorVal a ^ 2)^p := by
  obtain ⟨b,hb,u,v⟩ := compress a (2*p)
  rw [Fintype.card_fin] at hb
  exact ⟨b,cand_iff.mpr ⟨hb,v.injective (by omega) ha⟩,score_lower u v⟩

lemma score_upper_inf (b : Fin n → ℤ) (p : ℕ) :
    ((n:ℝ)^2-floorVal (coords b)^2)^p ≤ (2*(p:ℝ)+1)^n * (score p b:ℝ) := by
  let S := Set.range (height (coords b))
  have bd : BddBelow S := by refine ⟨0,?_⟩; rintro _ ⟨t,rfl⟩; exact norm_nonneg _
  obtain ⟨u,_,lim,hu⟩ := exists_seq_tendsto_sInf (Set.range_nonempty _) bd
  apply le_of_tendsto ((tendsto_const_nhds.sub (lim.pow 2)).pow p)
  apply Eventually.of_forall
  intro i
  obtain ⟨t,ht⟩ := hu i
  rw [← ht]
  exact score_upper b t p

/-- Finite integer bound on both sides of the true unbounded optimization problem. -/
theorem bracket (hm : Optimal n M) (hp : 0 < p) :
    (bestScore n p : ℝ) ≤ ((n:ℝ)^2-M^2)^p ∧
    ((n:ℝ)^2-M^2)^p ≤ (2*(p:ℝ)+1)^n*(bestScore n p:ℝ) := by
  obtain ⟨a,ha,ma⟩ := hm.1
  obtain ⟨b,hb,lo⟩ := exists_cand hp ha
  have ne : (candidates n p).Nonempty := ⟨b,hb⟩
  rw [ma] at lo
  unfold bestScore
  rw [dite_eq_left ne]
  refine ⟨le_trans (Nat.cast_le.mpr (inf'_le _ hb)) lo,?_⟩
  obtain ⟨g,hg,e⟩ := exists_mem_eq_inf' ne (score p)
  rw [e]
  apply le_trans _ (score_upper_inf g p)
  apply pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_left₀ hm.bounds.1 hm.bounds.2 2))
  have ge : floorVal (coords g) ≤ M := hm.2 ⟨_,(cand_iff.mp hg).2,rfl⟩
  exact sub_le_sub_left (pow_le_pow_left₀ (floor_nonneg _) ge 2) _

lemma test_iff (hq : 0 < q) :
    powerTest n q p ↔ Enough n p (1/(q:ℝ)) := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  unfold powerTest Enough
  apply and_congr_right
  intro _
  have e : 1 + (1/(q:ℝ))^2/((n:ℝ)^2+1) =
      ((q:ℝ)^2*((n:ℝ)^2+1)+1) / ((q:ℝ)^2*((n:ℝ)^2+1)) := by
    field_simp
  rw [e,div_pow,lt_div_iff₀ (by positivity)]
  norm_cast

theorem test_terminates (n : ℕ) (hq : 0 < q) : ∃ p, powerTest n q p := by
  obtain ⟨p,hp⟩ := enough_exists n (show (0:ℝ)<1/q by positivity)
  exact ⟨p,(test_iff hq).mpr hp⟩

private lemma grid_iff {k : ℕ} (hq : 0 < q) (hk : k ≤ n*q) :
    k ∈ grid n p q ↔ (bestScore n p:ℝ) ≤ ((n:ℝ)^2 - ((k:ℝ)/q)^2)^p := by
  rw [grid,mem_filter,mem_range,and_iff_right (by omega : k < n*q+1)]
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have e : (n:ℝ)^2 - ((k:ℝ)/q)^2 = (((n:ℝ)*q)^2-k^2)/(q:ℝ)^2 := by
    field_simp
  rw [e,div_pow,le_div_iff₀ (by positivity)]
  have hs : k^2 ≤ (n*q)^2 := Nat.pow_le_pow_left hk _
  have hl : (↑(bestScore n p * (q^2)^p):ℝ) ≤ ↑(((n*q)^2-k^2)^p) ↔
      bestScore n p * (q^2)^p ≤ ((n*q)^2-k^2)^p := Nat.cast_le
  rw [← hl,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hs]
  push_cast
  rfl

private theorem close_bound {x y ε : ℝ} (hp : Enough n p ε)
    (hy : 0 ≤ y) (hx : x ≤ n) (he : 0 < ε)
    (h : ((n:ℝ)^2-y^2)^p ≤ (2*(p:ℝ)+1)^n * ((n:ℝ)^2-x^2)^p) : x ≤ y+ε := by
  by_contra! hlt
  let X := (n:ℝ)^2 - x^2
  let Y := (n:ℝ)^2 - y^2
  let r := 1+ε^2/((n:ℝ)^2+1)
  have xp : 0 ≤ x := by linarith
  have pos : 0 ≤ X := sub_nonneg.mpr (pow_le_pow_left₀ xp hx 2)
  have gap : X + ε^2 < Y := by unfold X Y; nlinarith
  have dl : r * X < Y := by
    apply lt_of_le_of_lt _ gap
    unfold r
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    apply add_le_add_right
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2+1)).mpr
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold X; linarith [sq_nonneg x]
  have rp : 0 ≤ r := by unfold r; positivity
  have step := pow_lt_pow_left₀ dl (mul_nonneg rp pos) hp.1.ne'
  rw [mul_pow] at step
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_right hp.2.le (pow_nonneg pos p)))) step

theorem certified (hm : Optimal n M) (hq : 0 < q) (test : powerTest n q p) :
    |(answer n p q : ℝ)/q - M| ≤ 1/(q:ℝ) := by
  have hp := (test_iff hq).mp test
  obtain ⟨low,hi⟩ := bracket hm hp.1
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  let j := ⌊M*(q:ℝ)⌋₊
  have hj : (j:ℝ) ≤ M*q := Nat.floor_le (mul_nonneg hm.bounds.1 qp.le)
  have jn : j ≤ n*q := by
    have := hj.trans (mul_le_mul_of_nonneg_right hm.bounds.2 qp.le)
    exact_mod_cast this
  have jm : j ∈ grid n p q := by
    apply (grid_iff hq jn).mpr
    apply le_trans low
    refine pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_left₀ hm.bounds.1 hm.bounds.2 2)) ?_ _
    exact sub_le_sub_left (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ qp).mpr hj) 2) _
  let k := answer n p q
  have jk : j ≤ k := le_sup (f:=id) jm
  have km : k ∈ grid n p q := by
    obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup (grid n p q) ⟨j,jm⟩ id
    exact (show k = i from eq).symm ▸ hi
  have kn : k ≤ n*q := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp km).1)
  have hkn : (k:ℝ)/q ≤ n := (div_le_iff₀ qp).mpr (by exact_mod_cast kn)
  have upper := close_bound hp hm.bounds.1 hkn (by positivity)
    (hi.trans (mul_le_mul_of_nonneg_left ((grid_iff hq kn).mp km) (by positivity)))
  change |(k:ℝ)/q-M| ≤ _
  rw [abs_le]
  refine ⟨?_,by linarith⟩
  have hj' : M*q < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have jk' : (j:ℝ) ≤ k := by exact_mod_cast jk
  field_simp
  linarith

#print axioms bracket
#print axioms test_terminates
#print axioms certified
#check certified
end
end NewmanGeneral
