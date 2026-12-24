module

public import Blocks
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Complex
open scoped ComplexConjugate

/-- A seed of length 4d. -/
def seed (d : ℕ) : Support := insert (4*d) (range (4*d-1))

lemma seed_size {d : ℕ} (h : 0 < d) : (seed d).card = 4*d := by
  rw [seed,card_insert_of_notMem (by simp),card_range];omega

lemma seed_ne {d : ℕ} (h : 0 < d) {z : ℂ} (hz : ‖z‖=1) : poly (seed d) z ≠ 0 := by
  intro zero
  have ne : z ≠ 1 := by
    intro e
    rw [e] at zero
    simp [poly,seed_size h,h.ne'] at zero
  have norm : z*conj z = 1 := by rw [mul_conj,normSq_eq_norm_sq,hz];norm_num
  have eq : z^(4*d) * (z + conj z - 1) = 1 := by
    rw [poly,seed,sum_insert (by simp)] at zero
    have e := congrArg (fun t : ℂ => t*(1-z)) zero
    rw [add_mul,geom_sum_mul_neg,zero_mul] at e
    have repl : z^(4*d) * conj z = z^(4*d-1) := by
      conv => lhs; lhs; arg 2; rw [show 4*d = 4*d-1+1 by omega]
      rw [pow_succ,mul_assoc,norm,mul_one]
    linear_combination -e + repl
  rw [add_conj,← ofReal_one,← ofReal_sub] at eq
  have ee := congrArg (fun x : ℂ => ‖x‖) eq
  rw [norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs] at ee
  norm_num at ee
  rcases le_total 0 (2*z.re-1) with l|l
  · rw [abs_of_nonneg l] at ee
    have r : z.re = 1 := by linarith
    have im := sq_norm_sub_sq_re z
    rw [r,hz] at im
    exact ne (Complex.ext r (by rw [one_im];nlinarith))
  · rw [abs_of_nonpos l] at ee
    have r : z.re = 0 := by linarith
    have e := add_conj z
    rw [r,mul_zero,ofReal_zero] at e
    have zz : z^2 = -1 := by linear_combination z*e - norm
    have pow : z^(4*d) = 1 := by
      rw [show 4*d=2*(2*d) by ring,pow_mul,zz,pow_mul];norm_num
    rw [pow,r] at eq
    norm_num at eq

lemma seed_pos {d : ℕ} (h : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ Lower (seed d) c := by
  let f (z : ℂ) := ‖poly (seed d) z‖
  have hc : Continuous f := by unfold f poly;fun_prop
  have ne : (Metric.sphere (0:ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨z,hz,hh⟩ := (isCompact_sphere _ _).exists_isMinOn ne hc.continuousOn
  have ms (x : ℂ) : x ∈ Metric.sphere (0:ℂ) 1 ↔ ‖x‖ = 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
  exact ⟨f z,norm_pos_iff.mpr (seed_ne h ((ms z).mp hz)),fun x hx => hh ((ms x).mpr hx)⟩

lemma common_seed (B : ℕ) (bp : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → d ≤ B → Lower (seed d) c := by
  have ex (d : ℕ) : ∃ c : ℝ, 0 < c ∧ (0 < d → Lower (seed d) c) := by
    by_cases h : 0 < d
    · obtain ⟨c,hc,l⟩ := seed_pos h
      exact ⟨c,hc,fun _ => l⟩
    · exact ⟨1,one_pos,fun e => (h e).elim⟩
  choose f hf using ex
  have ne : (Icc 1 B).Nonempty := ⟨B,mem_Icc.mpr ⟨bp,le_rfl⟩⟩
  obtain ⟨m,_,h⟩ := exists_min_image _ f ne
  exact ⟨f m,(hf m).1,fun d dp db z hz =>
    (h d (mem_Icc.mpr ⟨dp,db⟩)).trans ((hf d).2 dp z hz)⟩

/-- Choose the short product length and a seed from one fixed finite set. -/
lemma round_length {q : ℕ} (hq : 1 < q) (L n : ℕ) (hn : 4*q^L*q^L ≤ n) :
    ∃ m d r : ℕ, 0 < d ∧ d ≤ q^(L+1) ∧ r < 4*d*q^m ∧
      n = 4*d*q^m*q^L+r ∧ n < (4*q^L*q^L*q)*q^m := by
  let b := 4*q^L*q^L
  have qp : 0 < q := by omega
  have bp : 0 < b := by unfold b;positivity
  let m := Nat.log q (n/b)
  have nb : 0 < n/b := (Nat.le_div_iff_mul_le bp).mpr (by change 1*b ≤ n;rw [one_mul]; exact hn)
  have lo : q^m*b ≤ n := (Nat.le_div_iff_mul_le bp).mp (Nat.pow_log_le_self _ nb.ne')
  have hi : n < q^(m+1)*b := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_pow_succ_log_self hq _)
  let v := 4*q^m*q^L
  have vp : 0 < v := by unfold v;positivity
  let d := n/v
  have dl : q^L ≤ d := by
    apply (Nat.le_div_iff_mul_le vp).mpr
    rw [show q^L*v = q^m*b by unfold v b;ring]
    exact lo
  have du : d < q^(L+1) := by
    apply (Nat.div_lt_iff_lt_mul vp).mpr
    rw [show q^(L+1)*v = q^(m+1)*b by unfold v b;ring]
    exact hi
  refine ⟨m,d,n%v,(show 0<q^L by positivity).trans_le dl,du.le,?_,?_,?_⟩
  · apply lt_of_lt_of_le (Nat.mod_lt n vp)
    rw [show v = 4*q^L*q^m by unfold v;ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dl)
  · rw [show 4*d*q^m*q^L=v*(n/v) by unfold d v;ring,Nat.div_add_mod]
  · rw [show 4*q^L*q^L*q*q^m=q^(m+1)*b by unfold b;ring]
    exact hi

#print axioms common_seed
#print axioms round_length
end NewmanGeneral
