module

public import Rounding
public import Exponent

@[expose] public section
noncomputable section
namespace NewmanGeneral
open Finset Filter Real Topology

def mesh (J : ℕ) (j : Fin J) := E (j.val*(2*π/J))

lemma mesh_cover {J : ℕ} (jp : 0 < J) (small : 2*π/(J:ℝ) ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ j : Fin J, ‖z - mesh J j‖ ≤ 4*π/(J:ℝ) := by
  obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff z).mp hz
  change E t = z at ht
  let y := t/(2*π)
  let r := Int.fract y
  let h := 2*π/(J:ℝ)
  have jr : (0:ℝ)<J := by positivity
  have hr : 0 < h := by unfold h;positivity
  have z0 : E (r*(2*π)) = z := by
    have pr : E ((⌊y⌋:ℝ)*(2*π)) = 1 := by
      unfold E
      convert Complex.exp_int_mul_two_pi_mul_I ⌊y⌋ using 2
      push_cast;ring
    have e : t = r*(2*π)+(⌊y⌋:ℝ)*(2*π) := by
      rw [← add_mul,add_comm,show (⌊y⌋:ℝ)+r=y from Int.floor_add_fract y]
      exact (div_mul_cancel₀ _ (show (2:ℝ)*π≠0 by positivity)).symm
    rw [e,E_add,pr,mul_one] at ht
    exact ht
  have rp : 0 ≤ r := Int.fract_nonneg _
  let m := ⌊r*J⌋₊
  have m0 : (m:ℝ) ≤ r*J := Nat.floor_le (by positivity)
  have m1 : r*J < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have mj : m < J := by
    have e := lt_of_le_of_lt m0 (mul_lt_mul_of_pos_right (show r < 1 from Int.fract_lt_one y) jr)
    rw [one_mul] at e
    exact_mod_cast e
  let d := r*(2*π) - m*h
  have di : 0 ≤ d ∧ d ≤ h := by
    have ee : r*(2*π) = r*J*h := by unfold h;field_simp
    unfold d
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right m0 hr.le,mul_le_mul_of_nonneg_right m1.le hr.le]
  have en : ‖(d:ℂ)*Complex.I‖ = d := by simp [abs_of_nonneg di.1]
  have be := Complex.norm_exp_sub_one_le (x:=(d:ℂ)*Complex.I) (by rw [en]; exact di.2.trans small)
  rw [en] at be
  change ‖E d-1‖ ≤ 2*d at be
  refine ⟨⟨m,mj⟩,?_⟩
  change ‖z-E (m*h)‖ ≤ _
  rw [show z - E (m*h) = (E d-1)*E (m*h) by
        rw [sub_mul,one_mul,← E_add,show d+m*h=r*(2*π) by unfold d;ring,z0],
      norm_mul,E_norm,mul_one]
  rw [show 4*π/(J:ℝ)=2*h by unfold h;ring]
  linarith [di.2]

lemma pow_lipschitz {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (i : ℕ) :
    ‖z^i-w^i‖ ≤ (i:ℝ)*‖z-w‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show z^(i+1)-w^(i+1)=z*(z^i-w^i)+(z-w)*w^i by ring]
    apply le_trans (norm_add_le _ _)
    rw [norm_mul,norm_mul,hz,norm_pow,hw,one_pow,mul_one,one_mul,Nat.cast_succ]
    linarith

lemma poly_lipschitz {U : Support} {D : ℕ} (bd : ∀ i ∈ U, i ≤ D)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖poly U z-poly U w‖ ≤ (U.card:ℝ)*D*‖z-w‖ := by
  rw [poly,poly,← sum_sub_distrib,mul_assoc]
  apply le_trans (norm_sum_le _ _)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  exact (pow_lipschitz hz hw i).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast bd i hi) (norm_nonneg _))

/-- Finite deterministic certificate for a uniform bound after rounding. -/
theorem from_mesh {n D J : ℕ} (p : ℕ → ℝ)
    (hp : ∀ i ∈ range (D+1), 0 ≤ p i ∧ p i ≤ 1)
    (size : ∑ i ∈ range (D+1),p i = (n:ℝ)) (nd : n ≤ D+1)
    (jp : 0 < J) (small : 2*π/(J:ℝ) ≤ 1)
    {s E₀ L : ℝ} (sp : 0 < s) (ss : s ≤ 1)
    (cost : Real.exp (s^2*variance p (range (D+1)))*(4*(J:ℝ)) < Real.exp (s*E₀))
    (low : ∀ j, L ≤ ‖meanPoly p (range (D+1)) (mesh J j)‖) :
    L - 3*E₀ - (n:ℝ)*D*(4*π/J) ≤ mu n := by
  have unit (j : Fin J) : ‖mesh J j‖ = 1 := E_norm _
  obtain ⟨R,sub,c,e⟩ := exact_length_round p _ (mesh J) hp unit ⟨0,jp⟩
    (by simp [mesh]) (n:=n) (by rwa [card_range]) size sp ss (by rwa [Fintype.card_fin])
  rw [← c]
  apply lower_mu
  intro z hz
  obtain ⟨j,hj⟩ := mesh_cover jp small hz
  have lip := poly_lipschitz (U:=R) (D:=D) (fun i hi => Nat.le_of_lt_succ (mem_range.mp (sub hi)))
    hz (unit j)
  have b := lip.trans (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [norm_sub_rev] at b
  linarith only [e j,low j,b,norm_sub_norm_le (poly R (mesh J j)) (poly R z)]

#print axioms from_mesh
end NewmanGeneral
