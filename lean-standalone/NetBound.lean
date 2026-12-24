module

public import Rare
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace NewmanGeneral
open Finset Real Filter Complex
noncomputable section

def net (m : ℕ) := mesh (256*m)

lemma grid_lift {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ) (r : ℝ)
    (bound : ∀ j, ‖meanPoly f (range m) (net m j)‖ ≤ r) :
    ∀ z : ℂ, ‖z‖=1 → ‖meanPoly f (range m) z‖ ≤ 2*r := by
  let F (z : ℂ) := ‖meanPoly f (range m) z‖
  have hc : Continuous F := by unfold F meanPoly;fun_prop
  have ne : (Metric.sphere (0:ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨x,hx,max⟩ := (isCompact_sphere _ _).exists_isMaxOn ne hc.continuousOn
  have ms (x : ℂ) : x ∈ Metric.sphere (0:ℂ) 1 ↔ ‖x‖ = 1 := by rw [Metric.mem_sphere,dist_zero_right]
  have bd (z : ℂ) (hz : ‖z‖=1) : F z ≤ F x := max ((ms z).mpr hz)
  have np : 0 < 256*m := by omega
  have mp : (2:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨j,hj⟩ := mesh_cover np (by
    rw [div_le_iff₀ (by positivity)];push_cast;linarith [Real.pi_lt_four]) ((ms _).mp hx)
  let y := net m j
  have hy : ‖y‖=1 := E_norm _
  have mx : 0 ≤ F x := norm_nonneg _
  have ub : ∀ z : ℂ, ‖z‖=1 → ‖meanPoly f (range (m-1+1)) z‖ ≤ F x := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact bd
  have v := poly_variation (by omega : 0 < m-1) f mx ub y x hy ((ms _).mp hx)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at v
  have rad : Real.exp 1 * (↑(m-1:ℕ):ℝ) * (4*π/↑(256*m:ℕ)) ≤ 1/2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    field_simp
    nlinarith [Real.exp_one_lt_three,Real.pi_lt_four,Real.exp_pos 1,Real.pi_pos,
      mul_le_mul_of_nonneg_right
        (mul_le_mul Real.exp_one_lt_three.le Real.pi_lt_four.le Real.pi_pos.le (by norm_num))
        (sub_nonneg.mpr (by linarith : 1 ≤ (m:ℝ)))]
  have vv : F x-F y ≤ F x*(1/2) := by
    apply (norm_sub_norm_le _ _).trans (v.trans _)
    apply le_trans (mul_le_mul_of_nonneg_left hj (by positivity))
    linarith only [mul_le_mul_of_nonneg_left rad mx]
  intro z hz
  have uy : F y ≤ r := bound _
  exact (bd z hz).trans (by linarith)

def Test (m : ℕ) := Option (Fin (256*m) × Bool)

instance (m : ℕ) : Fintype (Test m) := by unfold Test;infer_instance

def probe (m : ℕ) (d : ℕ → ℝ) (i : ℕ) : Test m → ℝ
  | none => 1
  | some (j,true) => d i * (net m j ^ i).re
  | some (j,false) => d i * (net m j ^ i).im

lemma near_integer_round {m : ℕ} (hm : 2 ≤ m) (color : ColorLaw)
    (p d : ℕ → ℝ) (hp : ∀ i ∈ range m, 0 ≤ p i ∧ p i ≤ 1)
    (hd : ∀ i, |d i| ≤ 1)
    {r L : ℝ} (rp : 0 < r) (ru : r ≤ 1/4) (lp : 0 ≤ L)
    (small : ∑ i ∈ range m, p i ≤ r^2*m) (big : 1 ≤ r*m)
    (cost : (513*(m:ℝ))*Real.exp (-L^2/196) ≤ r*m/16)
    (slack : (L+30)*Real.sqrt m ≤ r*m) :
    ∃ z : ℕ → ℝ, (∀ i, z i = 0 ∨ z i = 1) ∧
      ∀ w : ℂ, ‖w‖=1 →
        ‖meanPoly (fun i => (z i-p i)*d i) (range m) w‖ ≤
          4*(r+2*Real.sqrt r)*(L+30)*Real.sqrt m := by
  have a (i : ℕ) (j : Fin (256*m)) : ‖net m j ^ i‖ = 1 := by rw [norm_pow,net,mesh,E_norm,one_pow]
  have hg (i : ℕ) (t : Test m) : |probe m d i t| ≤ 1 := by
    rcases t with _|⟨j,b⟩
    · simp [probe]
    cases b
    · rw [probe,abs_mul]
      exact (mul_le_mul (hd i) ((abs_im_le_norm _).trans (a i j).le) (abs_nonneg _) zero_le_one).trans (by norm_num)
    · rw [probe,abs_mul]
      exact (mul_le_mul (hd i) ((abs_re_le_norm _).trans (a i j).le) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have card : (Fintype.card (Test m):ℝ) ≤ 513*m := by
    unfold Test
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast;linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
  obtain ⟨z,sz,hz⟩ := rare_round color (probe m d) (show Test m from none) (by intro i;rfl) hg
    (range m) p hp rp ru lp (by rwa [card_range]) (by rwa [card_range])
    (by rw [card_range];exact (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le).trans cost)
    (by rwa [card_range])
  simp only [card_range] at hz
  let C := (r+2*Real.sqrt r)*(L+30)*Real.sqrt m
  refine ⟨z,sz,?_⟩
  rw [show 4*(r+2*Real.sqrt r)*(L+30)*Real.sqrt m=2*(C+C) by unfold C;ring]
  apply grid_lift hm
  intro j
  apply le_trans (norm_le_abs_re_add_abs_im _)
  have u := hz (some (j,true))
  have v := hz (some (j,false))
  unfold C
  simp only [meanPoly,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,probe,mul_assoc] at u v ⊢
  exact add_le_add u v

#print axioms near_integer_round
end
end NewmanGeneral
