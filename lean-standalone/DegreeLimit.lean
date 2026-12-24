module

public import LinearTransfer
public import Synthesis

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Filter Real

theorem sufficient_density (color : ColorLaw) (synthesis : OrientedSynthesis)
    (D : ℕ → ℕ) (d : Tendsto (fun n : ℕ => (D n:ℝ)/n) atTop atTop) :
    Saturates D := by
  intro x hx
  let c := (max 0 x+1)/2
  have ml : max 0 x < 1 := max_lt zero_lt_one hx
  have cp : 0 < c := by unfold c;linarith [le_max_left (0:ℝ) x]
  have cu : c < 1 := by unfold c;linarith
  have xc : x < c := by unfold c;linarith [le_max_right (0:ℝ) x]
  have hp : 0 < 2*(1-c^2) := by nlinarith
  obtain ⟨Q,hQ⟩ := exists_nat_gt (1/(2*(1-c^2)))
  obtain ⟨q,hq,w⟩ := wave_family synthesis Q
  have qp : 0 < q := by omega
  have h' : 1/(2*(1-c^2)) < q := hQ.trans (by exact_mod_cast hq)
  have h : 2*c^2*q < 2*(q:ℝ)-1 := by rw [div_lt_iff₀ hp] at h';linarith
  obtain ⟨C,hC⟩ := linear_lower qp cp cu.le (wave_bias color qp w cp h) xc
  filter_upwards [hC,d.eventually (eventually_ge_atTop (C:ℝ)),eventually_gt_atTop 0]
    with n ex bd np
  obtain ⟨S,card,deg,low⟩ := ex
  have le : C*n ≤ D n := by exact_mod_cast ((le_div_iff₀ (by positivity)).mp bd)
  exact ⟨S,card,fun j hj => (deg j hj).trans le,low⟩

#print axioms sufficient_density
end NewmanGeneral
