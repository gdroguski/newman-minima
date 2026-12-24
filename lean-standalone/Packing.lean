module

public import SiteParameters
public import Synthesize

@[expose] public section

/-! No continuous spreading, hypergraph matching or distributional hypothesis. -/
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset Seed
open scoped BigOperators Classical

set_option maxHeartbeats 550000 in
theorem finite_density : FeasibleLoad := by
  intro I J fi fj ne a g b K fr gp bp kp room
  let r (i : J) := (dot (a i) g).natAbs
  have rg (i : J) : (r i:ℤ) = |dot (a i) g| := (Int.abs_eq_natAbs _).symm
  have rp (i : J) : 0 < r i := Int.natAbs_pos.mpr (gp i)
  have slack : 2*K*mass r b < 1 := by
    have eq : (fun i => (r i:ℝ)) = fun i => (↑|dot (a i) g|:ℝ) := by
      funext i;rw [← rg];simp
    rw [mass,eq];exact room
  obtain ⟨d,η,dp,yp,cl,loss⟩ := budget_exists r b rp bp kp slack
  let pad := 1+∑ i,r i
  have pe : 0 < pad := by unfold pad;omega
  have pr (i : J) : r i ≤ pad :=
    (single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
  obtain ⟨R,N,Rp,sc⟩ := pads pad yp
  obtain ⟨P,hn,⟨C⟩⟩ := large_chart fr gp N
  obtain ⟨M,mp,pp,bound,small⟩ := sc P hn
  have : NeZero P := ⟨pp.ne'⟩
  have : NeZero M := ⟨mp.ne'⟩
  have : NeZero R := ⟨Rp.ne'⟩
  have : Nonempty (Color b r) := by
    obtain ⟨i⟩ := ne
    exact ⟨⟨⟨i,true,⟨0,rp i⟩⟩,⟨0,order_pos bp i⟩⟩⟩
  have legal := discipline C b r rp pr rg bound
  have sparse := small_margins pe bound b r rp bp small
  obtain ⟨A,count,safe,cap⟩ :=
    extract legal sparse yp.le (fun i => (rates r b rp bp i).1) (fun i => (rates r b rp bp i).2)
      (fun i => (b i:ℝ)*d) (fun i => by positivity) cl (K*d) loss
  refine ⟨P,ZMod P × ZMod P,C.Y,A,d*P,pp,by positivity,?_,safe,?_⟩
  · linarith only [count]
  · intro i s
    rw [← mul_assoc];exact cap i s

theorem allocation : Allocation := amplify finite_density

theorem from_arcs (joined : Joined) : OrientedSynthesis :=
  synthesis allocation joined

#print axioms finite_density
#print axioms allocation
#print axioms from_arcs
end NewmanGeneral.FiniteWave
