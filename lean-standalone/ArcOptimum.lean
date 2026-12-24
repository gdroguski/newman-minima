module

public import ArcClose

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

/-- The minimum over the whole circle. -/
def circleFloor (S : Finset ℕ) :=
  ⨅ z : {z : ℂ // ‖z‖ = 1}, ‖∑ j ∈ S, z.val ^ j‖

theorem floor_le_mu (S : Finset ℕ) : circleFloor S ≤ mu S.card := by
  apply lower_mu
  intro z hz
  exact ciInf_le (f:=fun z : {z : ℂ // ‖z‖=1} => ‖∑ j ∈ S, z.val ^ j‖)
    ⟨0,by rintro _ ⟨y,rfl⟩;exact norm_nonneg _⟩ ⟨z,hz⟩

theorem optimum (n : ℕ) :
    IsGreatest {r : ℝ | ∃ S : Finset ℕ,S.card=n ∧ circleFloor S=r} (mu n) := by
  constructor
  · obtain ⟨S,hs,h⟩ := mu_support n
    refine ⟨S,hs,le_antisymm (hs ▸ floor_le_mu S) ?_⟩
    have : Nonempty {z : ℂ // ‖z‖=1} := ⟨⟨1,by simp⟩⟩
    exact le_ciInf (fun z => h z.val z.property)
  · rintro _ ⟨S,hS,rfl⟩
    rw [← hS]; exact floor_le_mu S

theorem natural_optimum (n : ℕ) :
    sSup {r : ℝ | ∃ S : Finset ℕ,S.card=n ∧
      (⨅ z : {z : ℂ // ‖z‖=1}, ‖∑ j ∈ S,z.val^j‖) = r} = mu n :=
  (optimum n).csSup_eq

#print axioms natural_optimum

end NewmanGeneral.Osc

