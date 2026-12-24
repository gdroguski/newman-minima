module

public import Proportions

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Seed Finset Filter Real ZMod

def turn (t : ℝ) := E (2*π*t)

lemma exp_cast {N : ℕ} [NeZero N] (a : ℤ) :
    stdAddChar (a : ZMod N) = turn (a/N) := by
  rw [stdAddChar_coe,turn,E]
  push_cast
  congr 1;ring

lemma phase_sum {N : ℕ} [NeZero N] (c : ℝ) (r : ℤ) (k : ℕ) (x v : ℝ) :
    (∑ l : ZMod N, (c:ℂ)/2 * band (r:ZMod N) l *
      turn (k*(x+(l.val:ℝ)/N)+v)) =
    (c:ℂ)/2 * turn (k*x+v+r*(k:ℝ)^2/N) := by
  have move (l : ZMod N) :
      turn (k*(x+(l.val:ℝ)/N)+v) = stdAddChar (l*(k:ZMod N))*turn (k*x+v) := by
    have eq : stdAddChar (l*(k:ZMod N)) = turn ((l.val:ℝ)*k/N) := by
      simpa using exp_cast (N:=N) ((l.val:ℤ)*k)
    rw [eq,turn,turn,turn,← E_add]
    congr 1;ring
  have ph : chirp (r:ZMod N) k = turn (r*(k:ℝ)^2/N) := by
    unfold chirp
    have e := exp_cast (N:=N) (r*(k:ℤ)^2)
    push_cast at e
    exact e
  calc
    _ = (c:ℂ)/2 * ((∑ l : ZMod N,band (r:ZMod N) l * stdAddChar (l*(k:ZMod N)))*turn (k*x+v)) := by
      rw [sum_mul,mul_sum]
      exact sum_congr rfl fun l _ => by rw [move];ring
    _ = _ := by
      rw [flat_inv,ph,turn,turn,turn,← E_add]
      congr 2;ring

variable {I J : Type} [Fintype I] [Fintype J]

def principal {H : ℕ} (n : J → ℕ) [∀ i, NeZero (n i)]
    (s : J → ℝ) (T : J → Fin H → ℝ) (A : ∀ i, ZMod (n i) → ℂ) (k : ℕ)
    (h : Fin H) (y : ℝ) : ℝ :=
  ∑ i, 2 * (∑ l : ZMod (n i), A i l * turn
    (k * (T i h + (l.val:ℝ)/n i) + s i*y)).re

/-- Only the analysis on a given finite set of disjoint arcs. The centres of
the positive representatives are -(T i h + l/n i). No seed or packing assumption. -/
def Joined : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ τ : ℝ, 0 < τ ∧
  ∀ (J : Type) [Fintype J] (H : ℕ), 0 < H →
  ∀ (n : J → ℕ) [∀ i, NeZero (n i)] (s : J → ℝ)
    (T : J → Fin H → ℝ) (A : ∀ i, ZMod (n i) → ℂ),
    Room n (fun i => |s i|) T →
    (∀ i, s i ≠ 0) →
    1-τ ≤ 2*∑ i, (n i:ℝ)* |s i| →
    2*(∑ i, (n i:ℝ)* |s i|) < 1 →
    (∀ i l, Real.sqrt |s i| ≤ ‖A i l‖ ∧ ‖A i l‖ ≤ (1+τ)*Real.sqrt |s i|) →
    ∀ᶠ m : ℕ in atTop, ∃ f : ℕ → ℝ,
      (∀ k ∈ range m, ∃ (h : Fin H) (y r : ℝ), 0 ≤ r ∧ r ≤ 1 ∧
        |f k - r*principal n s T A k h y| ≤ δ) ∧
      ∀ z : ℂ, ‖z‖=1 → ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 1+δ ∧
        ‖meanPoly f (range m) z - (Real.sqrt m:ℂ)*w‖ ≤ δ*Real.sqrt m

variable [DecidableEq J]

theorem recombine {H : ℕ} (a : J → I → ℤ) (g : I → ℤ) (c : J → ℝ)
    (p : J → ℕ) (pos : ∀ i, 0 < p i) [∀ i, NeZero (order p i)]
    (P : ℕ) (D : ℝ) (Z : Fin H → I → ℤ) (u : I → ℤ) (R : J → ℤ)
    (eq : ∀ i, dot (a i) u = p i * R i) (k : ℕ) (h : Fin H) (y : ℝ) :
    ∃ x : I → ℝ,
    principal (order p) (speed a g p D) (ctr a p P Z)
      (fun i l => (c i:ℂ)/2 * band (R i:ZMod (order p i)) l) k h y = value a c x := by
  let x (t : I) := 2*π*((k:ℝ)*(Z h t:ℝ)/(P*total p) +
    (g t:ℝ)*(D/total p)*y + (u t:ℝ)*(k:ℝ)^2/total p)
  refine ⟨x,?_⟩
  apply sum_congr rfl
  intro i _
  have q : (order p i:ℝ)*p i = total p := by exact_mod_cast order_mul p i
  have ep : (dot (a i) u:ℝ)*(k:ℝ)^2/total p = (R i:ℝ)*(k:ℝ)^2/order p i := by
    have hp : (0:ℝ) < p i := by exact_mod_cast pos i
    rw [eq,← q]
    push_cast;field_simp
  have ph : phase (a i) x = 2*π*(k*ctr a p P Z i h + speed a g p D i*y +
      (R i:ℝ)*(k:ℝ)^2/order p i) := by
    rw [← ep]
    unfold phase ctr speed x dot
    push_cast
    simp only [div_eq_mul_inv]
    simp only [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  rw [phase_sum,ph,turn,E,Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
  ring

#print axioms phase_sum
#print axioms recombine
end NewmanGeneral.FiniteWave
