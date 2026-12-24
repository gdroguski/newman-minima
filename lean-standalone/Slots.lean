module

public import Lifts

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset Seed
variable {I J : Type} [Fintype I] [Fintype J]

/-- At the coarse scale a type may reuse its own site. Each reuse consumes one label. -/
def Slots {H : ℕ} (a : J → I → ℤ) (g : I → ℤ) (p : J → ℕ) (P : ℕ)
    (Y : Fin H → I → ℤ) (m : J → Fin H → ℤ) : Prop :=
  ∀ (i j : J) (h k : Fin H) (σ z : ℤ), (σ = 1 ∨ σ = -1) →
    2*|dot (a i) (Y h)-σ*dot (a j) (Y k)-P*z| < |dot (a i) g| + |dot (a j) g| →
    σ = 1 ∧ i = j ∧ dot (a i) (Y h)-dot (a j) (Y k)=P*z ∧
    ((p i:ℤ) ∣ (z+m i h-m i k) → h=k)

/-- Separation on the circle, in turns. Indices l and u enumerate equal translates. -/
def Room {H : ℕ} (n : J → ℕ) (w : J → ℝ) (T : J → Fin H → ℝ) : Prop :=
  ∀ (i j : J) (h k : Fin H) (l u : ℕ), l < n i → u < n j →
    ∀ (σ z : ℤ), (σ = 1 ∨ σ = -1) →
      2*H*|T i h + (l:ℝ)/n i - σ*(T j k + (u:ℝ)/n j) - z| < w i + w j →
      σ=1 ∧ i=j ∧ h=k ∧ l=u

omit [Fintype I] [Fintype J] in
lemma residue_uniqueness {n l u : ℕ} (hl : l<n) (hu : u<n)
    (h : (n:ℤ) ∣ (l:ℤ)-u) : l=u := by
  have t := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega

variable [DecidableEq J]

def wide (a : J → I → ℤ) (p : J → ℕ) (P : ℕ) (Z : I → ℤ) (i : J) (l : ℕ) :=
  dot (a i) Z + P*(p i:ℤ)*l

omit [DecidableEq J] in
lemma shift_dot (a y v : I → ℤ) (P : ℕ) :
    dot a (fun x => y x + P*v x) = dot a y + P*dot a v := by
  simp only [dot, mul_add, sum_add_distrib, mul_sum,mul_left_comm]

theorem separate_int {H P : ℕ} (hP : 0 < P) {a : J → I → ℤ} {g : I → ℤ}
    {p : J → ℕ} (pos : ∀ i, 0 < p i) {Y : Fin H → I → ℤ} {m : J → Fin H → ℤ}
    (slots : Slots a g p P Y m) (cop : compatible p) (ok : ∀ i, IsCoprime (dot (a i) g) (p i:ℤ)) :
    ∃ Z : Fin H → I → ℤ, ∀ (i j : J) (h k : Fin H) (l u : ℕ), l < order p i → u < order p j →
      ∀ σ z : ℤ, (σ=1 ∨ σ= -1) →
        2*|wide a p P (Z h) i l - σ*wide a p P (Z k) j u - P*(total p:ℤ)*z| <
          |dot (a i) g| + |dot (a j) g| → σ=1 ∧ i=j ∧ h=k ∧ l=u := by
  choose v hv using (fun h => lift_labels cop ok (fun i => m i h))
  let Z (h : Fin H) (t : I) := Y h t + P*v h t
  refine ⟨Z,?_⟩
  intro i j h k l u hl hu σ z sg overlap
  let d := (total p:ℤ)*z - (dot (a i) (v h)+(p i:ℤ)*l) + σ*(dot (a j) (v k)+(p j:ℤ)*u)
  have ex : wide a p P (Z h) i l - σ*wide a p P (Z k) j u - P*(total p:ℤ)*z =
      dot (a i) (Y h) - σ * dot (a j) (Y k) - P*d := by
    unfold wide Z d; rw [shift_dot,shift_dot]; ring
  rw [ex] at overlap
  obtain ⟨rfl,rfl,eq,hk⟩ := slots i j h k σ d sg overlap
  obtain ⟨s,hs⟩ := hv h i
  obtain ⟨t,ht⟩ := hv k i
  have q : (order p i:ℤ)*p i = total p := by exact_mod_cast order_mul p i
  have same : h = k := by
    apply hk
    refine ⟨(order p i:ℤ)*z-l+u-s+t,?_⟩
    unfold d
    linear_combination -hs + ht - z*q
  subst k
  rw [sub_self] at eq
  have dz : d = 0 := (mul_eq_zero.mp eq.symm).resolve_left (by positivity)
  have hi : (p i:ℤ) ≠ 0 := by exact_mod_cast (pos i).ne'
  refine ⟨rfl,rfl,rfl,residue_uniqueness hl hu ⟨z,?_⟩⟩
  apply mul_left_cancel₀ hi
  unfold d at dz
  linear_combination -dz - z*q

#print axioms separate_int
end NewmanGeneral.FiniteWave
