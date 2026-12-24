module

public import Slots

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset Seed
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
lemma cast_dot (a u : I → ℤ) (x : ℝ) :
    phase a (fun i => (u i:ℝ)*x) = (dot a u:ℝ)*x := by
  simp only [phase,dot, Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc]

def speed (a : J → I → ℤ) (g : I → ℤ) (p : J → ℕ) (D : ℝ) (i : J) :=
  (dot (a i) g:ℝ) * (D/total p)

def ctr (a : J → I → ℤ) (p : J → ℕ) (P : ℕ) {H : ℕ} (Z : Fin H → I → ℤ)
    (i : J) (h : Fin H) := (dot (a i) (Z h):ℝ) / (P*(total p:ℝ))

theorem lifted_room {H P : ℕ} (hP : 0 < P) {a : J → I → ℤ} {g : I → ℤ}
    {p : J → ℕ} (pos : ∀ i, 0 < p i) {Y : Fin H → I → ℤ} {m : J → Fin H → ℤ}
    (slots : Slots a g p P Y m) (cop : compatible p) (ok : ∀ i, IsCoprime (dot (a i) g) (p i:ℤ))
    {D : ℝ} (dp : 0 < D) (fit : (P:ℝ)*D < H) :
    ∃ Z : Fin H → I → ℤ,
      Room (order p) (fun i => |speed a g p D i|) (ctr a p P Z) := by
  obtain ⟨Z,hZ⟩ := separate_int hP pos slots cop ok
  have Pp : 0 < (P:ℝ) := by positivity
  have Qp : 0 < (total p:ℝ) := by exact_mod_cast (show 0 < total p from prod_pos fun i _ => pos i)
  have ex (i : J) (h : Fin H) (l : ℕ) :
      ctr a p P Z i h + (l:ℝ)/order p i = (wide a p P (Z h) i l:ℝ) / (P*(total p:ℝ)) := by
    have ns : 0 < (order p i:ℝ) := by exact_mod_cast order_pos pos i
    have e : (order p i:ℝ)*p i = total p := by exact_mod_cast order_mul p i
    unfold ctr wide
    push_cast; field_simp;linear_combination - (P:ℝ)*l*e
  refine ⟨Z,?_⟩
  intro i j h k l u hl hu σ z sg overlap
  apply hZ i j h k l u hl hu σ z sg
  let V := wide a p P (Z h) i l - σ*wide a p P (Z k) j u - P*(total p:ℤ)*z
  have eq :
      ctr a p P Z i h + (l:ℝ)/order p i - σ*(ctr a p P Z j k+(u:ℝ)/order p j) - z =
        (V:ℝ)/(P*(total p:ℝ)) := by
    rw [ex,ex];unfold V;push_cast;field_simp
  have shift (i : J) : |speed a g p D i| = (↑|dot (a i) g|:ℝ)*(D/total p) := by
    rw [speed,abs_mul,abs_of_pos (div_pos dp Qp),Int.cast_abs]
  dsimp only at overlap
  rw [eq,abs_div,abs_of_pos (mul_pos Pp Qp),shift,shift] at overlap
  field_simp at overlap
  have h := mul_le_mul_of_nonneg_right fit.le (abs_nonneg (V:ℝ))
  have b : 2*|(V:ℝ)| < (↑|dot (a i) g|:ℝ)+↑|dot (a j) g| := by
    apply lt_of_mul_lt_mul_left _ (mul_pos Pp dp).le
    linarith only [overlap,h]
  exact_mod_cast b

#print axioms lifted_room
end NewmanGeneral.FiniteWave
