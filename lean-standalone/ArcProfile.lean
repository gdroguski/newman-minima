module

public import ArcPrimitive

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

structure Profile (H : ℕ) (τ η : ℝ) where
  a : Fin H → ℝ
  b : Fin H → ℝ
  D : ℝ
  p : Fin H → ℝ → ℝ
  W : Fin H → ℝ → ℝ
  Φ : Fin H → ℝ → ℝ
  dp : 0 < D
  cap : 2*H*D < 1
  low : 1-τ ≤ 2*H*D
  ap : ∀ h, 0 < a h
  bu : ∀ h, b h < 1
  ab : ∀ h,a h < b h
  unique : ∀ t h j, t ∈ Icc (a h) (b h) → t ∈ Icc (a j) (b j) → h=j
  pc : ∀ h, Continuous (p h)
  pd : ∀ h, ∃ d : ℝ → ℝ, Continuous d ∧ ∀ t,HasDerivAt (p h) (d t) t
  left : ∀ h, |p h (a h)| ≤ η
  right : ∀ h, |p h (b h)| ≤ η
  small : ∀ h t, t ∈ Icc (a h) (b h) → 0 < p h t ∧ p h t ≤ 1
  wd : ∀ h t,HasDerivAt (W h) (p h t) t
  fd : ∀ h t,HasDerivAt (Φ h) (W h t) t
  start : ∀ h,W h (a h) = -D
  stop : ∀ h,W h (b h) = D

variable {H : ℕ} {τ η : ℝ}

lemma width_choice (hp : 0 < H) (tp : 0 < τ) (tu : τ ≤ 1/4) (ep : 0<η) :
    ∃ (d ρ : ℝ) (N : ℕ), 0<d ∧ 2*H*d < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ η ∧
      1-τ ≤ 2*H*(d*(1-(1-ρ)/(2*(N:ℝ)+1))) := by
  let d := (1-τ/2)/(2*H)
  let ρ := min η 1
  have t : 0<1-τ/2 := by linarith
  have dp : 0<d := div_pos t (by positivity)
  have ex : 2*H*d = 1-τ/2 := mul_div_cancel₀ _ (by positivity : 2*(H:ℝ)≠0)
  have rp : 0<ρ := lt_min ep zero_lt_one
  obtain ⟨N,hN⟩ := exists_nat_gt (2/τ)
  rw [div_lt_iff₀ tp] at hN
  refine ⟨d,ρ,N,dp,by linarith,rp,min_le_right _ _,min_le_left _ _,?_⟩
  rw [← mul_assoc,ex]
  have z : (1-ρ)/(2*(N:ℝ)+1) ≤ τ/2 := by
    rw [div_le_iff₀ (by positivity)];linarith
  nlinarith [mul_le_mul_of_nonneg_left z t.le]

def polyWeight (ρ d c : ℝ) (N : ℕ) (t : ℝ) :=
  1-(1-ρ)*(((t-c)/d)^(2*N))
def polyShift (ρ d c : ℝ) (N : ℕ) (t : ℝ) :=
  t-c-d*(1-ρ)/(2*N+1)*((t-c)/d)^(2*N+1)

lemma poly_weight_der (ρ d c : ℝ) (N : ℕ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t,HasDerivAt (polyWeight ρ d c N) (g t) t := by
  let f (t : ℝ) := -((1-ρ)*((2*N:ℕ)*((t-c)/d)^(2*N-1)*(1/d)))
  refine ⟨f,by unfold f;fun_prop,?_⟩
  intro t
  exact (((((hasDerivAt_id' t).sub_const c).div_const d).pow (2*N)).const_mul (1-ρ)).const_sub 1

lemma poly_shift_der (ρ d c : ℝ) (dp : 0<d) (N : ℕ) (t : ℝ) :
    HasDerivAt (polyShift ρ d c N) (polyWeight ρ d c N t) t := by
  unfold polyShift polyWeight
  convert ((hasDerivAt_id' t).sub_const c).sub
      (((((hasDerivAt_id' t).sub_const c).div_const d).pow (2*N+1)).const_mul
        (d*(1-ρ)/(2*N+1))) using 1
  rw [Nat.add_sub_cancel]
  push_cast; field_simp

lemma poly_good {ρ d c : ℝ} (rp : 0<ρ) (ru : ρ ≤ 1) (dp : 0<d) (N : ℕ)
    (t : ℝ) (ht : t ∈ Icc (c-d) (c+d)) :
    0 < polyWeight ρ d c N t ∧ polyWeight ρ d c N t ≤ 1 := by
  have u : |(t-c)/d| ≤ 1 := by
    rw [abs_div,abs_of_pos dp,div_le_one dp,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have e : ((t-c)/d)^(2*N) ≤ 1 := by
    rw [← Even.pow_abs (even_two_mul N)]
    exact pow_le_one₀ (abs_nonneg _) u
  have m : 0 ≤ ((t-c)/d)^(2*N) := (even_two_mul N).pow_nonneg _
  unfold polyWeight
  constructor <;> nlinarith

#print axioms poly_shift_der

end NewmanGeneral.Osc

