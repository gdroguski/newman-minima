module

public import ArcProfile

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

variable {H : ℕ} {τ η : ℝ}

theorem profile_exists (hp : 0 < H) (tp : 0 < τ) (tu : τ ≤ 1/4) (ep : 0<η) :
    Nonempty (Profile H τ η) := by
  obtain ⟨d,ρ,N,dp,room,rp,ru,re,low⟩ := width_choice hp tp tu ep
  let c (i : Fin H) := (2*(i.val:ℝ)+1)/(2*H)
  let p (i : Fin H) := polyWeight ρ d (c i) N
  let W (i : Fin H) := polyShift ρ d (c i) N
  let Φ (i : Fin H) (x : ℝ) := ∫ t in c i..x,W i t
  let D := d*(1-(1-ρ)/(2*(N:ℝ)+1))
  have pos : 0 < D := pos_of_mul_pos_right
    ((by linarith : 0<1-τ).trans_le low) (by positivity)
  have size : 2*H*D < 1 := by
    have z := div_nonneg (sub_nonneg.mpr ru) (show (0:ℝ) ≤ 2*N+1 by positivity)
    have l : D ≤ d := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*(H:ℝ))).trans_lt room
  have high (i : Fin H) : c i+d < ((i.val:ℝ)+1)/H := by
    unfold c;field_simp;linarith
  have down (i : Fin H) : (i.val:ℝ)/H < c i-d := by
    unfold c;field_simp;linarith
  have a (i : Fin H) : 0<c i-d := lt_of_le_of_lt (by positivity) (down i)
  have b (i : Fin H) : c i+d < 1 :=
    (high i).trans_le ((div_le_one (by positivity)).mpr (by exact_mod_cast i.isLt))
  have uniq (i j : Fin H) (ij : i<j) : c i+d < c j-d := by
    have w : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast ij
    exact (high i).trans ((div_le_div_of_nonneg_right w (by positivity)).trans_lt (down j))
  have X (i : Fin H) : ((c i-d)-c i)/d = -1 := by field_simp;ring
  have Y (i : Fin H) : ((c i+d)-c i)/d = 1 := by field_simp;ring
  have cont (i : Fin H) : Continuous (W i) := by unfold W polyShift;fun_prop
  refine ⟨fun i => c i-d,fun i => c i+d,D,p,W,Φ,pos,size,low,a,b,fun _ => by linarith,
    ?_,fun i => by unfold p polyWeight;fun_prop,fun i => poly_weight_der _ _ _ _,?_,?_,
    fun i => poly_good rp ru dp _,
    fun i => poly_shift_der _ _ _ dp _,fun i => prim_der (cont i) (c i),?_,?_⟩
  · intro t h j hh hj
    rcases lt_trichotomy h j with lt|eq|gt
    · linarith [uniq h j lt,hh.2,hj.1]
    · exact eq
    · linarith [uniq j h gt,hj.2,hh.1]
  · intro i
    unfold p polyWeight
    rw [X,(even_two_mul N).neg_one_pow,mul_one,sub_sub_cancel,abs_of_pos rp];exact re
  · intro i
    unfold p polyWeight
    rw [Y,one_pow,mul_one,sub_sub_cancel,abs_of_pos rp];exact re
  · intro i
    unfold W polyShift D
    rw [X,pow_succ,(even_two_mul N).neg_one_pow];ring
  · intro i
    unfold W polyShift D
    rw [Y,one_pow];ring

#print axioms profile_exists

end NewmanGeneral.Osc

