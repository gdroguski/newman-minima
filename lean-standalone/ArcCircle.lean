module

public import ArcPath
public import RealSection

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

lemma turn_int (n : ℤ) : turn n = 1 := by
  unfold turn E
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast;ring
lemma turn_shift (t : ℝ) (n : ℤ) : turn (t+n) = turn t := by rw [turn_add,turn_int,mul_one]

lemma folded {τ v : ℝ} {F : Signal} (p : Path τ 0 (1/2) v v F)
    (start : ∀ m,F m 0 = 1) (finish : ∀ m,F m (1/2) = 1) :
    ∃ (U : ℕ → UC) (C : ℝ), 0 ≤ C ∧
      (∀ m x,U m (-x) = conj (U m x)) ∧ (∀ m x, Band τ (U m x)) ∧
      (∀ m k, fourierCoeff (U m) k = moment 0 (1/2) (F m) k + conj (moment 0 (1/2) (F m) k)) ∧
      ∀ m, 0 < m → exterior (U m) m C := by
  let L : ℝ := -(1/2)
  have ex : L+1=1/2 := by unfold L;ring
  have neg : L < 0 := by unfold L;norm_num
  have right : (0:ℝ) < 1/2 := by norm_num
  let V : Signal := fun m t => if t ≤ 0 then conj (F m (-t)) else F m t
  have r (m t) (h : 0 ≤ t) : V m t = F m t := by
    rcases h.eq_or_lt with e|e
    · subst t;simp [V,start]
    exact ite_eq_right e.not_ge
  have l (m t) (h : t ≤ 0) : V m t = reflect F m t := ite_eq_left h
  have seam (m) : V m L = V m (L+1) := by
    rw [ex,l _ _ neg.le,r _ _ right.le,reflect,show -L = 1/2 by unfold L;ring,finish,map_one]
  have c (m) : Continuous (V m) := Continuous.if_le (p.mirror.cont m) (p.cont m)
    continuous_id continuous_const (fun t e => by change t = 0 at e;subst t;simp [start])
  let U (m : ℕ) : UC := ⟨AddCircle.liftIco 1 L (V m),
    AddCircle.liftIco_continuous (seam m) (c m).continuousOn⟩
  have eval (m : ℕ) (t : ℝ) (ht : t ∈ Icc L (1/2)) : U m t = V m t := by
    rcases ht.2.eq_or_lt with e|e
    · have h : t=L+1 := e.trans ex.symm
      rw [h,AddCircle.coe_add_period,← seam m]
      exact AddCircle.liftIco_coe_apply (p:=1) (a:=L) (f:=V m) ⟨le_rfl,by linarith⟩
    exact AddCircle.liftIco_coe_apply (p:=1) (a:=L) (f:=V m) ⟨ht.1,e.trans_eq ex.symm⟩
  have rep (x : AddCircle (1:ℝ)) : ∃ t : ℝ, t ∈ Icc L (1/2) ∧ (t:AddCircle (1:ℝ)) = x := by
    refine ⟨(AddCircle.equivIco 1 L x).val,?_,AddCircle.coe_equivIco⟩
    rw [← ex]; exact Ico_subset_Icc_self (AddCircle.equivIco 1 L x).property
  have formula (m : ℕ) (k : ℤ) :
      fourierCoeff (U m) k = moment 0 (1/2) (F m) k + conj (moment 0 (1/2) (F m) k) := by
    have e : fourierCoeff (U m) k = moment L (1/2) (V m) k := by
      rw [fourierCoeff_eq_intervalIntegral _ _ L,ex,div_one,one_smul]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (neg.le.trans right.le)]
      intro t ht
      dsimp only
      rw [smul_eq_mul,eval _ _ ht,fourier_coe_apply,toneAt,turn,E]
      push_cast;congr 2;ring
    rw [e,← moment_add (c m) L 0 (1/2) k,add_comm]
    congr 1
    · apply moment_congr;rw [uIcc_of_le right.le]; exact fun t ht => r m t ht.1
    · rw [← moment_reflect,neg_zero]
      apply moment_congr;rw [uIcc_of_le neg.le];exact fun t ht => l m t ht.2
  obtain ⟨C,cp,hc⟩ := p.outer
  refine ⟨U,C+C,by positivity,?_,?_,formula,?_⟩
  · intro m x
    obtain ⟨t,ht,rfl⟩ := rep x
    have hn : -t ∈ Icc L (1/2) := by unfold L at *; constructor <;> linarith [ht.1,ht.2]
    rw [← AddCircle.coe_neg,eval _ _ hn,eval _ _ ht]
    rcases le_total 0 t with d|d
    · rw [r _ _ d,l _ _ (by linarith),reflect,neg_neg]
    rw [r _ _ (by linarith),l _ _ d,reflect,starRingEnd_self_apply]
  · intro m x
    obtain ⟨t,ht,rfl⟩ := rep x
    rw [eval _ _ ht]
    rcases le_total 0 t with d|d
    · rw [r _ _ d]
      exact p.size m t (by rw [uIcc_of_le right.le]; exact ⟨d,ht.2⟩)
    rw [l _ _ d,reflect]
    have hn : -t ∈ Set.uIcc (0:ℝ) (1/2) := by
      rw [uIcc_of_le right.le];unfold L at ht;constructor <;> linarith [ht.1]
    simpa [Band] using p.size m _ hn
  intro m mp k hk
  let o : Outer := ⟨m,k,mp,hk⟩
  have zero : ∀ t, t = 0 ∨ t = (1/2:ℝ) → conj (flux o t v F) = -flux o t v F := by
    intro t ht
    have f : F o.m t = 1 := by rcases ht with rfl|rfl;exact start _;exact finish _
    have real : conj (toneAt o.k t) = toneAt o.k t := by
      unfold toneAt;rw [← turn_neg]
      rcases ht with e|e
      · rw [e];simp
      rw [e,show -(-(o.k:ℝ)*(1/2)) = -(o.k:ℝ)*(1/2)+o.k by ring,turn_shift]
    unfold flux;rw [f,one_mul,map_div₀,o.neg,real];ring
  have eq : (o.D:ℂ)^2 * fourierCoeff (U m) k =
      remnant 0 (1/2) v v F o + conj (remnant 0 (1/2) v v F o) := by
    rw [formula]
    unfold remnant
    rw [map_mul,map_sub,map_mul,map_sub,Complex.conj_ofReal,zero _ (Or.inr rfl),zero _ (Or.inl rfl)]
    change (o.D:ℂ)^2 * (moment 0 (1/2) (F o.m) o.k + conj (moment 0 (1/2) (F o.m) o.k)) = _
    ring
  have dp := o.dp
  change _ ≤ (C+C)/o.D^2
  rw [le_div_iff₀ (by positivity),mul_comm]
  have t := (norm_add_le (remnant 0 (1/2) v v F o) (conj (remnant 0 (1/2) v v F o)))
  rw [← eq,Complex.norm_conj,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] at t
  exact t.trans (add_le_add (hc _) (hc _))
#print axioms folded

end NewmanGeneral.Osc

