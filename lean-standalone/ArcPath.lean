module

public import ArcIBP

@[expose] public section
noncomputable section
namespace NewmanGeneral.Osc
open MeasureTheory Set Real Filter intervalIntegral FiniteWave
open scoped Topology Interval ComplexConjugate

abbrev Signal := ℕ → ℝ → ℂ
def toneAt (k : ℤ) (t : ℝ) := turn (-(k:ℝ)*t)
def moment (a b : ℝ) (F : ℝ → ℂ) (k : ℤ) := ∫ t in a..b, toneAt k t * F t
def flux (o : Outer) (t x : ℝ) (F : Signal) :=
  F o.m t * toneAt o.k t / o.V x
def remnant (a b u v : ℝ) (F : Signal) (o : Outer) :=
  (o.D:ℂ)*((o.D:ℂ)*moment a b (F o.m) o.k - (flux o b v F - flux o a u F))

def Band (τ : ℝ) (z : ℂ) := 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+τ

structure Path (τ a b u v : ℝ) (F : Signal) : Prop where
  cont : ∀ m, Continuous (F m)
  size : ∀ m t, t ∈ Set.uIcc a b → Band τ (F m t)
  outer : ∃ C : ℝ, 0 ≤ C ∧ ∀ o, ‖remnant a b u v F o‖ ≤ C

variable {a b c u v z τ : ℝ} {F G : Signal}

lemma Path.reverse (h : Path τ a b u v F) : Path τ b a v u F := by
  obtain ⟨C,hC,bd⟩ := h.outer
  refine ⟨h.cont,fun m t ht => h.size m t (by rwa [uIcc_comm]),C,hC,fun o => ?_⟩
  have e : remnant b a v u F o = -remnant a b u v F o := by
    unfold remnant moment;rw [integral_symm];ring
  rw [e,norm_neg];exact bd o

lemma moment_congr {f g : ℝ → ℂ} (e : ∀ x ∈ Set.uIcc a b, f x = g x) (k : ℤ) :
    moment a b f k = moment a b g k :=
  intervalIntegral.integral_congr fun t ht => congrArg (toneAt k t * ·) (e t ht)
lemma moment_add {f : ℝ → ℂ} (cont : Continuous f) (a b c : ℝ) (k : ℤ) :
    moment a b f k + moment b c f k = moment a c f k := by
  have hc : Continuous (fun t => toneAt k t * f t) :=
    (turn_cont.comp (by fun_prop : Continuous (fun t : ℝ => -(k:ℝ)*t))).mul cont
  exact integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

lemma Path.join (h : Path τ a b u v F) (g : Path τ b c v z G)
    (ab : a ≤ b) (bc : b ≤ c) (fit : ∀ m,F m b = G m b) :
    ∃ U, Path τ a c u z U ∧ (∀ m,U m a = F m a) ∧ (∀ m,U m c = G m c) ∧
      ∀ m k, moment a c (U m) k = moment a b (F m) k + moment b c (G m) k := by
  let U : Signal := fun m t => if t≤b then F m t else G m t
  have l (m t) (ht : t ≤ b) : U m t = F m t := ite_eq_left ht
  have r (m t) (ht : b ≤ t) : U m t = G m t := by
    rcases ht.eq_or_lt with e|e
    · subst t;rw [l m b le_rfl,fit]
    exact ite_eq_right e.not_ge
  have cnt (m) : Continuous (U m) :=
    Continuous.if_le (h.cont m) (g.cont m) continuous_id continuous_const
      (fun t e => by change t=b at e;rw [e,fit])
  have eq (m k) : moment a c (U m) k = moment a b (F m) k + moment b c (G m) k := by
    rw [← moment_add (cnt m) a b c k]
    congr 1
    · apply moment_congr;rw [uIcc_of_le ab];exact fun t ht => l _ _ ht.2
    · apply moment_congr;rw [uIcc_of_le bc];exact fun t ht => r _ _ ht.1
  refine ⟨U,⟨cnt,?_,?_⟩,fun m => l m a ab,fun m => r m c bc,eq⟩
  · intro m t ht
    rw [uIcc_of_le (ab.trans bc)] at ht
    rcases le_total t b with w|w
    · rw [l m t w]
      exact h.size _ _ (by rw [uIcc_of_le ab];exact ⟨ht.1,w⟩)
    rw [r m t w]
    exact g.size _ _ (by rw [uIcc_of_le bc];exact ⟨w,ht.2⟩)
  obtain ⟨A,ap,ha⟩ := h.outer
  obtain ⟨B,bp,hb⟩ := g.outer
  refine ⟨A+B,add_nonneg ap bp,fun o => ?_⟩
  have e : remnant a c u z U o = remnant a b u v F o + remnant b c v z G o := by
    unfold remnant flux
    rw [eq,r _ c bc,l _ a ab,fit];ring
  rw [e];exact (norm_add_le _ _).trans (add_le_add (ha _) (hb _))

def reflect (F : Signal) : Signal := fun m t => conj (F m (-t))
lemma reflect_turn (k : ℤ) (t : ℝ) : toneAt k t = conj (toneAt k (-t)) := by
  unfold toneAt;rw [← turn_neg]; congr 1;ring

lemma moment_reflect (a b : ℝ) (F : Signal) (m : ℕ) (k : ℤ) :
    moment (-b) (-a) (reflect F m) k = conj (moment a b (F m) k) := by
  unfold moment reflect
  have e (t : ℝ) : toneAt k t * conj (F m (-t)) = conj (toneAt k (-t)*F m (-t)) := by
    rw [map_mul,← reflect_turn]
  simp_rw [e]
  rw [integral_comp_neg (fun x => conj (toneAt k x*F m x)),neg_neg,neg_neg]
  simp only [intervalIntegral,integral_conj,map_sub]

lemma Path.mirror (h : Path τ a b u v F) : Path τ (-b) (-a) v u (reflect F) := by
  obtain ⟨C,cp,hc⟩ := h.outer
  refine ⟨fun m => (Complex.continuous_conj.comp ((h.cont m).comp continuous_neg)),?_,C,cp,?_⟩
  · intro m t ht
    have e : -t ∈ Set.uIcc a b := by
      rw [mem_uIcc] at *;rcases ht with ht|ht
      · left;constructor <;> linarith [ht.1,ht.2]
      right;constructor <;> linarith [ht.1,ht.2]
    simpa [reflect,Band] using h.size m (-t) e
  intro o
  have flip (x t : ℝ) : flux o (-t) x (reflect F) = -conj (flux o t x F) := by
    unfold flux reflect; rw [neg_neg,map_div₀,map_mul,o.neg,reflect_turn o.k (-t),neg_neg]
    ring
  have e : remnant (-b) (-a) v u (reflect F) o = conj (remnant a b u v F o) := by
    unfold remnant
    rw [moment_reflect,flip,flip,map_mul,map_sub,map_mul,map_sub,Complex.conj_ofReal];ring
  rw [e,Complex.norm_conj];exact hc _
#print axioms Path.join
#print axioms Path.mirror

end NewmanGeneral.Osc

