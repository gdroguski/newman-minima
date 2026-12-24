module

public import Stability

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset
variable {ι : Type} [Fintype ι]
abbrev System (ι : Type) := Finset (ι → ℤ)

def space (S : System ι) : Submodule ℝ (ι → ℝ) where
  carrier := {a | ∀ v ∈ S, row v a = 0}
  zero_mem' := by intro v _; simp [row]
  add_mem' := by
    intro x y hx hy v hv
    have e : row v (x+y) = row v x + row v y := by
      simp only [row,Pi.add_apply, mul_add,sum_add_distrib]
    rw [e,hx _ hv,hy _ hv,add_zero]
  smul_mem' := by
    intro r x hx v hv
    have e : row v (r • x) = r * row v x := by
      simp only [row,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
    rw [e,hx _ hv,mul_zero]

lemma mem_space {S : System ι} {a : ι → ℝ} :
    a ∈ space S ↔ ∀ v ∈ S, row v a = 0 := Iff.rfl

lemma mem_top (a : ι → ℝ) : a ∈ space (∅ : System ι) := by simp [mem_space]
def dim (S : System ι) := Module.finrank ℝ (space S)

lemma split_space (S : System ι) {x : ι → ℝ} (hx : x ∈ space S) {C : ℝ} (lt : floorVal x < C) :
    ∃ T : Finset (System ι), (∀ R ∈ T, dim R < dim S ∧ space R ≤ space S) ∧
      ∀ a ∈ space S, C ≤ floorVal a → ∃ R ∈ T, a ∈ space R := by
  classical
  let ε := (C - floorVal x)/2
  have ep : 0 < ε := half_pos (sub_pos.mpr lt)
  obtain ⟨p,hp⟩ := enough_exists (Fintype.card ι) ep
  let U := (box ι (2*p)).filter (fun v => row v x ≠ 0)
  refine ⟨U.image (fun v => insert v S),?_,?_⟩
  · intro R hR
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hR
    have sub : space (insert v S) ≤ space S := by
      intro a ha w hw
      exact mem_space.mp ha w (mem_insert_of_mem hw)
    refine ⟨Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge sub ?_),sub⟩
    intro e
    exact (mem_filter.mp hv).2 (mem_space.mp (e hx) v (mem_insert_self _ _))
  · intro a ha h
    obtain ⟨v,hv,ne,z⟩ := obstruction ep hp (b:=x) (by unfold ε;linarith) h
    refine ⟨insert v S,mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,ne⟩,rfl⟩,?_⟩
    rw [mem_space,forall_mem_insert]
    exact ⟨z,mem_space.mp ha⟩

private lemma threshold_inside (C : ℝ) (S : System ι) :
    ∃ T : Finset (System ι), ∀ a, (a ∈ space S ∧ C ≤ floorVal a) ↔ ∃ R ∈ T, a ∈ space R := by
  classical
  by_cases all : ∀ a ∈ space S, C ≤ floorVal a
  · refine ⟨{S},fun a => ?_⟩
    simp only [mem_singleton,exists_eq_left]
    exact ⟨And.left,fun h => ⟨h,all a h⟩⟩
  push Not at all
  obtain ⟨x,hx,lt⟩ := all
  obtain ⟨T,dimT,cov⟩ := split_space S hx lt
  have recs : ∀ R ∈ T, ∃ U : Finset (System ι),
      ∀ a, (a ∈ space R ∧ C ≤ floorVal a) ↔ ∃ P ∈ U, a ∈ space P := by
    intro R hR
    exact threshold_inside C R
  choose! U hU using recs
  refine ⟨T.biUnion U,fun a => ⟨?_,?_⟩⟩
  · rintro ⟨ha,h⟩
    obtain ⟨R,hr,ar⟩ := cov a ha h
    obtain ⟨P,hP,ap⟩ := (hU R hr a).mp ⟨ar,h⟩
    exact ⟨P,mem_biUnion.mpr ⟨R,hr,hP⟩,ap⟩
  · rintro ⟨P,hP,ap⟩
    obtain ⟨R,hr,hp⟩ := mem_biUnion.mp hP
    obtain ⟨ar,h⟩ := (hU R hr a).mpr ⟨P,hp,ap⟩
    exact ⟨(dimT R hr).2 ar,h⟩
termination_by dim S
decreasing_by exact (dimT R hR).1

/-- All superlevel sets, including the optimal one, are finite unions of
solution spaces of finite homogeneous integer systems. No independence is assumed. -/
theorem threshold (ι : Type) [Fintype ι] (C : ℝ) :
    ∃ T : Finset (System ι), ∀ a : ι → ℝ,
      C ≤ floorVal a ↔ ∃ R ∈ T, ∀ v ∈ R, row v a = 0 := by
  obtain ⟨T,h⟩ := threshold_inside (ι:=ι) C ∅
  exact ⟨T,fun a => by have e := h a; rw [and_iff_right (mem_top a)] at e; exact e⟩

private lemma max_inside (S : System ι) (D : Set (ι → ℝ))
    (ne : ∃ a ∈ D, a ∈ space S) :
    ∃ a ∈ D, a ∈ space S ∧ ∀ b ∈ D, b ∈ space S → floorVal b ≤ floorVal a := by
  classical
  obtain ⟨x,xd,xs⟩ := ne
  by_cases best : ∀ b ∈ D, b ∈ space S → floorVal b ≤ floorVal x
  · exact ⟨x,xd,xs,best⟩
  push Not at best
  obtain ⟨y,yd,ys,gt⟩ := best
  obtain ⟨T,dimT,cov⟩ := split_space S xs gt
  have recs : ∀ R ∈ T, ∃ a ∈ D, a ∈ space S ∧ ∀ b ∈ D, b ∈ space R → floorVal b ≤ floorVal a := by
    intro R hR
    by_cases e : ∃ a ∈ D, a ∈ space R
    · obtain ⟨a,ad,ar,ma⟩ := max_inside R D e
      exact ⟨a,ad,(dimT R hR).2 ar,ma⟩
    · exact ⟨x,xd,xs,fun b hb hr => (e ⟨b,hb,hr⟩).elim⟩
  choose! f hf using recs
  obtain ⟨R,hr,_⟩ := cov y ys le_rfl
  obtain ⟨P,hp,mx⟩ := exists_max_image T (fun r => floorVal (f r)) ⟨R,hr⟩
  refine ⟨f P,(hf P hp).1,(hf P hp).2.1,?_⟩
  intro b hd hs
  have top (a : ι → ℝ) (ad : a ∈ D) (as : a ∈ space S) (hi : floorVal y ≤ floorVal a) :
      floorVal a ≤ floorVal (f P) := by
    obtain ⟨Q,hq,aq⟩ := cov a as hi
    exact ((hf Q hq).2.2 a ad aq).trans (mx Q hq)
  rcases le_total (floorVal y) (floorVal b) with h|h
  · exact top b hd hs h
  · exact h.trans (top y yd ys le_rfl)
termination_by dim S
decreasing_by exact (dimT R hR).1

/-- Every nonempty family, with no compactness or regularity assumption,
contains a tuple with greatest infimum. -/
theorem greatest_in (D : Set (ι → ℝ)) (h : D.Nonempty) :
    ∃ a ∈ D, ∀ b ∈ D, floorVal b ≤ floorVal a := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,ad,_,ma⟩ := max_inside ∅ D ⟨x,hx,mem_top _⟩
  exact ⟨a,ad,fun b hb => ma b hb (mem_top _)⟩

theorem no_increasing (a : ℕ → ι → ℝ) : ¬ StrictMono (fun k => floorVal (a k)) := by
  intro hi
  obtain ⟨_,⟨k,rfl⟩,m⟩ := greatest_in (Set.range a) (Set.range_nonempty a)
  exact (hi (Nat.lt_succ_self k)).not_ge (m _ (Set.mem_range_self (k+1)))

#print axioms threshold
#print axioms greatest_in
#print axioms no_increasing
end NewmanGeneral
