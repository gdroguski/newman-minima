module

public import FourTest
public import Algorithm

@[expose] public section

noncomputable section
namespace NewmanGeneral
open Finset Complex
variable {n : ℕ}

private lemma diameter_data (hn : 5 ≤ n) (a : Fin n → ℤ) (ha : Function.Injective a) :
    ∃ (D : ℕ) (x : Fin 4 → ℤ), Diameter a D ∧ StrictMono x ∧
       (∀ i j, x i-x j < D) ∧ (∀ i, ∃ l, x i = a l) := by
  let S := univ.image a
  have card : S.card = n := by unfold S; rw [card_image_of_injective _ ha,card_univ,
    Fintype.card_fin]
  let y (i : Fin 5) := S.orderEmbOfFin card (Fin.castLE hn i)
  have ys : StrictMono y := by
    intro i j ij
    exact (S.orderEmbOfFin card).strictMono (show Fin.castLE hn i < Fin.castLE hn j from ij)
  have mem (i : Fin 5) : ∃ l, y i = a l := by
    obtain ⟨l,_,hl⟩ := mem_image.mp (S.orderEmbOfFin_mem card (Fin.castLE hn i))
    exact ⟨l,hl.symm⟩
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨m,_,mm⟩ := exists_min_image _ a ne
  obtain ⟨M,_,mx⟩ := exists_max_image _ a ne
  simp only [mem_univ,forall_const] at mm mx
  have yb (i : Fin 5) : a m ≤ y i ∧ y i ≤ a M := by
    obtain ⟨l,e⟩ := mem i;rw [e];exact ⟨mm _,mx _⟩
  have pos := (yb 0).1.trans_lt ((ys (by decide : (0:Fin 5)<4)).trans_le (yb 4).2)
  let D := (a M-a m).toNat
  have d : (D:ℤ) = a M-a m := Int.toNat_of_nonneg (by omega)
  refine ⟨D,(fun i => y i.castSucc),⟨by omega,?_,?_⟩,?_,?_,fun i => mem _⟩
  · intro p
    have := mm p.1;have := mm p.2;have := mx p.1;have := mx p.2
    unfold diff;omega
  · unfold count
    apply card_eq_one.mpr
    refine ⟨(M,m),?_⟩
    ext p
    change p ∈ (univ.filter (fun z => diff a z = (D:ℤ))) ↔ p ∈ ({(M,m)} : Finset _)
    rw [mem_filter,mem_singleton,and_iff_right (mem_univ p)]
    unfold diff
    constructor
    · intro he
      have := mm p.2;have := mx p.1
      exact Prod.ext (ha (show a p.1 = a M by omega)) (ha (show a p.2 = a m by omega))
    · rintro rfl;exact d.symm
  · exact fun _ _ e => ys e
  · intro i j
    have lt := ys (show i.castSucc < (4:Fin 5) from i.isLt)
    have := (yb 4).2;have := (yb j.castSucc).1
    dsimp only;omega

lemma integer_ceiling (hn : 5 ≤ n) (a : Fin n → ℤ) (ha : Function.Injective a) :
    floorVal (coords a)^2 ≤ (n:ℝ) - 3 := by
  obtain ⟨D,x,h,xs,bd,mem⟩ := diameter_data hn a ha
  apply four_test h ha _ x xs bd mem
  exact fun t => sub_nonneg.mpr (pow_le_pow_left₀ (floor_nonneg _) (floor_le _ _) 2)

theorem real_ceiling (hn : 5 ≤ n) (a : Fin n → ℝ) (ha : Function.Injective a) :
    (⨅ t : ℝ, ‖∑ j, Complex.exp (I * (a j:ℂ) * t)‖)^2 ≤ (n:ℝ) - 3 := by
  change (realMin a)^2 ≤ _
  rw [real_eq]
  obtain ⟨g,ig,hg⟩ := integer_dominates a ha
  apply (pow_le_pow_left₀ (floor_nonneg _) hg 2).trans
  let b (i : Fin n) : ℤ := g i
  have ib : Function.Injective b := (Nat.cast_injective (R:=ℤ)).comp ig
  rw [show natVec g = coords b by funext i; simp [natVec,coords,b]]
  exact integer_ceiling hn b ib

theorem optimum_ceiling {M : ℝ} (hn : 5 ≤ n) (hm : Optimal n M) :
    M^2 ≤ (n:ℝ) - 3 := by
  obtain ⟨a,ha,rfl⟩ := hm.1
  rw [← real_eq];exact real_ceiling hn a ha

#print axioms integer_ceiling
#print axioms real_ceiling
#print axioms optimum_ceiling
#check real_ceiling
end NewmanGeneral
