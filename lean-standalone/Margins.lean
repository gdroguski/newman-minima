module

public import BlocksPaint

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped BigOperators Classical

variable {P M R d : ℕ} [NeZero M] [NeZero R] [NeZero P]
  {J : Type} [Fintype J] [DecidableEq J]

lemma bit_eq (p : Prop) [Decidable p] : bit p = (if p then 1 else 0) := by
  by_cases h : p <;> simp [bit,h]

lemma avg_bit {X : Type} [Fintype X] (g : X → Prop) [DecidablePred g] :
    (𝔼 s,bit (g s)) = (#{s | g s}:ℝ)/Fintype.card X := by
  simp_rw [bit_eq]
  rw [expect_eq_sum_div_card,sum_boole,card_univ]

lemma margin_count (dp : 0 < d) (bound : 2*M*(R+2*d) ≤ P) :
    (𝔼 s : ZMod P,bit (¬residue P d (decode M R d s) = s)) =
      1-((2:ℝ)*M*R)/P := by
  let G (s : ZMod P) := residue P d (decode M R d s)=s
  have inj := residue_inj dp bound
  have e : univ.filter G = univ.image (residue (M:=M) (R:=R) P d) := by
    ext s;rw [mem_filter,mem_image]
    constructor
    · exact fun h => ⟨_,mem_univ _,h.2⟩
    rintro ⟨u,_,rfl⟩
    refine ⟨mem_univ _,?_⟩
    unfold G decode; rw [Function.leftInverse_invFun inj u]
  have c : #(univ.filter G) = 2*M*R := by
    rw [e,card_image_of_injective _ inj,card_univ]
    simp [Place,Fintype.card_prod];ring
  have f (s : ZMod P) : bit (¬residue P d (decode M R d s)=s) = 1-bit (G s) := by
    change bit (¬G s) = _
    by_cases h : G s <;> simp [bit,h]
  simp_rw [f]
  rw [expect_sub_distrib,Fintype.expect_const]
  have g : (𝔼 s,bit (G s)) = ((2:ℝ)*M*R)/P := by
    rw [avg_bit G,ZMod.card]
    have cc : (#{s | G s}:ℝ) = 2*(M:ℝ)*R := by exact_mod_cast c
    rw [cc]
  rw [g]

lemma block_size (d : ℕ) (s : ZMod P) :
    (𝔼 t : ZMod P,bit ((decode M R d s).1=(decode M R d t).1)) ≤
        (𝔼 t : ZMod P,bit (¬residue P d (decode M R d t)=t)) + 2*R/P := by
  let F (z : Bool × Fin R) := residue P d ((decode M R d s).1,z)
  let A := univ.image F
  have ct : (𝔼 t : ZMod P, bit (t ∈ A)) ≤ 2*R/P := by
    have le : A.card ≤ 2*R := by
      apply card_image_le.trans;simp
    have cp : (0:ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    rw [avg_bit (fun t => t ∈ A),ZMod.card]
    apply div_le_div_of_nonneg_right _ cp.le
    have e : univ.filter (fun t => t ∈ A) = A := by ext;simp
    rw [e];exact_mod_cast le
  apply le_trans _ (add_le_add_right ct _)
  rw [← expect_add_distrib]
  apply expect_le_expect; intro t _
  by_cases good : residue P d (decode M R d t) = t
  · rw [no (not_not.mpr good),zero_add]
    by_cases e : (decode M R d s).1=(decode M R d t).1
    · have h : t ∈ A := mem_image.mpr ⟨(decode M R d t).2,mem_univ _,by unfold F;rw [e];exact good⟩
      rw [yes h];exact b1 _
    rw [no e];exact b0 _
  rw [yes good]
  exact (b1 _).trans (le_add_of_nonneg_right (b0 _))

theorem small_margins (dp : 0 < d) (bound : 2*M*(R+2*d) ≤ P)
    (b r : J → ℕ) (rp : ∀ i,0 < r i) (bp : ∀ i,0 < b i)
    {η : ℝ} (small : 1-((2:ℝ)*M*R)/P+2*R/P ≤ η) :
    Sparse (paint (P:=P) M R d b r rp) (rate r b) η := by
  have t := margin_count dp bound
  constructor
  · change (𝔼 s : ZMod P,bit (¬residue P d (decode M R d s) = s)) ≤ _
    rw [t]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ (2:ℝ)*R/P)).trans small
  · apply expect_le univ_nonempty
    intro s _
    have h := block_size (M:=M) (R:=R) d s
    rw [t] at h;exact h.trans small
  intro i s _
  refine Eq.trans ?_ (color_rate r b bp (key r rp i (decode M R d s)))
  apply avg_ext;intro z
  exact bit_eq (z.1 = key r rp i (decode M R d s))

#print axioms small_margins
end NewmanGeneral.FiniteWave
