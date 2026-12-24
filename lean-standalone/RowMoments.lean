module

public import Collision

@[expose] public section
open scoped BigOperators
noncomputable section
namespace NewmanGeneral.FiniteWave
open Finset
open scoped Classical
variable {B D I J : Type} [Fintype B] [Fintype D] [Nonempty D]
  [Fintype I] [Fintype J] {P : ℕ} [NeZero P] {a : J → I → ℤ}

def center (f : J → ℝ) (i : J) := ∏ j : Other i, f j.val

def layer (C : Chart P a) (p : Paint J (ZMod P) B D) (i : J)
    (w : B → D) (s t : ZMod P) :=
  ∏ j : Other i, bit (p.hit w j.val (coords C j.val (C.box i (s,t))))

def load (C : Chart P a) (p : Paint J (ZMod P) B D) (i : J)
    (w : B → D) (s : ZMod P) := 𝔼 t,layer C p i w s t

lemma prod_pair_bool {T : Type} [Fintype T] (f : T × Bool → ℝ) :
    (∏ j,f j) = (∏ j,f (j,true))*(∏ j,f (j,false)) := by
  rw [Fintype.prod_prod_type,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by rw [Fintype.prod_bool]

omit [Fintype B] [Fintype D] [Nonempty D] in
lemma square_expr (C : Chart P a) (p : Paint J (ZMod P) B D) (i : J) (w : B → D) :
    (𝔼 s, (load C p i w s)^2) =
    𝔼 x : Twin P, ∏ j : Other i × Bool,bit (p.hit w j.1.val (copies C i j x)) := by
  rw [avg_pair,avg_pair]
  simp only [prod_pair_bool,copies,sample,Bool.false_eq_true,ite_true,ite_false,
    load,layer,sq,expect_mul,mul_expect]
  apply avg_ext;intro s;apply avg_ext;intro t;apply avg_ext;intro u;exact mul_comm _ _

def errCoeff (i : J) (f : J → ℝ) :=
  overhead (Other i × Bool) + 2*center f i*overhead (Other i)

lemma concentration {f : J → ℝ} {η : ℝ} {p : Paint J (ZMod P) B D}
    (sp : Sparse p f η) (ep : 0 ≤ η) (fp : ∀ i, 0 < f i) (fu : ∀ i,f i ≤ 1)
    (C : Chart P a) (i : J) :
    (𝔼 w, 𝔼 s, (load C p i w s - center f i)^2) ≤ errCoeff i f*η := by
  have pair : PairUniform (fun j : Other i => coords C j.val) :=
    ⟨fun j => (coords_uniform C).one j.val,
    fun j k ne => (coords_uniform C).two _ _ (fun h => ne (Subtype.ext h))⟩
  have l : center f i - overhead (Other i)*η ≤ 𝔼 w, 𝔼 s, load C p i w s := by
    have e (w : B → D) :
        (𝔼 s,load C p i w s) = 𝔼 x, ∏ j : Other i, bit (p.hit w j.val (coords C j.val x)) := by
      rw [← avg_perm (fun x => ∏ j : Other i, bit (p.hit w j.val (coords C j.val x))) (C.box i),
        avg_pair]
      rfl
    simp_rw [e]
    unfold center
    linarith only [(abs_le.mp (controlled sp ep fp fu Subtype.val pair)).1]
  have h : (𝔼 w, 𝔼 s, (load C p i w s)^2) ≤ (center f i)^2 + overhead (Other i × Bool)*η := by
    simp_rw [square_expr]
    have b := (abs_le.mp (controlled sp ep fp fu (fun j => j.1.val) (copies_uniform C i))).2
    rw [prod_pair_bool (fun j : Other i × Bool => f j.1.val)] at b
    unfold center;rw [sq]
    linarith only [b]
  have m : 0 ≤ center f i := prod_nonneg (fun _ _ => (fp _).le)
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    ← expect_mul,← mul_expect]
  unfold errCoeff
  linarith only [h,mul_le_mul_of_nonneg_right l m]

#print axioms concentration
end NewmanGeneral.FiniteWave
