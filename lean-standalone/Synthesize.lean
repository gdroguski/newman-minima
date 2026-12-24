module

public import Allocation

@[expose] public section
noncomputable section
namespace NewmanGeneral.FiniteWave
open Seed Filter Finset Real ZMod

lemma trimmed {a b E : ℝ} (f : Feasible a b E) (ep : 0 < E) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty J)
      (v : J → I → ℤ) (c : J → ℝ), Free v ∧ (∀ i, c i ≠ 0) ∧
        (∀ x, -a ≤ value v c x ∧ value v c x ≤ b) ∧ energy c = E := by
  classical
  obtain ⟨I,J,fi,fj,v,c,fr,rng,rfl⟩ := f
  let S := {i : J // c i ≠ 0}
  have nz : Nonempty S := by
    by_contra nf
    have z (i : J) : c i = 0 := by
      by_contra h;exact nf ⟨⟨i,h⟩⟩
    simp [energy,z] at ep
  refine ⟨I,S,fi,inferInstance,nz,fun i => v i.val,fun i => c i.val,
    ⟨fun i => fr.1 _,fun i j ne => fr.2 _ _ (fun h => ne (Subtype.ext h))⟩,fun i => i.property,?_,?_⟩
  · intro x
    have eq : value (fun i : S => v i.val) (fun i => c i.val) x = value v c x := by
      unfold value S
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => c i ≠ 0)
        (fun i => c i*Real.cos (phase (v i) x))]
      rw [sum_eq_zero (s:=univ) (f:=fun i : {i // ¬ c i ≠ 0} =>
        c i.val * Real.cos (phase (v i.val) x)) (by intro i _;simp [not_not.mp i.property]),add_zero]
    rw [eq]; exact rng x
  · unfold energy S
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => c i ≠ 0) (fun i => c i^2)]
    rw [sum_eq_zero (s:=univ) (f:=fun i : {i // ¬ c i ≠ 0} => c i.val^2)
      (by intro i _;simp [not_not.mp i.property]),add_zero]

set_option maxHeartbeats 850000 in
theorem synthesis (allocate : Allocation) (analysis : Joined) : OrientedSynthesis := by
  classical
  intro a b _ _ _ seeds δ dp
  obtain ⟨τ,tp,run⟩ := analysis δ dp
  let e := min (τ/16) (1/100)
  have ep : 0 < e := by unfold e;positivity
  have es : e ≤ 1/100 := min_le_right _ _
  have tb : 16*e ≤ τ := by linarith [show e ≤ τ/16 from min_le_left _ _]
  obtain ⟨U,feas,lo,hi⟩ := seeds e ep
  obtain ⟨I,J,fi,fj,ne,v,c,fr,cn,rng,rfl⟩ := trimmed feas (by linarith)
  obtain ⟨⟨g,gp⟩,w,wz,wn⟩ := directions fr
  let r (i : J) : ℝ := ↑|dot (v i) g|
  have rp (i : J) : 0 < r i := by
    unfold r;exact_mod_cast abs_pos.mpr (gp i)
  obtain ⟨K,b',kp,inj,bp,slack,bounds⟩ := proportions ep es r c rp cn hi
  obtain ⟨B,hB,modgood⟩ := divisible_scale b' inj _ gp (fun j i => dot (v i) (w j)) wn
  obtain ⟨L,P,H,Y,m,dv,Lp,Pp,fit,slots⟩ := allocate I J v g b' K fr gp bp kp slack B hB
  let p := modulus b' L
  let D := K*(L:ℝ)
  have Dp : 0 < D := by unfold D;positivity
  have Hp : 0 < H := by
    have z := (mul_pos (by positivity : 0 < (P:ℝ)) Dp).trans fit
    exact_mod_cast z
  have pos (i : J) : 0 < p i := by unfold p modulus;omega
  have tpos : 0 < (total p:ℝ) := by exact_mod_cast (show 0 < total p from prod_pos fun i _ => pos i)
  obtain ⟨cop,odd,ok,vok⟩ := modgood L dv
  obtain ⟨Z,sep⟩ := lifted_room Pp pos slots cop ok Dp fit
  obtain ⟨u,R,re⟩ := shared v w p cop odd wz vok
  let s := speed v g p D
  have wp (i : J) : 0 < |s i| := by
    have z : (dot (v i) g:ℝ) ≠ 0 := by exact_mod_cast gp i
    exact abs_pos.mpr (mul_ne_zero z (div_pos Dp tpos).ne')
  have np (i : J) : 0 < (order p i:ℝ) := by exact_mod_cast order_pos pos i
  let : ∀ i, NeZero (order p i) := fun i => ⟨(order_pos pos i).ne'⟩
  let A (i : J) (l : ZMod (order p i)) := (c i:ℂ)/2 * band (R i:ZMod (order p i)) l
  have bound (i : J) : (1-6*e)*c i^2 ≤ 4*((order p i:ℝ)* |s i|) ∧
      4*((order p i:ℝ)* |s i|) ≤ (1-2*e)*c i^2 := by
    have e1 : 4*((order p i:ℝ)* |s i|) = 4*r i*D/p i := by
      have q : (order p i:ℝ)*p i = total p := by exact_mod_cast order_mul p i
      have pp : 0 < (p i:ℝ) := by exact_mod_cast pos i
      unfold s speed r
      rw [abs_mul,abs_of_pos (div_pos Dp tpos),Int.cast_abs,← q]
      have := np i
      field_simp
    rw [e1]
    exact bounds L Lp i
  obtain ⟨low,high⟩ := aggregate_bounds ep es lo hi (fun i => (order p i:ℝ)* |s i|) bound
  have out := run J H Hp (order p) s (ctr v p P Z) A sep (fun i => abs_pos.mp (wp i))
    ((by linarith : 1-τ ≤ 1-7*e).trans low) high
    (fun i l => amp_size ep es tb (np i) (wp i) (flat_norm _ l (re i).2) (bound i))
  filter_upwards [out] with n hn
  obtain ⟨f,orient,mag⟩ := hn
  refine ⟨f,?_,mag⟩
  intro k hk
  obtain ⟨h,y,t,t0,t1,err⟩ := orient k hk
  obtain ⟨x,xe⟩ := recombine v g c p pos P D Z u R (fun i => (re i).1) k h y
  refine ⟨t,value v c x,t0,t1,(rng x).1,(rng x).2,?_⟩
  rw [← xe]
  exact err

#print axioms synthesis
end NewmanGeneral.FiniteWave
