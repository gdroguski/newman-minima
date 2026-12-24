module

public import Five.Finite

@[expose] public section
namespace Newman

lemma Bad.divide {f a b c d : ℤ} (h : Bad 0 (f*a) (f*b) (f*c) (f*d)) (hf : f ≠ 0) :
    Bad 0 a b c d := by
  intro t
  have hn : (f:ℝ) ≠ 0 := by exact_mod_cast hf
  simpa only [Int.cast_zero,mul_zero,Int.cast_mul,← mul_assoc,div_mul_cancel₀ _ hn] using h (t/f)

lemma Bad.shift {p a b c d : ℤ} (h : Bad p a b c d) :
    Bad 0 (a-p) (b-p) (c-p) (d-p) := by
  intro t
  have eq : ∀ v : ℤ, wave (t*↑(v-p)) = wave (t*v) * wave (-(t*p)) := by
    intro v
    rw [Int.cast_sub,mul_sub,sub_eq_add_neg,wave_add]
  rw [← sub_self p,eq,eq,eq,eq,eq,← add_mul,← add_mul,← add_mul,← add_mul,
    norm_mul,wave_norm,mul_one]
  intro ho
  exact h t (ho.unscale (by rw [← norm_ne_zero_iff,wave_norm]; norm_num))

lemma odd_right {x y : ℤ} (h : Odd (x*y)) : Odd y := by
  rw [Int.odd_iff,Int.mul_emod] at h
  rw [Int.odd_iff]
  by_contra e
  rw [show y%2=0 by omega,mul_zero] at h
  omega

private lemma notdiv {a u v : ℤ} (oa : Odd a) (ou : Odd u) (ov : Odd v)
    (lo : -a ≤ u) (lt : u < v) (hi : v < a) : ¬ a ∣ u-v := by
  rintro ⟨k,hk⟩
  have p : 0 < a := by omega
  have hn : k < 0 := by
    by_contra! h
    have := mul_nonneg p.le h
    omega
  have hp : -2 < k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h p.le
    linarith
  rw [show k = -1 by omega, mul_neg_one] at hk
  rw [Int.odd_iff] at oa ou ov
  omega

private lemma with_gcd {g b i j : ℤ} (h : Bad 0 (7*g) b (b+g*i) (b+g*j))
    (og : Odd g) (ob : Odd b) (ei : i%2 = 0) (ej : j%2 = 0)
    (lb : -(7*g) ≤ b) (ud : b+g*j < 7*g)
    (ipos : 0 < i) (ij : i < j) (jhi : j < 14)
    (cop : ∃ p q : ℤ, b*p+g*q = 1) : False := by
  have oa : Odd (7*g) := by rw [Int.odd_iff, Int.mul_emod, Int.odd_iff.mp og]; decide
  have oc : Odd (b+g*i) := by
    rw [Int.odd_iff, Int.add_emod, Int.mul_emod,ei,mul_zero,Int.odd_iff.mp ob]; decide
  have od : Odd (b+g*j) := by
    rw [Int.odd_iff, Int.add_emod, Int.mul_emod,ej,mul_zero,Int.odd_iff.mp ob]; decide
  have hc : Bad 0 (b+g*i) (7*g) b (b+g*j) := by intro t; apply rearrange (h t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
  have hd : Bad 0 (b+g*j) (7*g) b (b+g*i) := by intro t; apply rearrange (h t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
  have hb : Bad 0 b (7*g) (b+g*i) (b+g*j) := by intro t; apply rearrange (h t) (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind only) (by ring)
  apply eliminate h og ob od lb ud ipos ij jhi ei ej rfl rfl
  · exact hb.allowed ob oa oc od cop rfl rfl rfl
  · apply hc.allowed oc oa ob od _ rfl (by ring) (by ring)
    obtain ⟨p,q,z⟩ := cop
    exact ⟨p,q-i*p,by linear_combination z⟩
  · apply hd.allowed od oa ob oc _ rfl (by ring) (by ring)
    obtain ⟨p,q,z⟩ := cop
    exact ⟨p,q-j*p,by linear_combination z⟩

lemma sorted_impossible {a b c d : ℤ} (h : Bad 0 a b c d)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d)
    (lb : -a ≤ b) (bc : b < c) (cd : c < d) (da : d < a) : False := by
  have n₁ := notdiv oa ob oc lb bc (by omega)
  have n₂ := notdiv oa oc od (by omega) cd da
  have n₃ : ¬ a ∣ d-b := by
    intro e
    apply notdiv oa ob od lb (by omega) da
    rw [← neg_sub d b]; exact dvd_neg.mpr e
  obtain ⟨g,gp,ag,p,q⟩ := h.seven oa ob oc od n₁ n₂ n₃
  rw [abs_of_pos (by omega : 0 < a)] at ag
  have og : Odd g := odd_right (ag ▸ oa : Odd (7*g))
  obtain ⟨i,hi⟩ : g ∣ c-b := by rw [← neg_sub b c]; exact dvd_neg.mpr p
  obtain ⟨j,hj⟩ : g ∣ d-b := by
    rw [show d-b = -((b-c)+(c-d)) by ring]
    exact dvd_neg.mpr (dvd_add p q)
  have ipos : 0 < i := by
    by_contra! he
    have := mul_nonpos_of_nonneg_of_nonpos gp.le he
    omega
  have ij : i < j := by
    by_contra! he
    have := mul_le_mul_of_nonneg_left he gp.le
    omega
  have jhi : j < 14 := by
    by_contra! he
    have := mul_le_mul_of_nonneg_left he gp.le
    linarith
  have even (v k : ℤ) (ov : Odd v) (he : v-b = g*k) : k%2=0 := by
    have z : (g*k)%2=0 := by rw [← he]; rw [Int.odd_iff] at ov ob; omega
    rw [Int.mul_emod,Int.odd_iff.mp og,one_mul,Int.emod_emod] at z
    exact z
  have ei := even c i oc hi
  have ej := even d j od hj
  obtain ⟨f,B,G,fp,fb,fg,cop⟩ := factor2 b g (by have := Int.odd_iff.mp ob;omega)
  have A : a=f*(7*G) := by rw [ag,fg]; ring
  have C : c=f*(B+G*i) := by rw [← sub_add_cancel c b, hi, fg, fb]; ring
  have D : d=f*(B+G*j) := by rw [← sub_add_cancel d b, hj, fg, fb]; ring
  rw [A,fb,C,D] at h
  have oG := odd_right (fg ▸ og : Odd (f*G))
  have oB := odd_right (fb ▸ ob : Odd (f*B))
  apply with_gcd (h.divide fp.ne') oG oB ei ej _ _ ipos ij jhi cop
  · apply le_of_mul_le_mul_left _ fp
    rw [mul_neg,← A,← fb]; exact lb
  · apply lt_of_mul_lt_mul_left _ fp.le
    rw [← D,← A]; exact da

#print axioms sorted_impossible
end Newman
