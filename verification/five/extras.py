"""Generate an independent octic identity and a strict six-term bound, over the rationals."""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import sys
from positive import P, poly

S = (0,1,4,5,10,12)
# 16 times a Gram matrix for the degree-twelve squared norm minus one.
M = [[112,0,-1183,111,2883,-163,-1893],
     [0,766,1809,-2801,-5985,2272,4457],
     [-1183,1809,18012,-7932,-48662,7313,33499],
     [111,-2801,-7932,10550,25094,-8694,-18389],
     [2883,-5985,-48662,25094,134710,-22571,-93733],
     [-163,2272,7313,-8694,-22571,7242,16384],
     [-1893,4457,33499,-18389,-93733,16384,65536]]
OCT = [(6,[2,2,-16,-4,19]),(6,[0,2,1,-2,-2]),
       (3,[0,2,-11,-4,15]),(1,[0,6,-7,-12,13]),(38,[0,0,1,0,-1])]


def exact_forms():
    # Complete squares, highest degree first. Save the strictly positive constant.
    R = [[F(x,16) for x in row] for row in M]
    forms = []
    for i in reversed(range(7)):
        t = R[i][i]
        assert t > 0
        row = R[i][:]
        den = lcm(*(x.denominator for x in row))
        v = [int(x*den) for x in row]
        forms.append((1/(t*den*den),v))
        for j in range(7):
            for k in range(7):
                R[j][k] -= row[j]*row[k]/t
    assert all(not x for row in R for x in row)
    return forms


def add_squares(forms,n):
    A = [F(0)]*n
    for t,v in forms:
        for i,x in enumerate(v):
            for j,y in enumerate(v):
                A[i+j] += t*x*y
    return A


def division():
    f = [[int(i in S)]+[0]*12 for i in range(13)]
    Q = [[0]*13 for i in range(11)]
    for k in range(12,1,-1):
        Q[k-2] = f[k][:]
        for j,r in enumerate(Q[k-2]):
            f[k][j] -= r
            f[k-2][j] -= r
            if r:
                f[k-1][j+1] += 2*r
    a,b = f[0],f[1]
    d = [0]*26
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            d[i+j] += x*a[j]+b[i]*y
            d[i+j+1] += 2*x*y
    d[0] -= 1
    assert d[13:] == [0]*13
    return a,b,Q,d[:13]


def generate():
    assert add_squares(OCT,9) == [24*c for c in P]
    a,b,Q,d = division()
    forms = exact_forms()
    assert add_squares(forms,13) == d
    c = forms[-1][0]*forms[-1][1][0]**2
    assert c+1 > F(1003,1000)**2
    print('24 times the octic is a sum of five weighted squares.')
    print('Six-term squared norm minus 1:',d)
    print('Certified gap in squared modulus:', c)
    print('Certified modulus > 1003/1000.')
    print('Positive coefficients and form vectors:')
    for t,v in forms: print(t,v)
    q = ' +\n      '.join(f'({poly(row)})*z^{j}' for j,row in enumerate(Q))
    octic = ' +\n      '.join(f'{t}*({poly(v)})^2' for t,v in OCT)
    six = ' +\n      '.join(f'({t.numerator}/{t.denominator})*({poly(v)})^2' for t,v in forms[:-1])
    out = ['module', '', 'public import Five.Newman', '', '@[expose] public section','', 'noncomputable section','namespace Newman','open Complex',
           '-- Produced by extras.py. All identities and strict inequalities are checked below.',
           'theorem octic_squares (x : ℝ) : 24*octic x =',
           '      '+octic+' := by','  unfold octic; ring','',
           'theorem octic_positive_global (x : ℝ) : 0 < octic x := by',
           '  by_cases e : x^2 = x^4',
           '  · have h : x^2 * (1-x^2) = 0 := by linear_combination e',
           '    rcases mul_eq_zero.mp h with h|h',
           '    · have h0 : x = 0 := by nlinarith',
           '      rw [h0]; norm_num [octic]',
           '    · have h1 : (x-1)*(x+1) = 0 := by linear_combination -h',
           '      rcases mul_eq_zero.mp h1 with h1|h1',
           '      · rw [show x = 1 by linarith]; norm_num [octic]',
           '      · rw [show x = -1 by linarith]; norm_num [octic]',
           '  · have h : 0 < 24*octic x := by',
           '      rw [octic_squares]',
           '      have hs : 0 < ((1:ℝ)*x^2 + (-1)*x^4)^2 := by',
           '        apply sq_pos_of_ne_zero; intro z; apply e; linarith',
           '      positivity','    linarith','',
           'def six (z : ℂ) : ℂ := 1 + z + z^4 + z^5 + z^10 + z^12','',
           'private lemma divSix (x z : ℂ) (h : z^2 - 2*x*z + 1 = 0) :',
           f'    six z = ({poly(a)}) + ({poly(b)})*z := by',
           '  unfold six','  linear_combination ('+q+')*h','',
           'private def residual (x : ℝ) : ℝ := '+poly(d),'',
           'private lemma six_identity {z : ℂ} (hz : ‖z‖ = 1) :',
           '    ‖six z‖^2 - 1 = residual z.re := by',
           '  have hy : z.re^2+z.im^2 = 1 := by',
           '    have := Complex.sq_norm_sub_sq_re z; rw [hz] at this; linarith',
           '  have eq : z^2 - 2*(z.re:ℂ)*z + 1 = 0 := by',
           '    apply Complex.ext <;> simp only [pow_two,sub_re, add_re, mul_re, ofReal_re, ofReal_im,',
           '      one_re, zero_re, re_ofNat, sub_im, add_im, mul_im, one_im, zero_im, im_ofNat]',
           '    · linear_combination -hy', '    · ring',
           '  let x := z.re',
           '  have affine (r s : ℝ) : ‖(r:ℂ)+(s:ℂ)*z‖^2 = r^2+2*r*s*x+s^2 := by',
           '    rw [Complex.sq_norm, Complex.normSq_apply]',
           '    simp only [x, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]',
           '    linear_combination s^2*hy',
           '  rw [divSix _ _ eq]',
           f'  have e := affine ({poly(a)}) ({poly(b)})',
           '  push_cast at e','  dsimp [x] at e','  rw [e]; unfold residual; ring','',
           'set_option maxHeartbeats 1000000 in',
           'private lemma residual_bound (x : ℝ) :',
           f'    {c} ≤ residual x := by',
           f'  have e : residual x - {c} =',
           '      '+six+' := by','    unfold residual; ring',
           '  apply sub_nonneg.mp; rw [e]; positivity','',
           'theorem six_lower {z : ℂ} (hz : ‖z‖ = 1) : 1003/1000 < ‖six z‖ := by',
           '  have h := residual_bound z.re',
           '  rw [← six_identity hz] at h','  nlinarith [norm_nonneg (six z)]','',
           'theorem six_counterexample : ∃ f : Fin 6 → ℕ, Function.Injective f ∧',
           '    ∀ z : ℂ, ‖z‖ = 1 → 1003/1000 < ‖∑ j, z^(f j)‖ := by',
           '  refine ⟨![0,1,4,5,10,12], by unfold Function.Injective;decide, ?_⟩',
           '  intro z hz','  rw [Fin.sum_univ_succ, Fin.sum_univ_five]',
           '  change 1003/1000 < ‖z^0 + (z^1 + z^4 + z^5 + z^10 + z^12)‖',
           '  rw [pow_zero,pow_one]', '  convert six_lower hz using 2; unfold six; ring',
           '','#print axioms octic_positive_global','#print axioms six_counterexample','end Newman','']
    return '\n'.join(out)


if __name__ == '__main__':
    source = generate()
    path = Path(__file__).resolve().parents[2] / 'lean-standalone' / 'Five' / 'Extras.lean'
    if '--generate' in sys.argv:
        path.write_text(source, encoding='utf8')
    else:
        assert path.read_text(encoding='utf8') == source
        print('Extras.lean matches generated proof source.')
