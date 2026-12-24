"""Finite exact-arithmetic cross checks. The universal estimates are Lean proofs."""
from fractions import Fraction as F
from itertools import product


def profiles():
    cases = points = 0
    for H, τ, ρ in product((1, 2, 5, 37), (F(1,4), F(1,10), F(1,30)), (F(1), F(1,4), F(1,101))):
        N = int(2 / τ) + 1
        d = (1 - τ / 2) / (2 * H)
        D = d * (1 - (1 - ρ) / (2 * N + 1))
        assert 1 - τ <= 2 * H * D < 1 and D <= d
        last = 0
        for h in range(H):
            c = F(2*h + 1, 2*H)
            assert last < c-d < c+d < 1
            last = c+d
            for j in range(-4, 5):
                t = F(j, 4)
                x = c + t*d
                p = 1 - (1-ρ)*t**(2*N)
                B = d * (t - (1-ρ)*t**(2*N+1)/(2*N+1))
                primitive = d*d * (t*t/2 - (1-ρ)*t**(2*N+2)/((2*N+1)*(2*N+2)))
                assert ρ <= p <= 1 and -D <= B <= D
                if abs(j) == 4:
                    assert p == ρ and B == t * D
                for v in (F(-4,13), F(5,11)):
                    # Evaluate the stationary point at the exact ratio k/m.
                    k, m = x.numerator, x.denominator
                    shift = F(7,19)
                    T = shift + v*B
                    action = v*(x*B-primitive)
                    assert m*action - k*T == -k*shift - v*m*primitive
                    points += 1
        cases += 1
    print(cases, "profile choices and", points, "exact stationary identities")


def gaps():
    cases = 0
    for τ in (F(1,4), F(1,10), F(1,1000)):
        for count in (1, 5, 31):
            q = F(1,4)
            widths = [τ * F(2*i+1, count**2) for i in range(count)]
            assert sum(widths) == τ
            for d in widths:
                start, q = q, q + d/(3*τ)
                x = start + d/(24*τ)
                y = x + d/(4*τ)
                assert 0 < start < x < y < q < 1
                assert d/(y-x) == 4*τ
                cases += 1
            assert q < F(3,4)
    print(cases, "gap width allocations")


if __name__ == "__main__":
    profiles()
    gaps()
