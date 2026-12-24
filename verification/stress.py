"""Small exact checks of the finite construction. No sampled complex values."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def check(rows, g, perp, b, L, P, vectors):
    n, H = len(rows), len(vectors)
    r = [abs(dot(a, g)) for a in rows]
    p = [1 + L * x for x in b]
    Q = prod(p)
    N = [Q // x for x in p]
    assert all(gcd(r[i] * N[i], p[i]) == 1 for i in range(n))
    assert all(sum(a * v for a, v in zip(rows[j], perp[j])) == 0 for j in range(n))
    U = [sum(w[j] * m for w, m in zip(perp, N)) for j in range(len(g))]
    grid = Q * P
    R = []
    for i, a in enumerate(rows):
        v, rem = divmod(dot(a, U), p[i])
        assert rem == 0 and gcd(2 * v, N[i]) == 1
        R.append(v)
        # Exact character orthogonality certificate. The coefficient of y in
        # the h-th difference is a permutation of the whole cyclic group.
        assert sorted(2 * v * h % N[i] for h in range(N[i])) == list(range(N[i]))
        for k in range(-N[i], N[i] + 1):
            assert (F(dot(a, U) * k*k, Q) - F(v * k*k, N[i])) % 1 == 0

    centers = []
    used = Counter()
    for h, Y in enumerate(vectors):
        labels = []
        for i, a in enumerate(rows):
            t, site = divmod(dot(a, Y), P)
            label = used[i, site]
            assert label < p[i]
            used[i, site] += 1
            labels.append(label - t)
        # Simultaneous solution for a single integer multiple of g.
        lift = sum(N[i] * labels[i] * pow(N[i]*dot(rows[i], g), -1, p[i])
                   for i in range(n)) % Q
        Z = [y + P*lift*z for y, z in zip(Y, g)]
        for i, a in enumerate(rows):
            assert (lift * dot(a, g) - labels[i]) % p[i] == 0
            for ell in range(N[i]):
                t = (dot(a, Z) + P * p[i] * ell) % grid
                for sign in (-1, 1):
                    centers.append(((sign*t) % grid, r[i]))
    centers.sort()
    assert len(centers) == 2 * H * sum(N)
    # Neighbor inequalities suffice for closed arcs when the widths
    # are shrunk by the strict factor P*D/H.
    gaps = [F(2*((t2-t1) % grid), a+c)
            for (t1, a), (t2, c) in zip(centers, centers[1:] + centers[:1])]
    assert min(gaps) >= 1
    D = F(H * 999, 1000 * P)
    occupied = 2*sum(F(u,v) * D for u, v in zip(r,p))
    assert 0 < occupied < 1
    print(f"rows {rows}  P={P}, H={H}, p={p}, Q={Q}, orders={N}, R={R}")
    print(f"{len(centers)} signed intervals, minimum reserved ratio {min(gaps)}, coverage {occupied}")


# Two coprime odd moduli including a square. 8 and 6 positive coarse sites,
# attaining the smaller of the two capacity bounds. Include negative shifts.
check([(1, 0), (0, 1)], (1, 1), [(0, 1), (1, 0)], [3, 4], 2, 29,
      [(1+h % 8-29*(h % 3), 9+h % 6+29*(h % 2)) for h in range(54)])
# A linearly dependent triple with repeated negative oriented projections.
# Rows 1 and 2 have accepted sites -2 and -3, row 3 has -5.
check([(1, 0), (0, 1), (1, 1)], (1, 1), [(0, 1), (1, 0), (1, -1)],
      [2, 3, 5], 6, 13, [(-2+13*h, -3-26*h) for h in range(13)])
# Test the corner case N=1 and a negative velocity.
check([(-1,)], (1,), [(0,)], [1], 6, 5, [(1+h % 2,) for h in range(14)])

# A common row can destroy independence of two others on a fixed fiber.
# In the doubled experiment the marginal over the shared row restores
# pairwise uniformity, which is exactly what the variance proof needs.
for prime in (3, 5, 7, 11, 13):
    values = [(t, (s+t) % prime, v, (s+v) % prime)
              for s,t,v in product(range(prime), repeat=3)]
    for i in range(4):
        for j in range(i):
            counts = Counter((x[i], x[j]) for x in values)
            assert len(counts) == prime**2 and set(counts.values()) == {prime}
    assert len({(x[0],x[1]) for x in values if x[0]==x[1]}) == prime
print("Exact pairwise frequency tables passed for five prime grids.")
