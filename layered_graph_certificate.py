#!/usr/bin/env python3
"""layered_graph_certificate.py

Certified upper bounds for the fixation times of the Birth-death Moran process on a layered graph G(n_1,...,n_c),
and a comparison with the exact values for the complete graph K_N.  For the conditional time from a single starting vertex
it gives an upper and a lower bound.

G(n_1,...,n_c): layers of n_1,...,n_c vertices; consecutive layers are completely joined; the last layer is a clique;
there are no other edges.  A mutant has fitness r = p/q >= 1, a resident has fitness 1.

Usage:   python3 layered_graph_certificate.py 1,4,7,15,32 1 1001/1000 1005/1000 101/100

A k after a size makes that layer a clique too.  Two cliques of 30 and 140 vertices that share 10 vertices
(the graph of Wu and Peng) are the layers 20k,10k,130.

Method.  The state is x = (x_1,...,x_c), the number of mutants in each layer.  With F(x) = N + (r-1)|x| one step takes
    x_j -> x_j + 1  with probability  r (n_j - x_j) sum_{i~j} x_i/d_i / F(x),
    x_j -> x_j - 1  with probability  x_j sum_{i~j} (n_i - x_i)/d_i / F(x).
The functions h = P(fixation), t = E[T; fixation], u = E[T] of the state solve (I-P)h = 0, (I-P)t = h, (I-P)u = 1.
1. Solve these equations in floating point (block elimination along the last layer).
2. Move the solutions slightly in the safe directions and round them to multiples of 2^-40:
       hm < h < hp,   tm < t < tp,   u < up.
3. Check in exact integer arithmetic, for every transient state, that
       (I-P)hm <= 0,   (I-P)hp >= 0,   (I-P)tm <= hm,   (I-P)tp >= hp,   (I-P)up >= 1,
   with the exact values on the two absorbing states.  By the maximum principle hm <= h <= hp, tm <= t <= tp, u <= up.
   Only this step matters for the proof; it uses Python integers and no floating point.
"""
import sys
from fractions import Fraction
from itertools import product
from math import lcm
import numpy as np

SCALE = 2 ** 40


def rates(n, clique, r):
    """Integer rates: K * F(x) * (transition probability) for every state x, with K = q * lcm(degrees)."""
    c = len(n)
    adj = [[i for i in (j - 1, j + 1) if 0 <= i < c] + ([j] if clique[j] else []) for j in range(c)]
    deg = [sum(n[i] for i in adj[j]) - (1 if clique[j] else 0) for j in range(c)]
    L = lcm(*deg)
    w = [L // d for d in deg]
    p, q = r.numerator, r.denominator

    def up(x, j):
        return p * (n[j] - x[j]) * sum(x[i] * w[i] for i in adj[j])

    def down(x, j):
        return q * x[j] * sum((n[i] - x[i]) * w[i] for i in adj[j])

    def fitness(x):                         # K * F(x)
        return L * (q * sum(n) + (p - q) * sum(x))
    return up, down, fitness


def solve(n, up, down, fitness):
    """Floating-point solution (h, t, u) as arrays of shape (n_1+1, ..., n_c+1)."""
    c = len(n)
    inner = [range(m + 1) for m in n[:-1]]
    small = list(product(*inner))           # states of the first c-1 layers
    pos = {y: a for a, y in enumerate(small)}
    m, K = len(small), n[-1] + 1
    D, Up, Dn, Fx = [], [], [], []
    for k in range(K):                      # block row: x_c = k
        A = np.zeros((m, m)); u1 = np.zeros(m); d1 = np.zeros(m); fx = np.zeros(m)
        for a, y in enumerate(small):
            x = y + (k,)
            if sum(x) in (0, sum(n)):       # absorbing: the unknown is the boundary value
                A[a, a] = 1.0
                continue
            f = fitness(x); fx[a] = 1.0
            for j in range(c - 1):
                e = up(x, j) / f; g = down(x, j) / f
                A[a, a] += e + g
                if e: A[a, pos[y[:j] + (y[j] + 1,) + y[j + 1:]]] -= e
                if g: A[a, pos[y[:j] + (y[j] - 1,) + y[j + 1:]]] -= g
            u1[a] = up(x, c - 1) / f; d1[a] = down(x, c - 1) / f
            A[a, a] += u1[a] + d1[a]
        D.append(A); Up.append(u1); Dn.append(d1); Fx.append(fx)
    inv = []                                # inverses of the pivots of the block elimination
    for k in range(K):
        A = D[k].copy()
        if k:
            A -= (Dn[k][:, None] * inv[k - 1]) * Up[k - 1][None, :]
        inv.append(np.linalg.inv(A))

    def apply_inverse(rhs):
        y = [None] * K
        for k in range(K):
            b = rhs[k] + (Dn[k] * y[k - 1] if k else 0.0)
            y[k] = inv[k] @ b
        for k in range(K - 2, -1, -1):
            y[k] = y[k] + inv[k] @ (Up[k] * y[k + 1])
        return y

    def residual(rhs, z):
        out = []
        for k in range(K):
            v = rhs[k] - D[k] @ z[k]
            if k: v = v + Dn[k] * z[k - 1]
            if k < K - 1: v = v + Up[k] * z[k + 1]
            out.append(v)
        return out

    def solution(rhs):
        z = apply_inverse(rhs)
        for _ in range(3):                  # iterative refinement
            z = [a + b for a, b in zip(z, apply_inverse(residual(rhs, z)))]
        return z
    full = [np.zeros(m) for _ in range(K)]; full[-1][-1] = 1.0
    h = solution(full)
    t = solution([h[k] * Fx[k] for k in range(K)])
    u = solution(Fx)
    shape = tuple(a + 1 for a in n)
    return [np.stack(z, axis=1).reshape(shape) for z in (h, t, u)]


def certified_bounds(n, clique, r):
    up, down, fitness = rates(n, clique, r)
    h, t, u = solve(n, up, down, fitness)
    e1 = 2.0 ** -37
    e2 = e1 * (float(u.max()) + 2.0)
    total, c = sum(n), len(n)
    states = list(product(*[range(m + 1) for m in n]))
    tables = []
    for z in (h - e1 * u, h + e1 * u, t * (1 - 2.0 ** -40) - e2 * u, t * (1 + 2.0 ** -40) + e2 * u, u * (1 + 2.0 ** -30)):
        tables.append(dict(zip(states, np.rint(z * SCALE).astype(object).ravel().tolist())))
    hm, hp, tm, tp, upp = tables = [{x: int(v) for x, v in T.items()} for T in tables]
    zero, full = (0,) * c, tuple(n)
    for T in tables: T[zero] = 0
    hm[full] = hp[full] = SCALE; tm[full] = tp[full] = upp[full] = 0
    for x in states:                        # the exact check
        if x == zero or x == full:
            continue
        s = [0, 0, 0, 0, 0]
        for j in range(c):
            for rate, step in ((up(x, j), 1), (down(x, j), -1)):
                if rate:
                    y = x[:j] + (x[j] + step,) + x[j + 1:]
                    for i, T in enumerate(tables):
                        s[i] += rate * (T[x] - T[y])
        f = fitness(x)
        if not (s[0] <= 0 and s[1] >= 0 and s[2] <= f * hm[x] and s[3] >= f * hp[x] and s[4] >= f * SCALE):
            raise SystemExit(f"NOT certified: an inequality fails at the state {x}")
    unit = [tuple(int(i == j) for i in range(c)) for j in range(c)]
    if not all(0 < hm[e] <= hp[e] for e in unit):               # these numbers are the denominators below
        raise SystemExit("NOT certified: a bound for a fixation probability is not positive")
    H = [Fraction(hm[e], SCALE) for e in unit]
    T = [Fraction(tp[e], SCALE) for e in unit]
    U = [Fraction(upp[e], SCALE) for e in unit]
    pooled = sum(a * b for a, b in zip(n, T)) / sum(a * b for a, b in zip(n, H))
    equal = sum(a * b / g for a, b, g in zip(n, T, H)) / total
    unconditional = sum(a * b for a, b in zip(n, U)) / total
    single = [(Fraction(tm[e], hp[e]), Fraction(tp[e], hm[e])) for e in unit]      # E_v[T | fixation], v in layer 1, ..., c
    return pooled, equal, unconditional, single, len(states)


def complete_graph(N, r):
    """Exact conditional time (the same for all starts) and absorption time of K_N."""
    if r == 1:
        return Fraction((N - 1) ** 2), (N - 1) * sum(Fraction(1, k) for k in range(1, N))
    s = r - 1
    con = unc = Fraction(0)
    for k in range(1, N):
        visits = (1 + r) / r * (1 - r ** -(N - k)) / (1 - r ** -N)      # expected visits to k from one mutant
        cond = visits * (1 - r ** -k) / (1 - 1 / r)                     # the same, given fixation
        hold = (N - 1) * (N + s * k) / ((r + 1) * k * (N - k))          # steps per visit
        con += cond * hold; unc += visits * hold
    return con, unc


def decimals(k): return f"{k // 10 ** 6}.{k % 10 ** 6:06d}"                # k millionths
def up6(x): return decimals(int(-((-x * 10 ** 6) // 1)))                  # x > 0 rounded up / down to 6 decimals, exactly
def dn6(x): return decimals(int((x * 10 ** 6) // 1))


if __name__ == "__main__":
    layers = sys.argv[1].split(",")
    n = tuple(int(a.rstrip("k")) for a in layers)
    clique = [a.endswith("k") for a in layers[:-1]] + [True]
    N = sum(n)
    for arg in sys.argv[2:]:
        r = Fraction(arg)
        pooled, equal, unc, single, states = certified_bounds(n, clique, r)
        con_K, unc_K = complete_graph(N, r)
        print(f"G({','.join(layers)}) N={N} r={r} states={states}: certified")
        for name, a, b in (("T_con", pooled, con_K), ("T_eq ", equal, con_K), ("T_unc", unc, unc_K)):
            print(f"   {name} <= {up6(a)}   K_N >= {dn6(b)}   ratio <= {up6(a / b)}   "
                  f"{'G is faster' if a < b else 'no conclusion'}")
        for j, (a, b) in enumerate(single):
            print(f"   conditional time from a vertex of layer {j + 1} ({n[j]} vertices): [{dn6(a)}, {up6(b)}]   "
                  f"{'faster than K_N' if b < con_K else 'slower than K_N' if a > con_K else 'no conclusion'}")
        sys.stdout.flush()
