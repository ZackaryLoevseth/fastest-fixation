# update_rules_certificate.py
#
# Remark 4.2.  Proves in rational arithmetic that on the four graphs below (nine vertices, graph6 format) the neutral
# absorption time from nine distinct types is larger under death-Birth than under Birth-death updating.
#
# T(A) is the mean time until one lineage is left if the set A of vertices is occupied (see update_rules_all_graphs.cpp).
# Floating point gives approximate values, which are rounded to multiples of 2^-40.  If the rounded values t satisfy
#     lo <= sum_{v in A} sum_{u ~ v} q(v,u) (t(A) - t(A - v + u)) <= hi      for every set A with at least two elements,
# then t(A)/hi <= T(A) <= t(A)/lo, because the matrix of the equations has a nonnegative inverse.
from fractions import Fraction
import numpy as np

GRAPHS = ["HCQQThi", "HCQbQqc", "HCQQT`i", "HCOcbQU"]

def edges(s):
    n = ord(s[0]) - 63
    bits = [((ord(ch) - 63) >> (5 - i)) & 1 for ch in s[1:] for i in range(6)]
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    return n, [e for e, b in zip(pairs, bits) if b]

def bounds(n, E, rule):
    nb = [[] for _ in range(n)]
    for i, j in E:
        nb[i].append(j); nb[j].append(i)
    d = [len(x) for x in nb]
    q = lambda v, u: Fraction(1, d[u] if rule == "Bd" else d[v])
    sets = [[] for _ in range(n + 1)]
    for A in range(1, 1 << n):
        sets[bin(A).count("1")].append(A)
    T = {A: 0.0 for A in sets[1]}
    for k in range(2, n + 1):
        pos = {A: i for i, A in enumerate(sets[k])}
        M, b = np.zeros((len(pos), len(pos))), np.ones(len(pos))
        for A, i in pos.items():
            for v in range(n):
                if A >> v & 1:
                    for u in nb[v]:
                        rate, B = float(q(v, u)), (A & ~(1 << v)) | (1 << u)
                        M[i, i] += rate
                        if A >> u & 1: b[i] += rate * T[B]
                        else: M[i, pos[B]] -= rate
        x = np.linalg.solve(M, b)
        for A, i in pos.items():
            T[A] = x[i]
    t = {A: Fraction(round(T[A] * 2**40), 2**40) for A in T}
    res = [sum(q(v, u) * (t[A] - t[(A & ~(1 << v)) | (1 << u)]) for v in range(n) if A >> v & 1 for u in nb[v])
           for k in range(2, n + 1) for A in sets[k]]
    full = (1 << n) - 1
    return n * t[full] / max(res), n * t[full] / min(res)

for s in GRAPHS:
    n, E = edges(s)
    bd, db = bounds(n, E, "Bd"), bounds(n, E, "dB")
    print(s, "edges", " ".join("%d-%d" % e for e in E))
    print("   Bd in [%.8f, %.8f]   dB in [%.8f, %.8f]   dB > Bd proved: %s"
          % (float(bd[0]), float(bd[1]), float(db[0]), float(db[1]), db[0] > bd[1]))
