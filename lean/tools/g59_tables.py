#!/usr/bin/env python3
"""Makes the number tables behind `Fixation.fifty_nine`.

    python3 tools/g59_tables.py OUTPUT_FOLDER        (numpy and scipy; about 20 seconds)

It writes G59/TableHP.lean, G59/TableHM.lean, G59/TableTP.lean, G59/TableUP.lean, G59/Values.lean and
K59/Tables.lean.  Copy them into Fixation/ to replace the ones there.

Nothing here has to be trusted.  The tables are found with floating-point linear algebra and rounded to
integers; the proof only uses inequalities between these integers, and Lean's kernel checks every one of
them.  This script checks the same inequalities in exact integer arithmetic before it writes a file.
On another machine the last bits of an entry can differ.  The new tables are then just as good.

What the tables mean.  G59 has layers of 1, 4, 7, 15 and 32 vertices.  Consecutive layers are completely
joined and the layer of 32 is a clique.  A state is (x0, .., x4), the number of mutants in each layer:
2 * 5 * 8 * 16 * 33 = 42,240 states.  The fitness is r = 1 + y / 100 with 0 <= y <= 1.  Each table gives a
polynomial in y for each state by its control values in Bernstein form.  With P one step of the process:

    hp   hp >= P hp,          hp(all mutants) >= 1     upper bound for the fixation probability
    hm   hm <= P hm,          hm(all mutants) <= 1     lower bound for the fixation probability
    tp   tp >= P tp + hp                               upper bound for E[T; fixation]
    up   up >= P up + 1                                upper bound for E[T]

For the complete graph on 59 vertices a state is the number of mutants, and the bounds point the other way:
kp >= P kp, km <= P km, kt <= P kt + km, ku <= P ku + 1.
"""
import os
import sys
from fractions import Fraction as Fr
from math import ceil, comb, lcm

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

SH, ST, SU = 31, 20, 20      # scales of hp and hm, of tp, of up: the entry is the value times 2^scale
HK, TK = 60, 50              # scales of kp and km, of kt and ku
Y1 = 0.01                    # r runs from 1 to 1 + Y1

# ------------------------------------------------------------------------------------------------------------
# The graph on 59 vertices, by numbers of mutants in the five layers
# ------------------------------------------------------------------------------------------------------------
n = np.array([1, 4, 7, 15, 32])
c, N = 5, 59
shape = tuple(int(v) + 1 for v in n)
S = int(np.prod(shape))
A = np.zeros((c, c), int)
for j in range(c - 1):
    A[j, j + 1] = A[j + 1, j] = 1
A[c - 1, c - 1] = 1
deg = A @ n - np.diag(A)
L = lcm(*map(int, deg))
w = np.array([L // int(v) for v in deg])
x = np.indices(shape).reshape(c, -1)
size = x.sum(0)
inner = (size > 0) & (size < N)
up = (n[:, None] - x) * ((A * w[None, :]) @ x)            # rate for one more mutant in layer j (times r)
dn = x * ((A * w[None, :]) @ (n[:, None] - x))            # rate for one mutant fewer in layer j
stride = [int(np.prod(shape[j + 1:])) for j in range(c)]
I = np.arange(S)


def generator(u, v):
    rows, cols, vals = [], [], []
    diag = np.zeros(S)
    for j in range(c):
        for rate, sg in ((u[j], 1), (v[j], -1)):
            m = (rate > 0) & inner
            rows.append(I[m]); cols.append(I[m] + sg * stride[j]); vals.append(-rate[m].astype(float))
            diag[m] += rate[m]
    rows.append(I); cols.append(I); vals.append(diag)
    return sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(S, S))


L0, L1 = generator(up, dn), generator(up, 0 * dn)         # (total fitness) L (1 - P) = L0 + s L1, s = r - 1


def solver():
    """Exact block elimination in the last coordinate, with three rounds of refinement, at the midpoint."""
    m, K = int(np.prod(shape[:-1])), shape[-1]
    M = (L0 + Y1 / 2 * L1 + sp.diags(np.where(inner, 0.0, 1.0))).tocsr()
    ix = I.reshape(m, K)
    Aq, Uq, Dq = [], [], []
    for k in range(K):
        J = ix[:, k]
        Aq.append(M[J][:, J].toarray())
        Uq.append(np.asarray(M[J][:, ix[:, k + 1]].diagonal()) if k < K - 1 else None)
        Dq.append(np.asarray(M[J][:, ix[:, k - 1]].diagonal()) if k else None)
    inv = []
    for k in range(K):
        inv.append(np.linalg.inv(Aq[k] - ((Dq[k][:, None] * inv[k - 1]) * Uq[k - 1][None, :] if k else 0)))

    def solve(b):
        b = b.reshape(m, K)
        z = [None] * K
        z[0] = inv[0] @ b[:, 0]
        for k in range(1, K):
            z[k] = inv[k] @ (b[:, k] - Dq[k] * z[k - 1])
        for k in range(K - 2, -1, -1):
            z[k] = z[k] - inv[k] @ (Uq[k] * z[k + 1])
        return np.stack(z, 1).reshape(-1)

    def refined(b):
        f = solve(b)
        for _ in range(3):
            f = f + solve(b - M @ f)
        return f
    return refined


def to_bernstein(cs):
    """Coefficients in s - Y1/2  ->  control values on 0 <= s <= Y1."""
    dg = len(cs) - 1
    q = [0] * (dg + 1)
    for k, ck in enumerate(cs):
        for i in range(k + 1):
            q[i] = q[i] + ck * Y1 ** k * comb(k, i) * (-0.5) ** (k - i)
    return [sum(comb(j, k) / comb(dg, k) * q[k] for k in range(j + 1)) for j in range(dg + 1)]


def from_bernstein(b):
    dg = len(b) - 1
    q = [sum((-1) ** (k - j) * comb(dg, k) * comb(k, j) * b[j] for j in range(k + 1)) for k in range(dg + 1)]
    o = [0] * (dg + 1)
    for k in range(dg + 1):
        for i in range(k + 1):
            o[i] = o[i] + q[k] * comb(k, i) * 0.5 ** (k - i) / Y1 ** i
    return o


def g59_tables():
    solve = solver()
    Z = np.zeros(S)
    phi0, phi1 = L * (N + Y1 / 2 * size).astype(float), L * size.astype(float)

    def polysolve(m, rhs, full, err, sgn):
        a = []
        for k in range(m + 1):
            b = np.where(inner, rhs[k] + sgn * err[k] - (L1 @ a[k - 1] if k else 0), 0.0)
            b[-1] = full if k == 0 else 0.0
            a.append(solve(b))
        return a

    def family(m, rhs, full, slack, sgn):
        """Degree-m solution; its error term of degree m + 1 is made to have the right sign."""
        err = [Z] * (m + 2)
        for _ in range(3):
            a = polysolve(m, rhs, full, [e + (slack if i == 0 else 0) for i, e in enumerate(err)], sgn)
            cc = sgn * np.where(inner, L1 @ a[m] - rhs[m + 1], 0.0) * Y1 ** (m + 1)
            err = from_bernstein([np.where(cc * (-1) ** (m + 1 - j) > 0, np.abs(cc) / 2 ** m, 0.0)
                                  for j in range(m + 2)])
        return a

    def times_phi(a):
        return [(phi0 * a[k] if k < len(a) else 0) + (phi1 * a[k - 1] if k else 0) for k in range(len(a) + 1)]

    hb = polysolve(0, [Z, Z], 1.0, [Z, Z], 1)[0]
    hp = family(2, [Z] * 4, 1.0, 3e-8 * hb * phi0 * inner, +1)
    hm = family(2, [Z] * 4, 1.0, 3e-8 * hb * phi0 * inner, -1)
    tp = family(2, times_phi(hp), 0.0, 1e-4 * hb * phi0 * inner, +1)
    uq = family(1, [phi0 * inner, phi1 * inner, Z], 0.0, 1e-5 * phi0 * inner, +1)

    def rounded(a, scale):
        return [np.rint(b * 2.0 ** scale).astype(np.int64) for b in to_bernstein(a)]
    return dict(hp=rounded(hp, SH), hm=rounded(hm, SH), tp=rounded(tp, ST), up=rounded(uq, SU))


def g59_check(tab):
    """The inequalities of `superAt`, `subAt` and `superAt'` (Fixation/G59/Check.lean), in exact integers."""
    def obj(a):
        return np.array([int(v) for v in a], dtype=object)
    U, D = [obj(v) for v in up], [obj(v) for v in dn]
    US, DS, sz = sum(U), sum(D), obj(size)

    def shifted(F, j, sg):
        o = np.zeros(S, dtype=object)
        st = stride[j]
        if sg > 0:
            o[:-st] = F[st:]
        else:
            o[st:] = F[:-st]
        return o

    def sides(F, g, mul):
        F = [obj(f) for f in F]
        P = [mul * sum(U[j] * shifted(f, j, 1) + D[j] * shifted(f, j, -1) for j in range(5)) + L * N * gk
             for f, gk in zip(F, g)]
        Q = [mul * sum(101 * U[j] * shifted(f, j, 1) + 100 * D[j] * shifted(f, j, -1) for j in range(5))
             + L * (100 * N + sz) * gk for f, gk in zip(F, g)]
        a = [mul * (US + DS) * f for f in F]
        b = [mul * (101 * US + 100 * DS) * f for f in F]
        if len(F) == 3:
            return [(P[0], a[0]), (200 * P[1] + Q[0], 200 * a[1] + b[0]),
                    (100 * P[2] + 2 * Q[1], 100 * a[2] + 2 * b[1]), (Q[2], b[2])]
        return [(P[0], a[0]), (100 * P[1] + Q[0], 100 * a[1] + b[0]), (Q[1], b[1])]
    bad = {'hp': [int((l > r)[inner].sum()) for l, r in sides(tab['hp'], [0, 0, 0], 1)],
           'hm': [int((l < r)[inner].sum()) for l, r in sides(tab['hm'], [0, 0, 0], 1)],
           'tp': [int((l > r)[inner].sum())
                  for l, r in sides(tab['tp'], [obj(h) for h in tab['hp']], 2 ** (SH - ST))],
           'up': [int((l > r)[inner].sum()) for l, r in sides(tab['up'], [2 ** SU] * 2, 1)]}
    ends = (all(int(v[-1]) >= 2 ** SH for v in tab['hp']) and all(int(v[-1]) <= 2 ** SH for v in tab['hm'])
            and all(int(v[0]) == 0 for v in tab['hm']))
    small = all(int(v.min()) >= 0 and int(v.max()) < 2 ** 32 for vs in tab.values() for v in vs)
    print('G59, violated inequalities:', bad, ' end values right:', ends, ' entries fit 32 bits:', small)
    assert not any(map(any, bad.values())) and ends and small


# ------------------------------------------------------------------------------------------------------------
# The complete graph on 59 vertices, by the number of mutants, in exact fractions
# ------------------------------------------------------------------------------------------------------------
ks = range(60)
rate = [k * (59 - k) for k in ks]
half = Fr(1, 2)
ZK = [Fr(0)] * 60


def k59_tables():
    Um, Dm = [Fr(v) * (1 + half / 100) for v in rate], [Fr(v) for v in rate]
    phi0, phi1 = [58 * (59 + half * k / 100) for k in ks], [Fr(58 * k, 100) for k in ks]
    ins = [Fr(1) if 0 < k < 59 else Fr(0) for k in ks]

    def tri(b, full):
        al, be = [Fr(0)] * 60, [Fr(0)] * 60
        for q in range(1, 59):
            den = Um[q] + Dm[q] - Dm[q] * al[q - 1]
            al[q] = Um[q] / den
            be[q] = (b[q] + Dm[q] * be[q - 1]) / den
        f = [Fr(0)] * 60
        f[59] = Fr(full)
        for q in range(58, 0, -1):
            f[q] = al[q] * f[q + 1] + be[q]
        return f

    def lead(f):
        return [Fr(0)] + [Fr(rate[k], 100) * (f[k] - f[k + 1]) for k in range(1, 59)] + [Fr(0)]

    def bern(a):
        dg = len(a) - 1
        q = [[Fr(0)] * 60 for _ in range(dg + 1)]
        for k, ck in enumerate(a):
            for i in range(k + 1):
                f = comb(k, i) * (-half) ** (k - i)
                q[i] = [u + f * v for u, v in zip(q[i], ck)]
        return [[sum(Fr(comb(j, k), comb(dg, k)) * q[k][z] for k in range(j + 1)) for z in ks]
                for j in range(dg + 1)]

    def unbern(b):
        dg = len(b) - 1
        q = [[sum((-1) ** (k - j) * comb(dg, k) * comb(k, j) * b[j][z] for j in range(k + 1)) for z in ks]
             for k in range(dg + 1)]
        o = [[Fr(0)] * 60 for _ in range(dg + 1)]
        for k in range(dg + 1):
            for i in range(k + 1):
                o[i] = [u + comb(k, i) * half ** (k - i) * v for u, v in zip(o[i], q[k])]
        return o

    def family(m, rhs, full, slack, sgn):
        err = [ZK] * (m + 2)
        for _ in range(3):
            a = []
            for k in range(m + 1):
                prev = lead(a[k - 1]) if k else ZK
                a.append(tri([rhs[k][q] + sgn * (err[k][q] + (slack[q] if k == 0 else 0)) - prev[q]
                              for q in ks], full if k == 0 else 0))
            a = [[Fr(int(v * 2 ** 90), 2 ** 90) for v in ak] for ak in a]
            top = lead(a[m])
            cc = [sgn * (top[q] - rhs[m + 1][q]) for q in ks]
            err = unbern([[abs(v) / 2 ** m if v * (-1) ** (m + 1 - j) > 0 else Fr(0) for v in cc]
                          for j in range(m + 2)])
        return a

    def times_phi(a):
        return [[(phi0[q] * a[k][q] if k < len(a) else 0) + (phi1[q] * a[k - 1][q] if k else 0) for q in ks]
                for k in range(len(a) + 1)]

    def rounded(a, scale):
        return [[round(v * 2 ** scale) for v in b] for b in bern(a)]
    m, eps = 3, Fr(1, 2 ** 44)
    kp = family(m, [ZK] * (m + 2), 1, [eps * v for v in ins], +1)
    km = family(m, [ZK] * (m + 2), 1, [eps * v for v in ins], -1)
    kt = family(m, times_phi(km), 0, [1000 * eps * v for v in ins], -1)
    ku = family(m, [[phi0[q] * ins[q] for q in ks], [phi1[q] * ins[q] for q in ks]] + [ZK] * m, 0,
                [1000 * eps * v for v in ins], -1)
    return dict(kp=rounded(kp, HK), km=rounded(km, HK), kt=rounded(kt, TK), ku=rounded(ku, TK))


def k59_check(tab):
    def sides(F, g, mul):
        P = [[mul * rate[k] * (f[k + 1] + f[k - 1]) + 58 * 59 * h[k] for k in range(1, 59)] for f, h in zip(F, g)]
        Q = [[mul * (101 * rate[k] * f[k + 1] + 100 * rate[k] * f[k - 1]) + 58 * (5900 + k) * h[k]
              for k in range(1, 59)] for f, h in zip(F, g)]
        a = [[mul * 2 * rate[k] * f[k] for k in range(1, 59)] for f in F]
        b = [[mul * 201 * rate[k] * f[k] for k in range(1, 59)] for f in F]
        m, o = len(F) - 1, []
        for j in range(m + 2):
            def mix(p, q):
                return [(100 * comb(m, j) * p[j][i] if j <= m else 0) + (comb(m, j - 1) * q[j - 1][i] if j else 0)
                        for i in range(58)]
            o.append((mix(P, Q), mix(a, b)))
        return o
    z = [[0] * 60] * 4

    def count(pairs, op):
        return [sum(op(l, r) for l, r in zip(ls, rs)) for ls, rs in pairs]
    bad = {'kp': count(sides(tab['kp'], z, 1), lambda l, r: l > r),
           'km': count(sides(tab['km'], z, 1), lambda l, r: l < r),
           'kt': count(sides(tab['kt'], tab['km'], 2 ** (HK - TK)), lambda l, r: l < r),
           'ku': count(sides(tab['ku'], [[2 ** TK] * 60] * 4, 1), lambda l, r: l < r)}
    print('K59, violated inequalities:', bad)
    assert not any(map(any, bad.values()))


# ------------------------------------------------------------------------------------------------------------
# The last inequalities: homogeneous polynomials in y and z = 1 - y whose coefficients are all positive
# ------------------------------------------------------------------------------------------------------------
sizes = [int(v) for v in n]


def hom(b):
    """Control values -> coefficients of y^j z^(d-j)."""
    return [comb(len(b) - 1, k) * b[k] for k in range(len(b))]


def mul(a, b):
    o = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            o[i + j] += u * v
    return o


def sub(a, b):
    return [u - v for u, v in zip(a, b)]


def lift(a, k):
    return mul(a, [comb(k, i) for i in range(k + 1)])


def site_bounds(tp, hm, kp, kt, den=10 ** 5):
    """Linear q_j(y) with 2 tp_j <= q_j hm_j for each layer j and sum n_j q_j kp < 59 kt (linear program)."""
    tau = [lift(hom([tp[i][j] for i in range(3)]), 1) for j in range(5)]
    eta = [hom([hm[i][j] for i in range(3)]) for j in range(5)]
    kh, right = hom(kp), lift([59 * v for v in hom(kt)], 1)
    rows, rhs = [], []
    for j in range(5):
        for e in range(4):
            row = [0.0] * 11
            for i in range(2):
                if 0 <= e - i <= 2:
                    row[2 * j + i] -= eta[j][e - i] / 2 ** 31
            rows.append(row); rhs.append(-2 * tau[j][e] / 2 ** 31)
    for e in range(5):
        row = [0.0] * 11
        for j in range(5):
            for i in range(2):
                if 0 <= e - i <= 3:
                    row[2 * j + i] += sizes[j] * kh[e - i] / 2 ** 60
        row[10] = right[e] / 2 ** 60
        rows.append(row); rhs.append(right[e] / 2 ** 60)
    lp = linprog([0] * 10 + [-1], A_ub=rows, b_ub=rhs, bounds=[(None, None)] * 11, method='highs')
    assert lp.status == 0
    q = [[int(ceil(lp.x[2 * j + i] * den)) + 1 for i in range(2)] for j in range(5)]
    site = [sub(mul(q[j], eta[j]), [2 * den * v for v in tau[j]]) for j in range(5)]
    total = [0] * 5
    for j in range(5):
        total = [a + sizes[j] * b for a, b in zip(total, mul(q[j], kh))]
    return q, site, sub([den * v for v in right], total)


NB = '\u00a0'


def poly(cs):
    d, ts = len(cs) - 1, []
    for j, cf in enumerate(cs):
        a = '' if j == 0 else (' * y' if j == 1 else f' * y ^ {j}')
        b = '' if d - j == 0 else (' * z' if d - j == 1 else f' * z ^ {d - j}')
        ts.append(f'{cf}{a}{b}'.replace(' ', NB))
    return ' + '.join(ts)


def wrap(s, ind='    ', width=100):
    o, line = [], ind
    for tok in s.split(' '):
        if len(line) + len(tok) > width:
            o.append(line.rstrip(' ')); line = ind
        line += tok + ' '
    o.append(line.rstrip(' '))
    return '\n'.join(o).replace(NB, ' ')


def bern_poly(b):
    return '(' + poly(hom(b)) + ')'


def last_inequality(name, text, lhs, rhs, cs, strict, homogeneous):
    assert all(v > 0 for v in cs), name
    s = (f'/-- {text} -/\ntheorem {name} {{y z : ℝ}} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : y + z = 1) :\n'
         + wrap(lhs + (' <' if strict else ' ≤')) + '\n' + wrap(rhs + ' := by', '      ') + '\n')
    if not homogeneous:
        s += '  have e : z = 1 - y := by linarith\n'
    s += wrap(('have h1 : 0 ' + ('<' if strict else '≤') + ' ').replace(' ', NB) + poly(cs) + ' := by',
              '  ').replace('\n  ', '\n      ') + '\n'
    s += ('    rcases hy.eq_or_lt with rfl | hy\n    · have h2 : z = 1 := by linarith\n      subst h2\n'
          '      norm_num\n    · positivity\n') if strict else '    positivity\n'
    s += '  refine ' + ('lt_of_sub_pos' if strict else 'le_of_sub_nonneg') + ' (h1.trans_eq ?_)\n'
    return s + ('' if homogeneous else '  rw [e]\n') + '  ring\n'


# ------------------------------------------------------------------------------------------------------------
# The Lean files
# ------------------------------------------------------------------------------------------------------------
G_TEXT = {'hp': 'upper bound for the fixation probability, scale 2^31',
          'hm': 'lower bound for the fixation probability, scale 2^31',
          'tp': 'upper bound for `E[T; fixation]`, scale 2^20',
          'up': 'upper bound for `E[T]`, scale 2^20'}
K_TEXT = {'kp': 'upper bound for the fixation probability, scale 2^60',
          'km': 'lower bound for the fixation probability, scale 2^60',
          'kt': 'lower bound for `E[T; fixation]`, scale 2^50',
          'ku': 'lower bound for `E[T]`, scale 2^50'}


def packed(v):
    return hex(int.from_bytes(b''.join(int(e).to_bytes(4, 'little') for e in v), 'little'))


def write(path, lines):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    print(path, os.path.getsize(path), 'bytes')


def write_g59(out, tab):
    for key, text in G_TEXT.items():
        o = ['import Mathlib.Data.Nat.Notation', '', '/-!',
             '# Number table for the graph on 59 vertices with layers 1, 4, 7, 15, 32', '',
             f'{text[0].upper() + text[1:]}.', '',
             'Generated by `tools/g59_tables.py`.  Each table is a list of 80 numbers, one for every',
             '`(x₀, x₁, x₂)` with `x₀ ≤ 1`, `x₁ ≤ 4`, `x₂ ≤ 7`, at place `x₂ + 8 (x₁ + 5 x₀)`.  Such a number packs',
             '16 · 33 entries of 32 bits; the entry for `(x₃, x₄)` starts at bit `32 (x₄ + 33 x₃)`.  Here `x j` is',
             'the number of mutants in layer `j`.  The tables 0, 1, 2 are the control values in Bernstein form on',
             'the interval `1 ≤ r ≤ 1.01`.', '',
             'Nothing in this file has to be trusted: the proofs only use inequalities between these numbers, which',
             'the kernel checks.', '-/', '', 'set_option linter.style.longLine false', '', 'namespace Fixation.G59', '']
        for i, v in enumerate(tab[key]):
            o.append(f'/-- {text}, control value {i}. -/')
            o.append(f'def {key}{i} : List ℕ := [')
            o.append(',\n'.join('  ' + packed(v[b * 528:(b + 1) * 528]) for b in range(80)) + ']')
            o.append('')
        write(os.path.join(out, 'G59', f'Table{key.upper()}.lean'), o + ['end Fixation.G59\n'])


def write_k59(out, tab):
    o = ['import Mathlib.Data.Nat.Notation', '', '/-!', '# Number tables for the complete graph on 59 vertices', '',
         'Generated by `tools/g59_tables.py`.  Entry `k` belongs to the states with `k` mutants.  The tables 0,',
         '1, 2, 3 are the control values in Bernstein form on the interval `1 ≤ r ≤ 1.01`.  Nothing in this file',
         'has to be trusted: the proofs only use inequalities between these numbers, which the kernel checks.', '-/', '',
         'namespace Fixation.K59', '']
    for key, vs in tab.items():
        for i, v in enumerate(vs):
            o.append(f'/-- {K_TEXT[key]}, control value {i}. -/')
            o.append(f'def {key}{i} : List ℕ := [')
            o.append(',\n'.join('  ' + ', '.join(map(str, v[a:a + 4])) for a in range(0, 60, 4)) + ']')
            o.append('')
    write(os.path.join(out, 'K59', 'Tables.lean'), o + ['end Fixation.K59\n'])


def write_values(out, tab, ktab):
    start = {k: [[int(v[i]) for i in stride] for v in vs] for k, vs in tab.items()}   # one mutant, in layer j
    kp, kt, ku = ([v[1] for v in ktab[k]] for k in ('kp', 'kt', 'ku'))

    def total(key, m):
        return [sum(sizes[j] * start[key][i][j] for j in range(5)) for i in range(m)]
    T, H, Uu = total('tp', 3), total('hm', 3), total('up', 2)
    q, site, equal = site_bounds(start['tp'], start['hm'], kp, kt)
    qs = [sum(sizes[j] * q[j][i] for j in range(5)) for i in range(2)]
    parts = [last_inequality('pooled_lt', 'The last inequality for the pooled conditional time.',
                             f'2 * {bern_poly(T)} * {bern_poly(kp)}', f'{bern_poly(kt)} * {bern_poly(H)}',
                             sub(mul(hom(kt), hom(H)), [2 * v for v in mul(hom(T), hom(kp))]), True, True),
             last_inequality('absorption_lt', 'The last inequality for the absorption time.',
                             f'2 ^ 30 * {bern_poly(Uu)}', f'59 * {bern_poly(ku)}',
                             sub([59 * v for v in hom(ku)], [2 ** 30 * v for v in lift(hom(Uu), 2)]), True, False)]
    for j in range(5):
        parts.append(last_inequality(
            f'site{j}_le', f'The conditional time from a vertex of layer {j}, in units of 1024 steps.',
            f'200000 * {bern_poly([start["tp"][i][j] for i in range(3)])}',
            f'{bern_poly(q[j])} * {bern_poly([start["hm"][i][j] for i in range(3)])}', site[j], False, False))
    parts.append(last_inequality('sites_lt', 'The last inequality for the equal-site mean.',
                                 f'{bern_poly(qs)} * {bern_poly(kp)}', f'5900000 * {bern_poly(kt)}', equal, True, False))
    unit = ['1 0 0 0 0', '0 1 0 0 0', '0 0 1 0 0', '0 0 0 1 0', '0 0 0 0 1']
    values = []
    for key, m in (('hm', 3), ('tp', 3), ('up', 2)):
        eqs = [f'look {key}{i} {unit[j]} = {start[key][i][j]}' for i in range(m) for j in range(5)]
        body = ' ∧\n    '.join(' ∧ '.join(eqs[a:a + 2]) for a in range(0, len(eqs), 2))
        values.append(f'theorem {key}_start : {body} := by\n  decide +kernel\n')
    write(os.path.join(out, 'G59', 'Values.lean'), [
        'import Fixation.G59.Check', 'import Fixation.G59.TableHM', 'import Fixation.G59.TableTP',
        'import Fixation.G59.TableUP', 'import Mathlib.Tactic', '', '/-!',
        'Values of the tables for a single mutant, and the last inequalities.  `y` is `100 (r - 1)`, and `z`',
        'is `1 - y`.  Generated by `tools/g59_tables.py`.', '-/', '', 'namespace Fixation.G59', '',
        '/-! ### Values of the tables -/', '', '\n'.join(values) + '\n/-! ### The last inequalities -/', '',
        '\n'.join(parts) + '\nend Fixation.G59\n'])
    print('\nCertified bounds (steps)')
    for y in (Fr(0), Fr(1, 10), Fr(1, 2), Fr(1)):
        def at(b, scale):
            return sum(cf * y ** j * (1 - y) ** (len(b) - 1 - j) for j, cf in enumerate(hom(b))) / Fr(2 ** scale)
        t = [at([v[j] for v in start['tp']], ST) for j in range(5)]
        h = [at([v[j] for v in start['hm']], SH) for j in range(5)]
        print(f'  r = {float(1 + y / 100):.3f}:  G59 at most: pooled {float(at(T, ST) / at(H, SH)):.4f}, equal-site '
              f'{float(sum(a * u / v for a, u, v in zip(sizes, t, h)) / 59):.4f}, absorption {float(at(Uu, SU) / 59):.4f}.'
              f'  K59 at least: conditional {float(at(kt, TK) / at(kp, HK)):.4f}, absorption {float(at(ku, TK)):.4f}')


def main():
    out = sys.argv[1]
    tab = g59_tables()
    g59_check(tab)
    ktab = k59_tables()
    k59_check(ktab)
    write_g59(out, tab)
    write_k59(out, ktab)
    write_values(out, tab, ktab)


if __name__ == '__main__':
    main()
