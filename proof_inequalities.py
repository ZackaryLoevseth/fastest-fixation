"""proof_inequalities.py

Evaluates the statements of Section 2 on small random graphs and the displayed inequalities of Sections 4 to 7 for concrete
parameters, as a test for slips.  Nothing here is part of a proof: the proofs in the paper are for all graphs and all
parameters.  Lemma 2.1, the drift in Lemma 2.2, the graph of Section 5 and Section 6 are checked in rational arithmetic, the rest
in floating point with a tolerance of 1e-9.

Run:  python3 proof_inequalities.py [2] [4] [5] [6] [7]      (needs numpy; half a minute for all five sections)
"""
import math, random, sys
from fractions import Fraction as Fr
from itertools import product
import numpy as np

EPS = 1e-9
bad = []


def need(ok, what):
    """record a violated inequality"""
    if not ok:
        bad.append(what)
        print('   VIOLATED:', what)


# ------------------------------------------------------------------------------------------------------------ Section 2

def small_graph(rng):
    """a random connected graph with 3 to 6 vertices: list of the neighbours of every vertex"""
    while True:
        n, p = rng.randint(3, 6), rng.choice((.3, .5, .8, 1))
        nb = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u):
                if rng.random() < p:
                    nb[u].append(v)
                    nb[v].append(u)
        reached, new = {0}, [0]
        while new:
            for v in nb[new.pop()]:
                if v not in reached:
                    reached.add(v)
                    new.append(v)
        if len(reached) == n:
            return nb


def moves(nb, X, r):
    """The process in continuous time at the state X (a bit mask of the mutants), from its definition: every mutant
    reproduces at rate r, every resident at rate 1, and the offspring goes to a uniform neighbour.  Pairs (rate, state)."""
    for u, near in enumerate(nb):
        mutant = X >> u & 1
        for v in near:
            yield (r if mutant else 1) / Fr(len(near)), X | 1 << v if mutant else X & ~(1 << v)


def drifts(rng):
    """Lemma 2.1 and the drifts in Lemma 2.2 at every state of one graph, in rational arithmetic; returns the number of states"""
    nb = small_graph(rng)
    n, d = len(nb), [len(x) for x in nb]
    r = Fr(rng.randint(10, 40), 10)
    kind = rng.randrange(3)
    h = [Fr(1, d[v]) if kind == 0 else Fr(rng.randint(0, 50), rng.randint(1, 9)) if kind == 1 else Fr(rng.choice((0, 1, 1000)))
         for v in range(n)]
    tau = [sum(Fr(1, d[u]) for u in nb[v]) for v in range(n)]
    L = lambda q, u: q / d[u] * sum(h[v] for v in nb[u]) - tau[u] * h[u]
    total = lambda f: [sum((f[v] for v in range(n) if X >> v & 1), Fr(0)) for X in range(2 ** n)]
    H, phi = total(h), total([Fr(1, x) for x in d])
    a = min(d) * math.log(r)
    need(sum(tau) == n, 'the temperatures add up to N')
    for X in range(2 ** n):
        inside = [v for v in range(n) if X >> v & 1]
        outside = [v for v in range(n) if not X >> v & 1]
        mv = list(moves(nb, X, r))
        gen = sum(q * (H[Z] - H[X]) for q, Z in mv)                             # drift of h(X); that of h(Y) is its negative
        need(gen <= sum(L(r, u) for u in inside), 'Lemma 2.1(a)')
        need(-gen == sum(L(Fr(1), u) for u in outside)
             - (r - 1) * sum(h[u] * Fr(1, d[v]) for u in outside for v in nb[u] if X >> v & 1), 'Lemma 2.1(b)')
        need(sum(q * (phi[Z] - phi[X]) for q, Z in mv)
             == (r - 1) * sum(Fr(1, d[u] * d[v]) for u in inside for v in nb[u] if not X >> v & 1), 'Lemma 2.2(a), drift')
        need(sum(float(q) * (math.exp(-a * phi[Z]) - math.exp(-a * phi[X])) for q, Z in mv) <= EPS, 'Lemma 2.2(b), drift')
    return 2 ** n


def solve(nb, r):
    """fixation probability, E[T;fix] and E[T] in steps, E[T^c;fix] and E[T^c] in continuous time, from every state"""
    n = len(nb)
    S = 2 ** n
    Q = np.zeros((S, S))
    for X in range(1, S - 1):
        for q, Z in moves(nb, X, r):
            if Z != X:
                Q[X, Z] += q
                Q[X, X] -= q
    I = np.arange(1, S - 1)
    inverse = np.linalg.inv(-Q[np.ix_(I, I)])
    fix = np.zeros(S)
    fix[-1] = 1
    fix[I] = inverse @ Q[I, -1]
    F = np.array([n + (r - 1) * bin(X).count('1') for X in range(S)])
    res = [fix]
    for rhs in (F * fix, F, fix, np.ones(S)):
        z = np.zeros(S)
        z[I] = inverse @ rhs[I]
        res.append(z)
    return res


def lineages(nb):
    """E[C] and, for every v, N times the integral of P(C>t | Y_t=v) dt, from the coalescing lineages alone.  A state is the set
    of occupied vertices together with the position of the marked lineage Y."""
    n = len(nb)
    pi = np.array([1 / len(x) for x in nb])
    pi /= pi.sum()
    full = 2 ** n - 1
    states = [(full, v) for v in range(n)]
    index = {x: i for i, x in enumerate(states)}
    rates = []
    for S, y in states:                                                         # the list grows while we go through it
        for v in range(n):
            if S >> v & 1:
                for u in nb[v]:                                                 # the lineage at v jumps to u at rate 1/d_u
                    new = (S & ~(1 << v) | 1 << u, u if y == v else y)
                    if new[0] & new[0] - 1 and new not in index:
                        index[new] = len(states)
                        states.append(new)
                    rates.append((index[S, y], index.get(new, -1), 1 / len(nb[u])))
    Q = np.zeros((len(states),) * 2)
    for i, j, q in rates:
        Q[i, i] -= q
        if j >= 0:
            Q[i, j] += q
    start = np.zeros(len(states))
    start[:n] = pi
    occupation = np.linalg.solve(-Q.T, start)                                   # mean time in every state before all have met
    by_v = np.zeros(n)
    for (S, y), x in zip(states, occupation):
        by_v[y] += x
    return occupation.sum(), n * by_v / pi


def section_2():
    rng = random.Random(20261223)
    states = sum(drifts(rng) for _ in range(1500))
    print(f'2    Lemma 2.1 and the drifts in Lemma 2.2 at {states} states of 1500 random graphs, exact')
    close = lambda x, y, what: need(np.all(np.abs(np.asarray(x) / np.asarray(y) - 1) <= EPS), what)
    slope_ratio, second, count = 9, 9, 0
    for _ in range(4000):
        nb = small_graph(rng)
        n, d = len(nb), [len(x) for x in nb]
        r = rng.choice((1.0, 1.05, 1.3, 2.0, 3.7))
        fix, Tfix, T, cfix, c = solve(nb, r)
        phi = np.array([sum(1 / d[v] for v in range(n) if X >> v & 1) for X in range(2 ** n)])
        one = [1 << v for v in range(n)]
        inner = np.arange(1, 2 ** n - 1)
        need(np.all(fix[one] >= phi[one] / phi[-1] - EPS), 'Lemma 2.2(a)')
        need(np.all(1 - fix[inner] <= r ** (-min(d) * phi[inner]) + EPS), 'Lemma 2.2(b)')
        for steps, time in ((Tfix, cfix), (T, c)):
            need(np.all(n * time <= steps * (1 + EPS)) and np.all(steps <= r * n * time * (1 + EPS)), 'the inequality after (2.1)')
        con, unc = Tfix[one].sum() / fix[one].sum(), T[one].mean()
        s, k = r - 1, np.arange(1, n)
        KN = (n - 1) ** 2 if r == 1 else (n - 1) / s * ((1 / k + r / (n - k)) * (1 - r ** -k) * (1 - r ** (k - n))).sum() / (1 - r ** -n)
        if min(d) == max(d):
            need(con >= KN * (1 - EPS), 'Theorem 1.6')
        if min(d) == n - 1:
            close(con, KN, '(2.2)')
            need(unc >= (n - 1) / (2 * r) * math.log(n / 2), '(2.3)')
        if r == 1:
            count += 1
            EC, by_v = lineages(nb)
            close(con, n * EC, 'Lemma 2.3')
            close(Tfix[one] / fix[one], by_v, '(2.4)')
            e = 1e-4
            slope = (solve(nb, 1 + e)[0][one].sum() - solve(nb, 1 - e)[0][one].sum()) / n / (2 * e)
            slope_ratio = min(slope_ratio, con / (2 * n * (n - 1) * slope))
            second = min(second, con / (n * n * slope))
    need(second >= 1 - 1e-6 and slope_ratio >= 1 - 1e-6, 'Proposition 1.7 and Conjecture 1.8')
    print(f'2    the full chain on 4000 random graphs: (2.1) to (2.3), Lemma 2.2, Theorem 1.6; at r = 1 ({count} graphs) also Lemma 2.3 and (2.4)')
    print(f'2    at r = 1: smallest T_con/(N^2 rho\') = {second:.6f} (Proposition 1.7: at least 1), smallest T_con/(2N(N-1) rho\') = {slope_ratio:.6f} (Conjecture 1.8: at least 1)')


# ------------------------------------------------------------------------------------------------------------ Section 4

def section_4_1():
    """Theorem 4.1: the block chain of H_N"""
    Ns = list(range(3, 3000)) + [2 ** k + d for k in range(12, 60) for d in (-1, 0, 1, 2 ** (k - 1))]
    slack = 1e9
    for N in Ns:
        J = N.bit_length() - 1
        n = [2 ** j for j in range(J)] + [N - 2 ** J + 1]
        d = [(n[j - 1] if j else 0) + n[j] - 1 + (n[j + 1] if j < J else 0) for j in range(J + 1)]
        a = [n[j] / d[j] for j in range(J + 1)]
        need(all(a[j] >= 2 / 7 for j in range(J)) and a[0] >= .5 and all(a[j] <= 1 for j in range(1, J + 1)), f'4.1 a_j, N={N}')
        up = [sum(a[j:]) / (a[j - 1] * a[j]) for j in range(1, J + 1)]          # mean time from B_j to B_(j-1)
        need(all(up[j - 1] <= (J - j + 1) * 12.25 for j in range(1, J)) and up[J - 1] <= 3.5 + EPS, f'4.1 hitting, N={N}')
        slack = min(slack, 49 / 8 * J * (J + 1) / sum(up))
        need(a[0] / sum(a) >= 1 / (2 * J + 1) - EPS, f'4.1 weight of the vertex 1, N={N}')
        need(min(1 / x for x in d) / sum(a) >= 1 / (N * (J + 1)) - EPS, f'4.1 smallest weight, N={N}')
    print(f'4.1  block chain of H_N: {len(Ns)} values of N up to 2^59; smallest bound/hitting time {slack:.2f}')


def random_graph(n, rng, kind):
    while True:
        if kind == 0:
            A = np.triu(rng.random((n, n)) < rng.uniform(.05, .9), 1)
        elif kind == 1:                                                         # degrees spread over a wide range
            w = np.exp(-rng.uniform(1, 8) * rng.random(n))
            A = np.triu(rng.random((n, n)) < np.minimum(1, 4 * np.outer(w, w)), 1)
        else:                                                                   # layers of growing size
            lay = np.minimum((np.log2(np.arange(1, n + 1))).astype(int), 20)
            A = np.triu(np.abs(lay[:, None] - lay[None]) <= 1, 1)
        A = A | A.T
        for v in range(1, n):                                                   # make it connected
            if not A[v, :v].any():
                u = rng.integers(v)
                A[u, v] = A[v, u] = True
        return A


def section_4_2():
    """Steps 1 and 2 of the lower bound: meeting of two stationary walks, and the test function f"""
    rng = np.random.default_rng(1)
    w = 1e9
    for trial in range(60):
        n = int(rng.integers(3, 15))
        A = random_graph(n, rng, trial % 3)
        d = A.sum(1)
        M = (1 / d).sum()
        pi = 1 / d / M
        Q = A / d[None, :]                                                      # rate from v to u is 1/d_u
        L1 = Q - np.diag(Q.sum(1))
        L2 = np.kron(L1, np.eye(n)) + np.kron(np.eye(n), L1)
        off = np.array([i != j for i in range(n) for j in range(n)])
        K = L2[np.ix_(off, off)]
        p0 = np.kron(pi, pi)[off]
        sc = np.sqrt(p0)                                                        # reversible: symmetrize, then diagonalize
        ev, U = np.linalg.eigh((K * sc[:, None]) / sc[None, :])
        c = (U.T @ sc) ** 2
        for t in np.r_[0, np.geomspace(1e-3, 50 * n, 60)]:
            met = 1 - (c * np.exp(ev * t)).sum()
            need(met <= (1 + 2 * t) / M + EPS, f'(4.2) n={n} t={t}')
            w = min(w, (1 + 2 * t) / M - met)
    worst = 0
    for trial in range(300):
        n = int(rng.integers(20, 400))
        A = random_graph(n, rng, trial % 3)
        d = A.sum(1).astype(float)
        ld = np.log(d)
        iu, ju = np.nonzero(np.triu(A))
        for y1, y2 in rng.uniform(0, ld.max(), (6, 2)):
            y1, y2 = min(y1, y2), max(y1, y2)
            if y2 - y1 < 1e-3:
                continue
            f = np.minimum(1, np.maximum(ld - y1, 0) / (y2 - y1))
            D = ((f[iu] - f[ju]) ** 2 / (d[iu] * d[ju])).sum()
            By = np.minimum(1 / d, math.exp(-y1)).sum()
            worst = max(worst, D * (y2 - y1) ** 2 / (4 / math.e ** 2 * By))
            need(worst <= 1 + EPS, 'Dirichlet form of f')
            A1, h = (1 / d)[ld >= y1].sum(), 1e-7
            slope = (np.minimum(1 / d, math.exp(-y1 - h)).sum() - By) / h
            need(By >= A1 - EPS and abs(By - A1 + slope) < 1e-4 * max(1, By), "B - A = -B'")
    print(f'4.2  two stationary walks on 60 graphs: bound - probability >= {w:.1e};  D(f)*(y2-y1)^2 / ((4/e^2) B(y1)) <= {worst:.3f} on 300 graphs')


def section_4_3():
    """The tree of blocks: the function h of Stage 1, hitting times and the return probability of Stage 2"""
    cnt, low = 0, 1e9
    for k in range(1, 7):
        for L in list(range(12, 80)) + [100, 200, 400]:
            l = L // (k + 1)
            if not (l >= k + 3 and k * l <= L - l and L - k * l < 2 * l):
                continue
            cnt += 1
            for N in (2 ** (L + 2), 2 ** (L + 3) - 1):                          # both ends of the range of N
                chi = [0] + [2 if i % l == 0 and i <= k * l else 1 for i in range(1, L + 1)]
                blocks = [1] * (L + 1)
                for i in range(L - 1, -1, -1):
                    blocks[i] = blocks[i + 1] * chi[i + 1]
                root = N - sum(blocks[i] * 2 ** i for i in range(L))
                need(23 * 2 ** L <= 8 * root and root <= 8 * 2 ** L, f'4.3 root size L={L} k={k}')
                size = [2 ** i for i in range(L)] + [root]
                deg = [size[i] - 1 + (size[i + 1] if i < L else 0) + (chi[i] * size[i - 1] if i else 0) for i in range(L + 1)]
                q = [Fr(size[i], deg[i]) for i in range(L + 1)]
                need(q[0] == Fr(1, 2) and all(Fr(1, 4) <= q[i] <= Fr(1, 3) for i in range(1, L - 1))
                     and Fr(1, 18) <= q[L - 1] <= Fr(1, 3) and Fr(85, 100) <= q[L] <= 1
                     and all(q[i - 1] * q[i] >= Fr(1, 72) for i in range(1, L + 1)), f'4.3 q_i L={L} k={k}')
                seg = lambda i: k if i > k * l else (i - 1) // l
                Jf = [None] + [Fr(3, 2) ** seg(i) / l * (1 - Fr(i - seg(i) * l, 10 * l)) for i in range(1, L + 1)] + [Fr(0)]
                h = [Fr(1)]
                for i in range(1, L + 1):
                    h.append(h[-1] + Jf[i] / (q[i - 1] * q[i]))
                lam = Fr(1, 4330 * l * l)
                gen = lambda i: ((q[i + 1] * (h[i + 1] - h[i]) if i < L else 0) + (chi[i] * q[i - 1] * (h[i - 1] - h[i]) if i else 0))
                for i in range(1, L + 1):
                    need(gen(i) == (Jf[i + 1] - chi[i] * Jf[i]) / q[i], f'4.3 formula for Lh, L={L} k={k} i={i}')
                    need(gen(i) <= -lam * h[i], f'4.3 Lh <= -lambda h, L={L} k={k} i={i}')
                    need(h[i] <= 433 * Fr(3, 2) ** seg(i), f'4.3 size of h, L={L} k={k} i={i}')
                    low = min(low, float(-gen(i) / (lam * h[i])))
                need(gen(0) == Jf[1] / q[0] and gen(0) <= Fr(2, l), '4.3 Lh at level 0')
    print(f'4.3  Stage 1 on {cnt} pairs (k, L), exact: smallest (-Lh)/(lambda h) = {low:.2f}')
    for k, L in ((1, 24), (2, 30), (3, 40)):                                    # Stage 2 on the whole tree of blocks
        l = L // (k + 1)
        chi = [0] + [2 if i % l == 0 and i <= k * l else 1 for i in range(1, L + 1)]
        nodes, par = [L], [-1]
        i = 0
        while i < len(nodes):
            for _ in range(chi[nodes[i]]):
                nodes.append(nodes[i] - 1)
                par.append(i)
            i += 1
        N = 2 ** (L + 2)
        blocks = np.bincount(nodes)
        size = [2.0 ** i for i in range(L)] + [N - sum(blocks[i] * 2.0 ** i for i in range(L))]
        deg = [size[i] - 1 + (size[i + 1] if i < L else 0) + (chi[i] * size[i - 1] if i else 0) for i in range(L + 1)]
        q = np.array([size[i] / deg[i] for i in nodes])
        m = len(nodes)
        G = np.zeros((m, m))
        for i in range(1, m):
            G[i, par[i]] = q[par[i]]
            G[par[i], i] = q[i]
        G -= np.diag(G.sum(1))
        sq = np.sqrt(q)
        ev, U = np.linalg.eigh(sq[:, None] * G / sq[None, :])
        w = nodes.index(0)
        c = U[w] ** 2
        ts = np.linspace(1, (l - 1) ** 2, 4000)
        p = np.array([(c * np.exp(ev * t)).sum() for t in ts])
        need(max(p * np.sqrt(ts)) <= 10, '4.3 return probability')
        keep = [i for i in range(m) if i != w]
        hit = np.linalg.solve(-G[np.ix_(keep, keep)], np.ones(m - 1))
        M = q.sum()
        need(hit.max() <= M * 144 * L and M <= 2 ** k * (L + 1), '4.3 hitting time of w')
        print(f'4.3  Stage 2, k={k}, L={L}: max sqrt(t) p(t) = {max(p * np.sqrt(ts)):.2f} (bound 10), largest hitting time / bound = {hit.max() / (M * 144 * L):.3f}')


# ------------------------------------------------------------------------------------------------------------ Section 5

def root_example(rng):
    """a small graph with a root R and a function h that satisfy the conditions of Proposition 5.1, or None"""
    nb = small_graph(rng)
    if rng.random() < .5:                                                       # a star, a double star or a small tree
        n = rng.randint(3, 7)
        nb = [[] for _ in range(n)]
        for v in range(1, n):
            u = 0 if rng.random() < .7 else rng.randrange(v)
            nb[u].append(v)
            nb[v].append(u)
    n, d = len(nb), [len(x) for x in nb]
    r0 = rng.choice((1, 1.5, 2, 3))
    R = [v for v in range(n) if d[v] <= rng.choice((1, 2, 3))]
    if rng.random() < .3 and len(R) > 1:
        R = rng.sample(R, rng.randint(1, len(R)))
    if not R or len(R) == n:
        return None
    H = rng.choice((1.5, 2, 3, 5, 10, 30))
    h = [H if v in R else rng.choice((1, rng.uniform(1, H))) for v in range(n)]
    tau = [sum(1 / d[u] for u in nb[v]) for v in range(n)]
    kap = min((tau[v] * h[v] - r0 * sum(h[u] for u in nb[v]) / d[v]) / h[v] for v in range(n) if v not in R)
    if kap <= 0 or sum(h[v] for v in range(n) if v not in R) > sum(h[v] for v in R):
        return None
    D = 0                                                                       # the smallest D for condition (iii)
    for X in range(1, 2 ** n - 1):
        if 0 < sum(X >> v & 1 for v in R) < len(R):
            D = max(D, min(max(d[u], d[v]) for u in range(n) for v in nb[u] if X >> u & 1 and not X >> v & 1))
    return nb, d, r0, R, H, h, kap, D or 1


def section_5():
    # Proposition 5.1: the inequality (5.2) for the drift of the potential at every state, and the bound (5.1) itself
    rng, found, states, worst, slack = random.Random(5), 0, 0, -1e9, 1e9
    while found < 400:
        ex = root_example(rng)
        if ex is None:
            continue
        found += 1
        nb, d, r0, R, H, h, kap, D = ex
        n = len(nb)
        M, full = sum(1 / x for x in d), 2 ** n - 1
        beta = 2 * r0 / kap
        G = (beta + 1) * r0 * D ** 3 / 2
        hh = [sum(h[v] for v in range(n) if X >> v & 1) for X in range(full + 1)]
        ph = [sum(1 / d[v] for v in range(n) if X >> v & 1) for X in range(full + 1)]
        f = [beta * math.log1p(min(hh[X], hh[full ^ X])) + G * min(M * M / H * hh[X], M * M - ph[X] ** 2) for X in range(full + 1)]
        need(min(f) >= -EPS, '5 potential >= 0')
        for r in (1, (1 + r0) / 2, r0):
            for X in range(1, full):
                g = sum(float(rate) * (f[Y] - f[X]) for rate, Y in moves(nb, X, Fr(r)))
                need(g <= -r0 + EPS * (1 + abs(f[X])), '(5.2)')
                worst = max(worst, (g + r0) / r0)
                states += 1
            absorption = solve(nb, r)[2]
            T = sum(absorption[1 << v] for v in range(n)) / n
            bound = beta * sum(math.log1p(x) for x in h) + (beta + 1) * r0 * D ** 3 / 2 * M * M / H * sum(h)
            need(T <= bound * (1 + EPS), '(5.1)')
            slack = min(slack, bound / T)
    print(f'5    (5.2) at {states} states of {found} small graphs with a root: largest (drift + r_0)/r_0 = {worst:.3f} (must be <= 0); '
          f'(5.1) is at least {slack:.1f} times the exact absorption time')

    # the graph, built explicitly from positions and copies, for small q (the counting does not need the conditions on m and z)
    built = 0
    for q, L, m, z in ((2, 2, 1, 5), (2, 2, 3, 6), (2, 3, 1, 9), (2, 3, 2, 40), (3, 2, 2, 11), (2, 4, 1, 7)):
        A, B, n = q * q, q ** 3, q ** (L - 1) * m
        V = [(0, 0, k) for k in range(z)] + [(i, p, k) for i in range(1, L + 1) for p in range(n) for k in range(A ** (L - i))]
        layer = [[v for v in range(len(V)) if V[v][0] == i] for i in range(L + 1)]
        nb = [[] for _ in V]
        for i in range(1, L + 1):
            for a in layer[i]:
                for b in layer[i - 1]:
                    if i == 1 or V[a][1] // q ** (L - i) == V[b][1] // q ** (L - i):
                        nb[a].append(b)
                        nb[b].append(a)
        for p in range(n - 1):
            a, b = layer[L][p], layer[L][p + 1]
            nb[a].append(b)
            nb[b].append(a)
        need(len(V) == z + m * q ** (L - 1) * sum(A ** j for j in range(L)), '5 number of vertices')
        for i in range(L + 1):
            for v in layer[i]:
                down = sum(V[u][0] == i - 1 for u in nb[v])
                up = sum(V[u][0] == i + 1 for u in nb[v])
                need(down == (0 if i == 0 else z if i == 1 else A * B ** (L - i)), f'5 down-degree in V_{i}')
                need(up == (0 if i == L else m * B ** (L - 1) if i == 0 else B ** (L - i - 1)), f'5 up-degree in V_{i}')
                need(len(nb[v]) - up - down in ((1, 2) if i == L and n > 1 else (0,)), '5 path')
        reached, new = {0}, [0]
        while new:
            for v in nb[new.pop()]:
                if v not in reached:
                    reached.add(v)
                    new.append(v)
        need(len(reached) == len(V), '5 connected')
        built += 1

    # conditions (i) and (ii), the sums and (5.4), exactly, with the constants of the text; the choice of L, m and z
    wi, cases = -1e9, 0
    for r0 in (1, 2, 3, 5):
        q = 64 * r0 ** 2
        A, B = q * q, q ** 3
        w, kap, m0 = 4 * r0 * (A + 2), Fr(1, 2 * (A + 2)), (A + 3) * (4 * r0 * (A + 2) * r0 + 1)
        c = A + 2 * m0
        need(w * w <= A * B, '5 w^2 <= AB')
        for e in (0, 1, 2, 5):                                                  # N from cB on, up to about cB^6
            for N in (c * B ** (e + 1), c * B ** (e + 1) + 1, c * B ** (e + 2) - 1, rng.randrange(c * B ** (e + 1), c * B ** (e + 2))):
                L = e + 2
                K = q ** (L - 1) * sum(A ** j for j in range(L))
                need(c * B ** (L - 1) <= N < c * B ** L and B ** (L - 1) <= K <= 2 * B ** (L - 1), '5 choice of L')
                m = (N - A * B ** (L - 1)) // K
                z = N - m * K
                need(m0 <= m < c * B and A * B ** (L - 1) <= z <= (A + 2) * B ** (L - 1), '5 choice of m and z')
                n = q ** (L - 1) * m
                size = [z] + [n * A ** (L - i) for i in range(1, L + 1)]
                need(sum(size) == N, '5 N vertices')
                down = [0, z] + [A * B ** (L - i) for i in range(2, L + 1)]
                up = [m * B ** (L - 1)] + [B ** (L - i - 1) for i in range(1, L)] + [0]
                deg = [down[i] + up[i] + (2 if i == L else 0) for i in range(L + 1)]
                need(deg[L] <= A + 2 and deg[1] <= (A + 3) * B ** (L - 1) and deg[0] == size[1]
                     and all(deg[i] <= (A + 1) * B ** (L - i) for i in range(2, L)), '5 degrees')
                for i in range(L):                                              # condition (i)
                    mean = Fr((down[i] * w ** (i - 1) if i else 0) + up[i] * w ** (i + 1), deg[i])
                    tau = Fr(up[i], deg[i + 1]) + (Fr(down[i], deg[i - 1]) if i else 0)
                    x = (r0 * mean - tau * w ** i) / w ** i + kap
                    need(x <= 0, f'5 condition (i) r0={r0} L={L} i={i}')
                    wi = max(wi, float(x / kap))
                H = w ** L
                out = sum(size[i] * w ** i for i in range(L))
                need(out <= size[L] * H, '5 condition (ii)')
                logs = sum(size[i] * math.log1p(w ** i) for i in range(L + 1))
                need(logs <= 4 * N * math.log1p(w), '5 sum of logarithms')
                M = sum(Fr(size[i], deg[i] - (1 if i == L else 0)) for i in range(L + 1))
                need(M <= 2 * n and 8 * n ** 3 <= 8 * m * m * N and M * M * (out + size[L] * H) / H <= 8 * m * m * N, '5 (5.4)')
                cases += 1
    print(f'5    the graph: {built} small ones built and counted; conditions (i), (ii) and the sums exactly for {cases} pairs (r_0, N) with '
          f'r_0 = 1, 2, 3, 5: largest (L_r h + kappa h)/(kappa h) = {wi:.3f} (must be <= 0)')


# ------------------------------------------------------------------------------------------------------------ Section 6

def layered(sizes, U, D, extra=0, clones=0):
    """up- and down-degrees; returns for every kind of vertex (layer, degree, neighbours in the layer below, in the layer
    above) and the temperature that it gets, in the worst case of the clones: a vertex of V_0 or V_2 has between 1 and 2
    times its old number of neighbours in V_1"""
    L = len(sizes) - 1
    f0 = (1, 2) if clones else (1,)
    for i in range(L + 1):
        for c in f0:
            dn = D[i] * (c if i == 2 else 1) if i else 0
            up = U[i] * (c if i == 0 else 1) if i < L else 0
            for c2 in f0:                                                       # degrees of the neighbours
                T = Fr(0)
                if i:
                    T += Fr(dn, U[i - 1] * (c2 if i - 1 == 0 else 1) + (D[i - 1] * (c2 if i - 1 == 2 else 1) if i > 1 else 0))
                if i < L:
                    T += Fr(up, D[i + 1] * (c2 if i + 1 == 2 else 1) + (U[i + 1] if i + 1 < L else extra))
                yield i, dn, up, T


def section_6():
    # (6.1) edge boundaries in the rook's graph: all sets for m = 3, 4
    for m in (3, 4):
        V = [(i, j) for i in range(m) for j in range(m)]
        E = [(a, b) for a in range(m * m) for b in range(a) if V[a][0] == V[b][0] or V[a][1] == V[b][1]]
        k = 2 * (m - 1)
        for S in range(1, 2 ** (m * m) - 1):
            c = bin(S).count('1')
            e = sum((S >> a ^ S >> b) & 1 for a, b in E)
            need(e * m * m >= m * c * (m * m - c) and 4 * e >= k * min(c, m * m - c), f'(6.1) m={m}')
    wa = wb = -1e9
    for (q, A), sden, L in product(((1024, 128), (1024, 4096), (4096, 1024)), (1, 10, 1000), (4, 5, 8)):
        sq = math.isqrt(q)
        s = Fr(1, A * sden)
        B, w, Q, kap, zeta = A * q, A * sq, A * A, Fr(1, 8 * A), s / 4
        need(sq * sq == q and A >= 4 * sq and w * w == A * B and w >= 32 * A and Q >= 4 * w, '6 parameters')
        beta = int(32 / zeta)
        u = 2 * math.ceil(Fr(2, 9) * beta * q ** (L - 2))
        m = 1 + 3 * A * u // 2
        n, k = m * m, 2 * (m - 1)
        need(k == 3 * A * u, '6 degree of the root')
        size = [A ** (L - 1) * n // Q] + [A ** (L - i) * n for i in range(1, L + 1)]
        U = [0] * (L + 1)
        U[L - 1], U[L - 2] = u, beta * u
        for i in range(L - 3, 0, -1):
            U[i] = B * U[i + 1]
        D = [0, A * B * U[1]] + [A * U[i] for i in range(1, L)]
        U[0] = Q * D[1]
        for i in range(L):
            need(size[i] * U[i] == size[i + 1] * D[i + 1] and U[i] <= size[i + 1] and D[i + 1] <= size[i], f'6 edges {i} L={L}')
        hL = Fr(w) ** (L - 1) / zeta
        h = [Fr(w) ** i for i in range(L)] + [hL]
        for rr in (1, 2):
            for i, dn, up, T in layered(size, U, D, k, 1):
                if i == L:
                    continue
                if i:
                    need(Fr(up, D[i + 1] * (2 if i + 1 == 2 else 1) + (U[i + 1] if i + 1 < L else k)) >= Fr(1, 4 * A), f'6 temperature from above, i={i}')
                mean = ((dn * h[i - 1] if i else 0) + up * h[i + 1]) / Fr(dn + up)
                x = (rr * mean - T * h[i]) / h[i] + kap
                need(x <= 0, f'Lemma 6.1(a) q={q} A={A} L={L} i={i}')
                wa = max(wa, float(x / kap))
        need(D[L] + k == 4 * A * u, '6 degree 4Au')
        root = Fr(D[L], 4 * A * u) * h[L - 1] - hL * Fr(D[L], D[L - 1] + U[L - 1]) - s * hL * Fr(k, 4) / (4 * A * u)
        need(root <= -s / 8 * hL, 'Lemma 6.1(b)')
        wb = max(wb, float(root / hL * 8 / s))
        need(Fr(k, 4 * A * u) == Fr(3, 4) and Fr(3, 4) + Fr(A, A * beta + 1) < 1 and Fr(1, beta) <= s / 128, '6 root temperature')
        # the number of mutants in the root, at the smallest possible e
        for x in [math.ceil(20 / s) + 1, n // 4, n // 2, n // 2 + 1, 3 * n // 4 - 1]:
            e = Fr(3, 16) * min(x, n - x)
            up, dn = float((1 + s) * e), float((1 + s / 8) * e)
            need(e + x * s / 128 <= (1 + s / 8) * e, '6 down-rate')
            need(up * math.log1p(1 / x) + dn * math.log1p(-1 / x) >= 0.79 * float(s * e / x) * (1 - 1e-6), '6 drift of ln x')
            need(0.79 * float(e) / x >= (1 / 7 if 2 * x <= n else 1 / 21), '6 drift at least s/7 and s/21')
        gam = 2 * math.log(q) / (math.log(A) + 2 * math.log(q))
        p1 = 7 * float(s) / (8 * (1 + float(s)))
        B0, D0 = 16 * A * (1 + 1 / p1), 15 * gam / float(s) + 8 * A
        al = 8 * A / (B0 + 16 * A)
        need(al * (B0 + 2 * D0) <= D0 * (1 + EPS), '6 last step of (6.7)')
    print(f'6    Lemma 6.1 exactly for 27 choices of (q, A, s, L), clones included: (a) {wa:.3f}, (b) {wb:.3f} (relative to kappa h and (s/8)h; must be <= 0 and <= -1); all sets in the 3x3 and 4x4 rook graphs satisfy (6.1)')


# ------------------------------------------------------------------------------------------------------------ Section 7

def parameters(r):
    """the parameters of Section 7.2, in the order of the text"""
    s, R = r - 1, math.ceil(r)
    a = 1 - 1 / (4 * R)
    B = math.ceil(max(64, 8 * R, 5 * r * r, 16 / s))
    b = 1 / B
    P = math.ceil(1 / min(s / (4 * r), s / (3 * (r + 1) * math.log(B))))
    p = 1 / P
    c = dict(r=r, s=s, R=R, a=a, B=B, b=b, p=p, q=1 - p - p * b, nu=r * p * (1 - b), b1=b * (1 - a * b), th=a / (2 * r),
             kap=math.log(B) / 2, C0=3 / (r * p), g=1 / a - b)
    X = c['kap'] + (s + p) * c['C0']
    c['gam'] = min(1, 1 / (8 * X))
    c['d1'] = c['gam'] ** 2 * p / (16 * r * (s + p))
    c['Cs'] = 8 + 4 / s
    c['eps'] = min(1 / 60, s / 4, r * p / (3 * s), 1 / (8 * r * X), s * c['d1'] / (2 * r * c['Cs']))
    return c


def section_7():
    rs = np.r_[1 + np.logspace(-3, 0, 60), np.linspace(2, 20, 73), np.logspace(1.31, 3, 40), [1.05, 1.1, 1.5, 2.0, 2.5, 3.0, 5.0, 10.0]]
    slack = {}

    def ge(name, x, r):
        """x >= 0 is claimed"""
        need(x >= -EPS, f'7 {name} at r={r}: {x}')
        if name not in slack or x < slack[name][0]:
            slack[name] = (float(x), float(r))

    for r in rs:
        c = parameters(float(r))
        s, a, B, b, p, q, nu, b1, th, kap, C0, g, gam, d1, Cs, eps, R = [c[x] for x in 's a B b p q nu b1 th kap C0 g gam d1 Cs eps R'.split()]
        ge('r(1-a)<=1/4', .25 - r * (1 - a), r)
        ge('sqrt b<=1/8', 1 / 8 - math.sqrt(b), r)
        ge('p(1+b)<=s/(12(r+1))', (s / (12 * (r + 1)) - p * (1 + b)) / s, r)
        ge('s/(12(r+1))<=s/24,1/12', min(s / 24, 1 / 12) - s / (12 * (r + 1)), r)
        ge('rp<=s/4', (s / 4 - r * p) / s, r)
        ge('q>0.916', q - .916, r)
        ge('1<omega<=8/7', min(g - 1, 8 / 7 - g), r)
        ge('degrees: (nu+gam p)lnB/s<=1/3', 1 / 3 - (nu + gam * p) * math.log(B) / s, r)
        ge('horn (7.8)', -.037 - (r * (a * b / th + (1 - a * b) * th) - a - b1), r)
        ge('sink factor < -1', -1 - (r / th - B), r)
        mu = gam / (4 * r)
        lam = s + r * p * math.expm1(mu) + r * p * b * math.expm1(-mu)
        ge('lambda<=s+nu mu+rp mu^2', (s + nu * mu + r * p * mu * mu - lam) / p, r)
        ge('exponent of Lemma 7.4', (-gam ** 2 * p / (8 * r) - ((1 + d1) * (s + nu * mu + r * p * mu * mu) - mu * (nu + gam * p) - s)) / p, r)
        # Step 3
        u = np.linspace(0, .25, 251)
        ge('chain layer alone >= 0.6su', np.min((q * s * u * (1 - u) - p * (1 + b) * u - .6 * s * u) / s), r)
        G = p * (r / 4 * (1 - u) - .75 * u) - p * b * u + q * s * u * (1 - u)
        ge('filling outwards >= pr/8', np.min(G - p * r / 8) / (p * r), r)
        ge('  at 1/4: >=0.17s>=3pr/16', min(G[-1] - .17 * s, .17 * s - 3 * p * r / 16) / s, r)
        y = np.linspace(.24, .76, 521)
        ge('residents fall: s y(1-y)>=0.18s', np.min(y * (1 - y)) * (1 - 1e-6) - .18, r)
        ge('  minus pb r, slope 0.05s', (.18 * s - p * b * r - .05 * s) / s, r)
        # Step 4
        y = np.linspace(.25, 1, 751)
        gc = (p / 4 + q * y + p * b) * (1 + s * y) - r * y
        ge('front in the chain <= -0.7rp', np.min(-gc - .7 * r * p) / (r * p), r)
        ge('  at 1/4 <= -0.18s', (-gc[0] - .18 * s) / s, r)
        gh = a * ((1 + s * y) / 4 - r * y) + b1 * (1 + s * y - r * y)
        ge('front in the horn <= -0.117s', np.min(-gh - np.minimum(.117 * s, .75 * a * r)) / s, r)
        gz = B * ((1 + s * y) / 4 - r * y)
        ge('front in the sink <= -3Bs/16', np.min(-gz - 3 / 16 * B * s) / (B * s), r)
        ge('all <= -rp/4', min(np.min(-gc), np.min(-gh), np.min(-gz)) / (r * p) - .25, r)
        ge('q+2p sqrt b<=1', 1 - q - 2 * p * math.sqrt(b), r)
        eta = C0 * (gam * p + eps * nu)
        ge('(7.13) C0 gam p<1/100', .01 - C0 * gam * p, r)
        ge('(7.13) eta_2<=1/12', 1 / 12 - eta, r)
        # Step 5
        ge('(7.16) kappa(1-eps)nu>2rp', (kap * (1 - eps) * nu - 2 * r * p) / (r * p), r)
        ge('(7.16) s eta_2<2rp', (2 * r * p - s * eta) / (r * p), r)
        e1 = -eta - (1 - eps / s) * (1 + 2 * eps / s - eta)
        ge('first exponent', (-1 - eps / (2 * s) - e1) / (eps / s), r)
        e2 = s + kap * (gam * p + eps * nu) - (s + .75 * p) * (1 + 2 * eps / s - eta)
        ge('second exponent <= -p/2', (-p / 2 - e2) / p, r)
        ge('t_f', (Cs * eps - (2 * eps / s + 7 * eps + 2 * eps / s)) / eps, r)
        ge('saving: r C* eps<=s d1/2', (s * d1 / 2 - r * Cs * eps) / (s * d1), r)
        # Lemma 7.6
        ge('0.75q>=0.68', .75 * q - .68, r)
        ge('p(1+b)k<=(s/16)0.68k', s / 16 * .68 - p * (1 + b), r)
        G = p * b * (r / 4 * (1 - u) - .75 * u) - p * u + q * s * u * (1 - u)
        ge('filling inwards', np.min(G - p * b * r / 8) / (p * b * r), r)
        ge('  at 1/4: >=0.16s', (G[-1] - .16 * s) / s, r)
        ge('omega theta<4/7', 4 / 7 - g * th, r)
        # the layers themselves, with the rates tau_kl computed from sizes and degrees
        K, m, L2 = 40, 12, 1e12
        size = np.array([L2] + [1.0] * K + [p / a * g ** i for i in range(m + 1)] + [0.0])
        size[-1] = (1 - a * b) * size[-2] / B
        nl = len(size)
        inn = np.r_[0, [p * b] * K, [a * b] * (m + 1), 1]
        out = np.r_[p / L2, [p] * K, [1 - a * b] * (m + 1), 0]
        own = 1 - inn - out
        ge('edge balance', 1e-9 - np.max(np.abs(size[:-1] * out[:-1] / (size[1:] * B * inn[1:]) - 1)), r)
        ti = np.r_[0, out[:-1] * size[:-1] / size[1:]]
        to = np.r_[inn[1:] * size[1:] / size[:-1], 0]
        T = ti + own + to
        ge('temperatures', 1e-9 - np.max(np.abs(T / np.r_[1 - (1 - b) / L2 * p, [1] * K, [a + b1] * (m + 1), B] - 1)), r)
        gl = lambda y: (ti * np.r_[0, y[:-1]] + own * y + to * np.r_[y[1:], 0]) * (1 + s * y) - r * T * y
        J = 25
        for idx in range(J + 1, nl):                                            # Step 4 on the whole graph, layer after layer
            for ya, Ab in product((1.0, .7, .4, .25), (.25, .1, 1e-3, 1e-9)):
                yy = np.ones(nl)
                e = .25 * b ** ((J - np.arange(J + 1)) / 2)
                yy[:J + 1] = np.minimum(.25, Ab + e)
                yy[J] = .25
                yy[J + 1:idx] = .25
                yy[idx] = ya
                gg = gl(yy)
                ge('Step 4: moving layer', (-r * p / 4 - gg[idx]) / (r * p), r)
                ge('Step 4: passed layers', np.min(-gg[J:idx]) / s, r)
                act = (Ab + e < .25) & (np.arange(J + 1) < J)
                dA = -s * (1 - p / L2) * Ab * (1 - Ab)
                if act.any():
                    ge('Step 4: layers behind', np.min(dA - gg[:J + 1][act]) / (s * Ab) + 1e-7, r)
        Phi = np.r_[1, 1 + 3 * b * b ** ((K - np.arange(1, K + 1)) / 2), 2.0 ** np.arange(1, m + 3)]
        lPsi = np.r_[-np.inf, (np.arange(1, K + 1) - J) * kap, (K - J) * kap + np.arange(1, m + 3) * math.log(8)]
        Psi = np.exp(lPsi)
        AA = lambda y: ti * np.r_[0, y[:-1]] + own * y + to * np.r_[y[1:], 0] - r * T * y
        ge('A Phi<=-(s-eps/2)Phi', np.min(-AA(Phi) / Phi - (s - eps / 2)) / s, r)
        ge('A Psi<=-(s+0.76p)Psi', np.min(-AA(Psi)[1:] / Psi[1:] - (s + .76 * p)) / p, r)
        mu_h = np.r_[mu * np.arange(K + 1), mu * K + math.log(th) * np.arange(1, m + 3)]
        rin, rout = np.r_[0, np.exp(mu_h[:-1] - mu_h[1:])], np.r_[np.exp(mu_h[1:] - mu_h[:-1]), 0]
        Lh = r * (inn * rin + own + out * rout) - T
        ge('Lemma 7.4: L_r h<=lambda h', np.min(lam - Lh) + 1e-9, r)
    print(f'7    {len(rs)} values of r from 1.001 to 1000; smallest slack of every inequality (scaled) and where:')
    for k, (v, r) in slack.items():
        print(f'       {k:36s} {v: .3g}   r = {r:.4g}')
    for r in (1.1, 1.5, 2, 3):
        c = parameters(r)
        print(f"       r = {r}: B = {c['B']}, p = 1/{round(1 / c['p'])}, gamma = {c['gam']:.4f}, delta_1 = {c['d1']:.2e}, epsilon = {c['eps']:.2e}, c(r) = {c['s'] * c['d1'] / (4 * (r + 1)):.1e}")


if __name__ == '__main__':
    which = sys.argv[1:] or ['2', '4', '5', '6', '7']
    if '2' in which:
        section_2()
    if '4' in which:
        section_4_1(); section_4_2(); section_4_3()
    if '5' in which:
        section_5()
    if '6' in which:
        section_6()
    if '7' in which:
        section_7()
    print('violated inequalities:', len(bad))
