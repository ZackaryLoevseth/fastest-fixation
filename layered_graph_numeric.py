#!/usr/bin/env python3
"""layered_graph_numeric.py : the three times of the 120-vertex layered graph G(3,9,11,34,63) at r = 1.05 and r = 1.07, by solving the linear equations.

Layers V_1..V_5; consecutive layers are completely joined, the last layer is a clique, the others have no edges inside.  The state is the
number of mutants in each layer (4*10*12*35*64 = 1,075,200 states).  With the total fitness F = N + (r-1)*k and the rates of change
    up in layer j:    sum over neighbouring layers i of  r*a_i*(n_j-a_j)/d_i,
    down in layer j:  sum over neighbouring layers i of  (n_i-a_i)*a_j/d_i,
the equations are  (sum of rates)*z - sum of rate*z(next) = F*g,  with
    h (fixation)  g = 0,  h = 1 if all are mutants;     u (steps to absorption)  g = 1;     t (steps, counted if fixation)  g = h.
T_unc = mean of u over the starts, T_con = mean of t / mean of h.

Error: if (I-P)z = g + e with |e| <= eps*g then |z error| <= eps*z, because the inverse of I-P has no negative entries.  The program prints that
eps for u, and for h and t the largest residual times the largest absorption time.  Double precision, not interval arithmetic.
Control: the 59-vertex graph G(1,4,7,15,32) at r = 1.01, where the certified bounds are T_unc <= 279.3767, T_con <= 3244.9307, and K_N itself.
"""
import sys, time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sl


def solve(sizes, r):
    n = np.array(sizes); c = len(n); N = int(n.sum())
    joined = [[abs(i - j) == 1 or i == j == c - 1 for j in range(c)] for i in range(c)]
    d = np.array([sum(n[j] - (i == j) for j in range(c) if joined[i][j]) for i in range(c)], float)
    shape = tuple(n + 1); M = int(np.prod(shape))
    a = np.indices(shape).reshape(c, M)
    stride = np.array([int(np.prod(shape[i + 1:])) for i in range(c)])
    k = a.sum(0); inner = (k > 0) & (k < N); idx = np.flatnonzero(inner)
    new = np.full(M, -1); new[idx] = np.arange(len(idx)); A = a[:, idx].astype(float)
    F = N + (r - 1) * k[idx]
    rows, cols, vals = [], [], []; total = np.zeros(len(idx)); full = np.zeros(len(idx))
    for j in range(c):
        up = sum(r * A[i] / d[i] for i in range(c) if joined[i][j]) * (n[j] - A[j])
        down = sum((n[i] - A[i]) / d[i] for i in range(c) if joined[i][j]) * A[j]
        for rate, step in ((up, stride[j]), (down, -stride[j])):
            on = np.flatnonzero(rate > 0); to = idx[on] + step; total[on] += rate[on]
            q = new[to]; keep = q >= 0
            rows.append(on[keep]); cols.append(q[keep]); vals.append(rate[on][keep])
            full[on[~keep]] += rate[on][~keep] * (k[to[~keep]] == N)
    P = sp.csr_matrix((np.concatenate(vals) / total[np.concatenate(rows)], (np.concatenate(rows), np.concatenate(cols))), shape=(len(idx),) * 2)
    J = sp.identity(len(idx), format="csr") - P                     # jump chain: a step that changes nothing is left out ...
    wait = F / total                                                # ... and this is the mean number of steps until the next change

    def lin(b, z):
        for _ in range(6):                                          # restarts with the true residual
            z, info = sl.bicgstab(J, b, x0=z, rtol=1e-13, atol=0, maxiter=6000)
            if np.max(np.abs((J @ z - b) / wait)) < 1e-9: break
        return z, np.max(np.abs((J @ z - b) / wait))                # residual of (I-P)z = g, in the units of g

    h, eh = lin(full / total, k[idx] / N)
    u, eu = lin(wait, wait.mean() * np.ones(len(idx)))
    t, et = lin(wait * h, u * h)
    start = [new[stride[j]] for j in range(c)]; w = n / N
    H, U, T = (float(sum(w[j] * z[start[j]] for j in range(c))) for z in (h, u, t))
    return dict(N=N, states=M, rho=H, unc=U, con=T / H, eq=float(sum(w[j] * t[start[j]] / h[start[j]] for j in range(c))),
                eps_unc=eu, abs_h=eh * u.max(), abs_t=et * u.max(), umax=float(u.max()))


def complete(N, r):
    k = np.arange(1, N, dtype=float); F = N + (r - 1) * k
    up, down = r * k * (N - k) / (N - 1), (N - k) * k / (N - 1)
    A = np.diag(up + down) - np.diag(up[:-1], 1) - np.diag(down[1:], -1)
    b = np.zeros(N - 1); b[-1] = up[-1]
    h = np.linalg.solve(A, b); u = np.linalg.solve(A, F); t = np.linalg.solve(A, F * h)
    return u[0], t[0] / h[0], h[0]


if __name__ == "__main__":
    for sizes, r in (((1, 4, 7, 15, 32), 1.01), ((3, 9, 11, 34, 63), 1.05), ((3, 9, 11, 34, 63), 1.07)):
        t0 = time.time(); s = solve(sizes, r); ku, kc, kh = complete(s["N"], r)
        print(f"G{sizes} r = {r}: states {s['states']}, fixation {s['rho']:.6f} (K_N {kh:.6f}), {time.time() - t0:.0f} s")
        print(f"   T_unc {s['unc']:.6f}   K_N {ku:.6f}   quotient {s['unc'] / ku:.6f}   relative error of T_unc at most {s['eps_unc']:.1e}")
        print(f"   T_con {s['con']:.5f}   K_N {kc:.5f}   quotient {s['con'] / kc:.6f}   T_eq {s['eq']:.5f}   absolute errors of h, t at most {s['abs_h']:.1e}, {s['abs_t']:.1e}")
        sys.stdout.flush()
