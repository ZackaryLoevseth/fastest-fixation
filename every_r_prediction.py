#!/usr/bin/env python3
"""every_r_prediction.py : the remark at the end of Section 7 on the size of the gain (a heuristic computation, not a proof).

All times are in units of Lambda = ln N/s, s = r-1, all numbers of vertices are written as powers of N, and terms of lower order in ln N are
dropped.  On K_N half of the vertices are mutants at the time 1 and the last resident dies at the time 2.

  I(v; up, down)   rate function of a walk with steps +1 at rate up and -1 at rate down:
                   P(it moves v*t in the time t) = exp(-t*I(v)).
  Steps.           The rate is N before the time t_B at which the bulk turns, and r*N after it; the last resident dies at t_D.  So
                       T_con(G) / T_con(K_N)  ->  1 - ( s*(t_B - 1) - r*(t_D - 2) ) / (r + 1)  =  ( r*t_D - s*t_B ) / (r + 1).

A. LAYERS OF EQUAL SIZE.  The graph of Section 7 with free parameters b = 1/B, p and k = K/Lambda.
  Mutants.   A lineage of mutants grows at the rate s and moves with up = r*p, down = r*p*b.  The root is full at the time 1.  The layer at
             the position x is full at the time tau(x):  1 if x <= nu = r*p*(1-b), else the root of  tau*(s - I(x/tau)) = s.
             The bulk is behind the end of the chain, so it turns at the time t_B = tau(k).
  Residents. Behind the front a lineage of residents shrinks at the rate s and moves with up = p, down = p*b.  The last resident dies at the
             time t_D = max(2, the last t for which  s - s*(t-tau(x)) - (t-tau(x))*I((k-x)/(t-tau(x))) > 0  for some x <= k).
  Limit.     The degrees span the factor B^K, so B^K <= N, that is k*ln(B) <= s.

B. LAYERS THAT GROW.  The root has N^alpha vertices, and the j-th layer of the chain has about N^alpha * g^j, up to about N.  Again the degrees grow
  by B = 1/b per layer and the fraction p of the edges leads outwards; then the fraction p*b/g leads inwards.  A vertex of the chain is hit at
  the rate 1 - sigma (by residents) with  sigma = p*(1-1/g)*(1-b), because it has more outward neighbours than inward ones and these have
  larger degrees.
  Mutants.   A lineage grows at the rate s in the root and at the rate s + sigma on the chain, where it moves with up = r*p, down = r*p*b/g.
             The root is full at the time alpha.  The layer with N^(alpha+gamma*x) vertices, gamma = ln g, x = j/ln N, is full as soon as mutants
             that left the root at any time before number so many there, but we never count it as full before the root is.
  Residents. A lineage behind the front has the rate -(s - r*sigma), which can be positive, and moves with up = p, down = p*b/g.  It must
             still be on the chain: beyond the end, in the horn, it dies at once.  The root is a source of residents until the time 2*alpha.
  Limits.    The degrees span at most N.  T_con weights the starting vertices by their fixation probabilities, and here only starts in the
             root are followed.  They have nearly all of the weight if lineages of mutants on the chain die out unless they reach the root, and
             if the chance to reach it falls faster than the layers grow:  r*q < 1 - sigma  with q = 1 - p - p*b/g,
             (r*q - 1 + sigma)^2 >= 4*r^2*p^2*b/g,  and g*theta < 1 for the smaller root theta of
             r*p*theta^2 + (r*q - 1 + sigma)*theta + r*p*b/g = 0.
  Search.    The search for B is coarse.  On its grid it also passes over some admissible choices when r is close to 1.  So the limits that it prints
             are examples and not the smallest ones.
  (For alpha -> 1 and g -> 1 the times become those of A.  The conditions on the lineages of mutants are not needed there, because all layers of the
  chain together are much smaller than the root.)

  Horn.      In both cases its length is O(ln ln N), so it does not matter to leading order.  But it needs a small b of its own: lineages of
             mutants have to die out in it, which is the case if 2*r*sqrt(x*(1-x)) < a + b_horn*(1-x) with x = a*b_horn.  With the b of the
             chain that would be false, and then the vertices of the horn, nearly all vertices of the graph, would carry the weight of T_con.

usage: every_r_prediction.py             the best parameters that the search finds, for several r in both cases
needs numpy and scipy; about three minutes
"""
import math
import numpy as np
from scipy.optimize import minimize


def rate(v, up, down):
    v = np.asarray(v, float)
    root = np.sqrt(v * v + 4 * up * down)
    return v * np.log((v + root) / (2 * up)) + up + down - root


# ---------------------------------------------------------------- A. layers of equal size
def times(r, b, p, k, points=1201):
    s, nu = r - 1, r * p * (1 - b)
    x = np.linspace(0, k, points)
    lo, hi = np.ones(points), np.full(points, 50.0)
    for _ in range(60):
        mid = (lo + hi) / 2
        full = mid * (s - rate(x / mid, r * p, r * p * b)) >= s
        hi, lo = np.where(full, mid, hi), np.where(full, lo, mid)
    tau = np.where(x > nu, hi, 1.0)
    t_b = tau[-1]

    def alive(t):
        u = t - tau
        ok = u > 1e-12
        u = np.where(ok, u, 1.0)
        return np.max(np.where(ok, s - s * u - u * rate((k - x) / u, p, p * b), -1.0)) > 0

    lo, hi = t_b, t_b + 5.0
    for _ in range(45):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if alive(mid) else (lo, mid)
    return t_b, max(hi, 2.0)


def saving(r, b, p, k):
    t_b, t_d = times(r, b, p, k)
    return ((r - 1) * (t_b - 1) - r * (t_d - 2)) / (r + 1)


def best(r):
    s = r - 1

    def loss(z):
        b, p, part = z
        if not (0.005 < b < 0.95 and 0.001 < p < 1 / (1 + b) and 0.02 < part <= 1):
            return 1.0
        return -saving(r, b, p, part * s / math.log(1 / b))

    starts = [(b, p * min(1.0, 1 / (1 + b)), part) for b in (0.2, 0.35, 0.5) for p in (0.1, 0.3, 0.6, 0.9) for part in (0.7, 0.999)]
    starts = sorted(starts, key=loss)[:4]
    fits = [minimize(loss, z, method="Nelder-Mead", options=dict(xatol=1e-5, fatol=1e-9, maxiter=900)) for z in starts]
    fit = min(fits, key=lambda f: f.fun)
    b, p, part = fit.x
    return -fit.fun, b, p, part * s / math.log(1 / b), part


# ---------------------------------------------------------------- B. layers that grow; here times and positions are in units of ln N
def times_growing(r, alpha, g, p, b, points=81, waits=300):
    """(t_B, t_D) in units of Lambda, or None if one of the limits is violated"""
    s, gamma, inward = r - 1, math.log(g), p * b / g
    k, q = (1 - alpha) / gamma, 1 - p - inward
    if q < 0 or k * math.log(1 / b) > 1 + 1e-9:
        return None
    sigma = p * (1 - 1 / g) * (1 - b)
    lin = r * q - (1 - sigma)
    disc = lin * lin - 4 * r * r * p * inward
    if lin >= 0 or disc < 0 or g * (-lin - math.sqrt(disc)) / (2 * r * p) >= 1:
        return None
    x = np.linspace(0, k, points)
    walk = np.linspace(1e-4, 3 * alpha / s + 5, waits)                         # time spent on the chain
    need = alpha + gamma * x[:, None] - walk * (s + sigma - rate(x[:, None] / walk[None, :], r * p, r * inward))
    wait = np.maximum(need / s, 0)                                             # time spent in the root before that
    wait[wait > alpha / s + 1e-12] = np.inf
    full = np.maximum((wait + walk).min(1), alpha / s)
    full[0] = alpha / s                                                        # x = 0 is the root itself
    if not np.isfinite(full).all():                                            # the mutants never fill the chain
        return None
    t_b = full[-1]
    more = np.linspace(0, alpha / s, 60)                                       # residents that leave the root later
    where = np.concatenate([x, np.zeros(60)])
    since = np.concatenate([full, alpha / s + more])
    size = np.concatenate([alpha + gamma * x, alpha - s * more])
    u = np.linspace(1e-4, 4 / s + 4, 1500)
    v = (k - where)[:, None] / u[None, :]
    cost = np.where(v >= p - inward, 0.0, rate(v, p, inward))
    alive = size[:, None] - u * (s - r * sigma + cost) >= 0
    last = np.where(alive.any(1), since + u[alive.shape[1] - 1 - np.argmax(alive[:, ::-1], axis=1)], 0)
    return t_b * s, max(2 * alpha, last.max() * s, t_b * s)


def ratio_growing(r, *z, **fine):
    t = times_growing(r, *z, **fine)
    return 2.0 if t is None else (r * t[1] - (r - 1) * t[0]) / (r + 1)


def best_growing(r, seed=1, tries=1500):
    rng = np.random.default_rng(seed)

    def read(z):
        z = np.clip(z, -30, 30)
        alpha, g = min(1 / (1 + math.exp(-z[0])), 1 - 1e-6), 1 + math.exp(min(z[1], 5))
        p, part = min(1 / (1 + math.exp(-z[2])), 0.9999), 1 / (1 + math.exp(-z[3]))     # part: share of the span of the degrees that is used
        return alpha, g, p, math.exp(-min(part * math.log(g) / (1 - alpha), 60))

    def loss(z, points=41, waits=150):
        return ratio_growing(r, *read(z), points=points, waits=waits)

    pool = [np.array([rng.normal(1, 2), rng.normal(-0.5, 1.2), rng.normal(1, 1.2), rng.normal(2.5, 1.5)]) for _ in range(tries)]
    pool = sorted(pool, key=lambda z: loss(z, 31, 120))[:8]
    for _ in range(2):                                                         # two rounds, the second one from the ends of the first
        pool = [minimize(loss, z, method="Nelder-Mead", options=dict(maxiter=200, xatol=1e-3, fatol=1e-5)).x for z in pool]
        pool = sorted(pool, key=loss)[:4]
    return read(min(pool, key=lambda z: loss(z, 161, 1200)))


if __name__ == "__main__":
    print("A. layers of equal size: largest saving to leading order, over b, p and K with B^K <= N")
    for r in (1.1, 1.5, 2, 3, 5, 10):
        g, b, p, k, part = best(r)
        t_b, t_d = times(r, b, p, k)
        print(f"  r = {r:<4}: {100 * g:.3f} per cent at 1/b = {1 / b:.3f}, p = {p:.3f}, K = {k:.3f} ln N/(r-1), B^K = N^{part:.3f};"
              f"  bulk turns at {t_b:.4f}, last resident dies at {t_d:.4f}")
    print("B. layers that grow: limits of T_con(G)/T_con(K_N) found by a coarse search")
    from concurrent.futures import ProcessPoolExecutor
    values = (1.01, 1.02, 1.03, 1.05, 1.1, 1.2, 1.3, 1.5)
    with ProcessPoolExecutor() as pool:
        found = list(pool.map(best_growing, values))
    for r, z in zip(values, found):
        alpha, g, p, b = z
        t_b, t_d = times_growing(r, *z, points=161, waits=1200)
        print(f"  r = {r:<4}: {ratio_growing(r, *z, points=161, waits=1200):.3f} at alpha = {alpha:.3f}, g = {g:.3f}, p = {p:.3f}, 1/b = {1 / b:.2f},"
              f" K = {(1 - alpha) / math.log(g):.3f} ln N;  bulk turns at {t_b:.3f}, last resident dies at {t_d:.3f}")
