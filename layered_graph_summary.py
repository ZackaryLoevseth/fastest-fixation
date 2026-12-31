"""Table 4: means over the recorded runs of layered_graph_simulation.cpp, divided by the exact times of the complete graph.

    python3 layered_graph_summary.py output/layered_graph_simulation.txt

The times of K_N are computed from the birth-death chain of the number i of mutants.  In state i the process makes N + (r-1) i steps per
unit of time, i goes up at rate r i (N-i)/(N-1) and down at rate i (N-i)/(N-1).  The numbers of visits to the states come from the
gambler's ruin formulas.  The standard error of a mean over n runs is the larger one of two estimates: from the errors inside the runs,
and from the spread of the n results.
"""
import math
import re
import sys

import numpy as np


def complete_graph(N, r):
    """T_con(K_N, r) and T_unc(K_N, r), in steps"""
    if r == 1:
        return (N - 1) ** 2, (N - 1) * sum(1 / k for k in range(1, N))
    i = np.arange(1, N, dtype=float)
    q = 1 / r
    fixed = -np.expm1(i * math.log(q)) / -math.expm1(N * math.log(q))                 # P(fixation | i mutants)
    reach = (1 - q) / -np.expm1(i * math.log(q))                                      # P(1 -> i before 0)
    leave_up = r / (1 + r) * (1 - q) / -np.expm1((N - i) * math.log(q))               # from i to N without a return to i
    below = -np.expm1((i - 1) * math.log(q)) / -np.expm1(i * math.log(q))             # P(i-1 -> i before 0)
    leave_down = (1 - below) / (1 + r)
    visits = reach / (leave_up + leave_down)
    steps = (N + (r - 1) * i) * (N - 1) / ((1 + r) * i * (N - i))                     # mean number of steps before i changes
    return float((visits * fixed / fixed[0] * steps).sum()), float((visits * steps).sum())


def main(path):
    runs = {}
    for part in open(path).read().split("$ ./layered_graph_simulation ")[1:]:
        words = part.split()
        r, graph = float(words[0]), words[9]
        con = [float(x) for x in re.search(r"T_con/N = (\S+) \+- (\S+)", part).groups()]
        unc = [float(x) for x in re.search(r"T_unc/N = (\S+) \+- (\S+)", part).groups()]
        rho = float(re.search(r"fixation probability (\S+)", part).group(1))
        runs.setdefault((r, graph), []).append((con, unc, rho))
    for (r, graph), found in runs.items():
        N = sum(int(x) for x in open(graph).read().split("\n")[1].split())
        exact = complete_graph(N, r)
        n = len(found)
        print(f"r = {r}, N = {N}, {n} runs; K_N: T_con/N = {exact[0] / N:.4f}, T_unc/N = {exact[1] / N:.4f}, fixation probability"
              f" {(1 - 1 / r) / (1 - r ** -N) if r > 1 else 1 / N:.4f}; this graph: fixation probability {sum(f[2] for f in found) / n:.5f}")
        for name, k in (("T_con", 0), ("T_unc", 1)):
            x = np.array([f[k][0] for f in found])
            inside = math.sqrt(sum(f[k][1] ** 2 for f in found)) / n
            spread = x.std(ddof=1) / math.sqrt(n) if n > 1 else 0.0
            K = exact[k] / N
            print(f"    {name}/N = {x.mean():.3f} +- {max(inside, spread):.3f}   divided by the time of K_N: {x.mean() / K:.4f} +- {max(inside, spread) / K:.4f}")


if __name__ == "__main__":
    main(sys.argv[1])
