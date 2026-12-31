"""direct_simulation_summary.py

Adds up outputs of direct_simulation.cpp for one graph and one r, and prints the three means with their standard errors.

    python3 direct_simulation_summary.py FILE [FILE ...]
"""
import sys
from math import sqrt

rows = {}
for name in sys.argv[1:]:
    for line in open(name):
        v, *x = line.split()
        old = rows.get(int(v), [0] * 6)
        rows[int(v)] = [a + int(b) for a, b in zip(old, x)]

runs, fix, t1, t2, a1, a2 = map(sum, zip(*rows.values()))
con = t1 / fix
unc = a1 / runs
print(f'{runs} runs, {fix} fixations')
print(f'    T_con {con:10.3f} +- {sqrt((t2 / fix - con ** 2) / fix):.3f}    (runs that end with fixation)')
none = sum(x[1] == 0 for x in rows.values())
if none:
    print(f'    T_eq  not estimated: {none} starting vertices have no run that ends with fixation')
else:
    means = [(x[2] / x[1], x[3] / x[1], x[1]) for x in rows.values()]
    eq = sum(m for m, _, _ in means) / len(means)
    print(f'    T_eq  {eq:10.3f} +- {sqrt(sum((s - m * m) / n for m, s, n in means)) / len(means):.3f}'
          '    (mean over the starting vertices of the conditional time)')
print(f'    T_unc {unc:10.3f} +- {sqrt((a2 / runs - unc ** 2) / runs):.3f}    (all runs)')
