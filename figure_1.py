#!/usr/bin/env python3
"""figure_1.py

Draws Figure 1 of the paper (fig1.pdf).  Needs numpy, scipy and matplotlib.  Usage: python3 figure_1.py   (about two minutes)

Panel (a): every vertex and every edge of the graph G(1,4,7,15,32).
Panel (b): its three times divided by those of K_59, at r = 1, 1.005, ..., 1.08, from the floating-point solver in
           layered_graph_certificate.py, joined by a cubic spline.  The dots are the certified upper bounds recorded in
           output/layered_graph_certificate.txt, at the values of r where they prove that the graph is faster.
Panel (c): the times of the graphs H_N at r = 1 divided by those of K_N, from output/HN_simulation.txt.
"""
import re
from fractions import Fraction
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.ticker import FixedFormatter, FixedLocator, NullLocator
from scipy.interpolate import CubicSpline
import layered_graph_certificate as L

HERE = Path(__file__).resolve().parent
LAYERS = (1, 4, 7, 15, 32)


def times(r):
    """T_con, T_eq, T_unc of the graph divided by the times of K_59 (double precision)."""
    n, N = LAYERS, sum(LAYERS)
    h, t, u = L.solve(n, *L.rates(n, [False] * 4 + [True], r))
    unit = [tuple(int(i == j) for i in range(5)) for j in range(5)]
    H, T, U = ([z[e] for e in unit] for z in (h, t, u))
    con = sum(a * b for a, b in zip(n, T)) / sum(a * b for a, b in zip(n, H))
    eq = sum(a * b / g for a, b, g in zip(n, T, H)) / N
    unc = sum(a * b for a, b in zip(n, U)) / N
    con_K, unc_K = (float(z) for z in L.complete_graph(N, r))
    return con / con_K, eq / con_K, unc / unc_K


def certified():
    """The recorded certified ratios at which the graph is faster: {name: ([r], [ratio])}."""
    out, r = {"T_con": ([], []), "T_eq": ([], []), "T_unc": ([], [])}, None
    for line in (HERE / "output" / "layered_graph_certificate.txt").read_text().splitlines():
        m = re.match(r"G\((.*)\) N=\d+ r=(\S+) ", line)
        if m:
            r = float(Fraction(m.group(2))) if m.group(1) == "1,4,7,15,32" else None
        m = re.match(r"\s+(T_\w+)\s+<= .*ratio <= (\S+)\s+G is faster", line)
        if m and r is not None:
            out[m.group(1)][0].append(r); out[m.group(1)][1].append(float(m.group(2)))
    return out


rs = [1 + Fraction(k, 200) for k in range(17)]
curve = np.array([times(r) for r in rs])
x = np.array([float(r) for r in rs])
for a, b in zip(x, curve):
    print("r = %.3f   T_con %.5f   T_eq %.5f   T_unc %.5f" % (a, *b))
rows = [l.split() for l in (HERE / "output" / "HN_simulation.txt").read_text().splitlines()]
sim = np.array([[float(a) for a in l] for l in rows if len(l) == 6 and l[0].isdigit()])
N = sim[:, 0]
harmonic = np.array([np.sum(1 / np.arange(1, int(m))) for m in N])
con, con_se = N * sim[:, 2] / (N - 1) ** 2, N * sim[:, 3] / (N - 1) ** 2
unc, unc_se = sim[:, 4] / ((N - 1) * harmonic), sim[:, 5] / ((N - 1) * harmonic)

plt.rcParams.update({"font.family": "DejaVu Sans", "mathtext.fontset": "dejavusans", "font.size": 9, "axes.labelsize": 9,
                     "xtick.labelsize": 7, "ytick.labelsize": 7, "axes.spines.top": False, "axes.spines.right": False,
                     "axes.linewidth": 0.8, "pdf.fonttype": 42})
BLUE, RED, DARK, GREY = "#0067A5", "#C8501E", "#222222", "#6B6B6B"
fig = plt.figure(figsize=(6.5, 2.6))
axA = fig.add_axes([0.035, 0.03, 0.30, 0.90])
axB = fig.add_axes([0.435, 0.175, 0.225, 0.735])
axC = fig.add_axes([0.765, 0.175, 0.225, 0.735])

half, level = [0, 0.30, 0.48, 0.74, 1.0], [4.0, 3.12, 2.24, 1.28, 0.0]
pos = [np.linspace(-w, w, m) if m > 1 else np.zeros(1) for m, w in zip(LAYERS, half)]
for k, alpha in enumerate([0.85, 0.50, 0.30, 0.16]):
    joined = [[(a, level[k]), (b, level[k + 1])] for a in pos[k] for b in pos[k + 1]]
    axA.add_collection(LineCollection(joined, colors=[(0.25, 0.25, 0.25, alpha)], linewidths=0.45, zorder=1))
angle, arcs = np.linspace(0, np.pi, 40), []
for i in range(LAYERS[-1]):
    for j in range(i + 1, LAYERS[-1]):
        mid, rad = (pos[4][i] + pos[4][j]) / 2, (pos[4][j] - pos[4][i]) / 2
        arcs.append(np.column_stack([mid + rad * np.cos(angle), -0.95 * rad * np.sin(angle)]))
axA.add_collection(LineCollection(arcs, colors=[(0.25, 0.25, 0.25, 0.16)], linewidths=0.45, zorder=1))
for k, size in enumerate([16, 14, 12, 9, 7]):
    axA.scatter(pos[k], np.full(LAYERS[k], level[k]), s=size, color=DARK, zorder=3, linewidths=0)
    axA.text(-1.13, level[k], str(LAYERS[k]), ha="right", va="center", fontsize=8)
axA.text(-1.13, 4.42, "vertices", ha="right", va="center", fontsize=8, color=GREY)
axA.set_xlim(-1.62, 1.06); axA.set_ylim(-1.08, 4.62); axA.axis("off")

fine = np.linspace(1, 1.08, 321)
axB.axhspan(0.90, 1.0, color="#EEF2F5", zorder=0, linewidth=0)
axB.axhline(1, color=GREY, lw=0.7, zorder=1)
for j, (name, colour) in enumerate((("T_con", BLUE), ("T_eq", BLUE), ("T_unc", RED))):
    style = {"dashes": (3.2, 1.6), "lw": 1.3} if name == "T_eq" else {"lw": 1.5}
    axB.plot(fine, CubicSpline(x, curve[:, j])(fine), color=colour, zorder=3, **style)
    axB.plot(*certified()[name], "o", ms=3.3, color=colour, mec="white", mew=0.35, zorder=4)
axB.text(1.0565, 1.083, r"$T_{\mathrm{eq}}$", color=BLUE, fontsize=9, ha="right", va="bottom")
axB.text(1.0665, 1.047, r"$T_{\mathrm{con}}$", color=BLUE, fontsize=9, ha="left", va="center")
axB.text(1.037, 0.9705, r"$T_{\mathrm{unc}}$", color=RED, fontsize=9, ha="center", va="center")
axB.text(1.0815, 0.9565, r"$G_{59}$ faster", fontsize=8, color=GREY, ha="right", va="center")
axB.set_xlim(0.996, 1.084); axB.set_ylim(0.95, 1.122)
axB.set_xticks([1, 1.02, 1.04, 1.06, 1.08]); axB.set_yticks([0.96, 1.00, 1.04, 1.08, 1.12])
axB.set_xlabel(r"fitness of the mutant, $r$"); axB.set_ylabel(r"time on $G_{59}$ / time on $K_{59}$")

axC.axhspan(1e-3, 1.0, color="#EEF2F5", zorder=0, linewidth=0)
axC.axhline(1, color=GREY, lw=0.7, zorder=1)
axC.errorbar(N, con, yerr=con_se, color=BLUE, lw=1.2, marker="o", ms=3.0, mew=0, elinewidth=0.6, zorder=3)
axC.errorbar(N, unc, yerr=unc_se, color=RED, lw=1.2, marker="s", ms=2.8, mew=0, elinewidth=0.6, zorder=3)
axC.set_xscale("log"); axC.set_yscale("log"); axC.set_xlim(4, 2.2e6); axC.set_ylim(0.0025, 2.0)
axC.xaxis.set_major_locator(FixedLocator([1e1, 1e2, 1e3, 1e4, 1e5, 1e6])); axC.xaxis.set_minor_locator(NullLocator())
axC.xaxis.set_major_formatter(FixedFormatter(["$10$", "", "$10^3$", "", "$10^5$", ""]))
axC.yaxis.set_major_locator(FixedLocator([1, 0.3, 0.1, 0.03, 0.01, 0.003])); axC.yaxis.set_minor_locator(NullLocator())
axC.yaxis.set_major_formatter(FixedFormatter(["1", "0.3", "0.1", "0.03", "0.01", "0.003"]))
axC.text(2.5e4, 0.72, r"$T_{\mathrm{unc}}$", color=RED, fontsize=9, ha="left", va="center")
axC.text(2.9e3, 0.115, r"$T_{\mathrm{con}}$", color=BLUE, fontsize=9, ha="right", va="center")
axC.text(5.2, 0.0037, r"$H_N$ faster", fontsize=8, color=GREY, ha="left", va="center")
axC.set_xlabel(r"number of vertices, $N$"); axC.set_ylabel(r"time on $H_N$ / time on $K_N$")
for letter, left in (("a", 0.0), ("b", 0.335), ("c", 0.672)):
    fig.text(left, 0.955, letter, fontsize=10, fontweight="bold", ha="left", va="center")
fig.savefig(HERE / "fig1.pdf", bbox_inches="tight", pad_inches=0.02)
