
Programs, recorded output and formal proofs for the paper
"Graphs that beat the complete graph: fixation times of the Birth-death Moran process"

EXACT COMPUTATIONS (parts of proofs)

neutral_all_graphs.cpp
    Proposition 3.2.  For every connected graph with 3 <= N <= 10 vertices other than K_N it proves, in integer arithmetic,
    that at r = 1 the conditional fixation time is larger than (N-1)^2 and larger than 2N(N-1) times the derivative of the
    fixation probability.  It also proves which graph has the smallest value of each of the two ratios (Section 4.4).
        g++ -O3 -march=native -std=c++17 -o neutral_all_graphs neutral_all_graphs.cpp
        geng -cq 8 | ./neutral_all_graphs
    geng belongs to nauty (https://pallini.di.uniroma1.it; on Ubuntu it is called nauty-geng).  We used version 2.8.8.
    On our machine N = 9 took seconds and N = 10 about 50 minutes on one core.  The recorded run was split into
    geng -cq 9 i/4 with i = 0, ..., 3 and geng -cq 10 i/16 with i = 0, ..., 15.
    Output: output/neutral_all_graphs.txt, a digest of what the program printed, with the number of graphs, the sha256 of
    the list and the exit status of every part.  All counters not_proved_i and not_proved_ii are 0.
    The file is left as it was run, so that its sha256 is the one in the record.  Two of its comments are not exact: the
    function nano gives a lower or an upper bound in billionths, which need not be the exact floor, and detailed balance
    holds among the sets of one size (a merger has no reverse move).  Neither matters for the proof.

layered_graph_certificate.py
    Table 3 and the other bounds of Section 8, for the three means and for every single starting vertex (Python 3 with
    numpy).  The proof of Theorem 1.5 for all r from 1 to 1.01 is in lean/.
        python3 layered_graph_certificate.py 1,4,7,15,32 1 1001/1000 1005/1000 101/100
    Floating point is used only to find the bounds.  The inequalities that prove them are checked in integer arithmetic.
    Output: output/layered_graph_certificate.txt.

update_rules_certificate.py
    Remark 4.2.  On four graphs with nine vertices the mean time until one type is left, when all vertices start with
    different types, is larger under death-Birth than under Birth-death updating.  For both rules it equals T_con at r = 1.
    (Python 3 with numpy; the inequalities are checked in rational arithmetic.)
        python3 update_rules_certificate.py
    Output: output/update_rules.txt.

FORMAL PROOFS

lean/                       proofs of Theorems 1.2, 1.3, 1.5, 1.6 and 4.1 and Proposition 1.7 in Lean 4 with Mathlib.  See lean/README.txt.
                            The formal proofs of Theorems 1.3 and 1.6 differ from those in Sections 6 and 3.1; they are written out in
                            lean/theorem-1.3.pdf and lean/theorem-1.6.pdf.

FLOATING-POINT PROGRAMS (searches and checks, not used in proofs)

direct_simulation.cpp       simulates the process vertex by vertex, straight from its definition (Section 8.1).  make_edges.py
                            writes the graphs it reads, direct_simulation_summary.py adds up its output.
layered_graph_numeric.py    solves the linear equations for the three times of a layered graph in double precision; the graph with 120
                            vertices at r = 1.05 and 1.07 (Section 8.3).  Python 3 with numpy and scipy, two minutes, 1 GB of memory.
class_forward.cpp           simulation and search for graphs made of a few classes of vertices, at larger r (Section 8.3).
layered_graph_simulation.cpp
                            simulates explicit layered graphs with up to a few million vertices, vertex by vertex (Table 4).  The graphs are in
                            layered_graphs/.  layered_graph_summary.py turns the recorded runs into Table 4.
proof_inequalities.py       tests the statements of Section 2 on small random graphs, and evaluates the inequalities in the
                            proofs of Sections 4 to 7 with the constants as printed (Python 3 with numpy, half a minute).
every_r_prediction.py       the size of the gain in Theorem 1.4 to leading order in ln N, for layers of equal size and for layers that
                            grow; a heuristic computation (Remark 7.8).  The search for growing layers is coarse, so its limits
                            are examples and not the smallest ones.
neutral_doubling.cpp        simulation of the coalescing lineages on the graphs of Section 4.3 with and without a doubling level (Remark 4.3).
update_rules_all_graphs.cpp both update rules on every graph of a list (Remark 4.2).  Output: output/update_rules.txt.
all_graphs_solver.cpp       all three times for every graph of a list and any r (Section 3.2).
HN_simulation.cpp           simulation of the coalescing lineages on the graphs H_N (Table 5).
small_example_search.cpp    search for small graphs that beat K_N at r = 1 (Section 8.2).
class_patterns.py           the list of patterns used by that search.
    How to build and run each program is written at its top.  The recorded outputs are in output/ under the same names.

FIGURE

figure_1.py                 draws Figure 1 from the solver in layered_graph_certificate.py and the recorded outputs
                            (Python 3 with numpy, scipy and matplotlib; about two minutes).
