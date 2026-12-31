Proofs in Lean 4 of Theorem 1.2, Theorem 1.3, Theorem 1.5, Theorem 1.6, Proposition 1.7 and Theorem 4.1 of the paper
"Graphs that beat the complete graph: fixation times of the Birth-death Moran process"

THE PROCESS

Fixation/BD.lean        one step of the process (bdStep), the conditional fixation time (fixationTime), one mutant at a uniformly
                        random vertex (uniformStart)
Fixation/Compare.lean   the absorption time (absorptionTime)
Fixation/Chain.lean     the law of a trajectory (chain), the hitting time (hitTime) and the event that a state is reached (reach)

THEOREM 1.2: THE ABSORPTION TIME

The statements are in Fixation/OrderN.lean.

exists_linear
    For every r0 there is C such that for every N >= 2 some connected graph on N vertices has absorptionTime at most C N for all r
    with 1 <= r <= r0, for a uniformly random start.
le_absorption
    On every connected graph with N >= 2 vertices the absorption time is at least N / (r + 1), for every r >= 1.
le_absorption_complete
    On K_N it is at least (N - 1) / (2 r) * log(N / 2), for every N >= 2 and r >= 1.
absorptionTime_complete
    The absorption time of K_N, exactly, for every r > 0.
complete_not_fastest, complete_not_fastest_factor
    For every r0 (and every factor K) and all large N some connected graph on N vertices has a smaller absorption time than K_N
    (smaller by the factor K), for all r with 1 <= r <= r0 at once.  This is Remark 5.2 of the paper.

Fixation/Root.lean      Proposition 5.1 of the paper (Root.absorptionTime_le).  The conditions are in "structure Root".
Fixation/Tower.lean     the graph of Section 5.2.  The layers are numbered from the root here (level 0), from the sink in the paper,
                        and the number of vertices of the sink is called s here and z in the paper.

THEOREM 1.3: THE CONDITIONAL TIME FOR r CLOSE TO 1

The statements are at the end of Fixation/NearOne.lean.

complete_loses_near_one
    For every epsilon > 0 there is r1 > 1 such that for every r with 1 < r < r1 and every large N some connected graph on N vertices
    has, from every starting vertex, a conditional fixation time of at most epsilon times the one of K_N.  The same holds for a
    uniformly random start.  How large N has to be depends on r.
complete_loses_rate
    For r = 1 + a with 0 < a <= exp(-100) and every large N the factor can be 20000 log(log(1/a)) / log(1/a).

This proof is not the one in Section 6 of the paper.  It uses one function of the state for all starting vertices, and it is written
out in theorem-1.3.pdf in this folder.  There Lemma 6.1 is conditional_le (Fixation/Conditional.lean), Lemma 6.2 is exists_gap
(Fixation/NearOne.lean), Proposition 6.3 is Core.fixationTime_le (Fixation/Near.lean, the conditions are in "structure Core"), the
graph is in Fixation/Rook.lean, and the lower bound for K_N is in Fixation/TopLower.lean.

THEOREM 1.5: A GRAPH WITH 59 VERTICES

Fixation/G59/Step.lean  the graph G59 (at the top)
Fixation/FiftyNine.lean the theorem (at the end)

fifty_nine
    For every r with 1 <= r <= 1.01 the graph G59 is connected, and each of these three means is smaller on G59 than on K_59:
        fixationTime with a uniformly random start                                      T_con of the paper
        the average over the 59 vertices v of fixationTime with the first mutant at v   T_eq
        absorptionTime with a uniformly random start                                    T_unc

Fixation/G59/Table*.lean and Fixation/K59/Tables.lean hold tables of integers.  They were made by tools/g59_tables.py, which does
not have to be trusted: Lean's kernel checks every inequality between these integers that the proof uses (G59/Pass*.lean,
K59/Bounds.lean).  The bounds for the times that follow from these tables are a little weaker than those in Table 3 of the paper,
which come from ../layered_graph_certificate.py.

THEOREM 1.6: REGULAR GRAPHS

The statements are at the end of Fixation/Regular.lean.  G is a connected regular graph on N >= 3 vertices other than K_N.

complete_fastest
    For every r > 0 and every starting vertex the absorption time, the time given fixation and the time given extinction
    (extinctionTime, defined in the same file) are strictly larger on G than on K_N.
complete_fastest_uniform, complete_fastest_of_single
    The same for a uniformly random starting vertex and for any law of the starting vertex.
fix_regular
    On every connected regular graph the fixation probability from a set of k mutants is the same function of k as on K_N.
lt_mergeMean_univ
    Corollary 3.1 of the paper, with time counted in steps of the process.

This proof is not the one in Section 3.1 of the paper.  It compares with one test function of the state and does not condition on the
directions of the changes.  It is written out in theorem-1.6.pdf in this folder.  The version for symmetric matrices, which the paper
mentions after its proof, is not proved here.

PROPOSITION 1.7: SPEED AND AMPLIFICATION

The statements are in Fixation/Slope.lean.

sq_mul_deriv_le_fixationTime
    On every connected graph with N >= 2 vertices the fixation probability of one mutant at a uniformly random vertex is
    differentiable in r at r = 1, and N^2 times its derivative is at most the conditional fixation time at r = 1.
hasDerivAt_fixationProbability
    The derivative, as a sum of mean meeting times of two lineages (a special case of the formula of Allen et al. 2021).
fixationTime_eq_mergeMean
    At r = 1 the conditional fixation time is the mean time until the lineages of all N individuals have merged.

THEOREM 4.1: THE GRAPHS H_N

H_N is the graph on 1, ..., N in which x and y are joined if floor(log2 x) and floor(log2 y) differ by at most 1.  In the files
the vertex x of Fin N stands for the number x + 1, and "Theorem 1" in the comments is Theorem 4.1 of the paper.
The graph is in Fixation/Graph.lean, and all statements but the second are in Fixation/Main.lean.

theorem_one
    There is C such that at r = 1 the conditional fixation time of H_N is at most C N (ln N)^5 for every N >= 3, for a
    uniformly random start and for every single start.
H_uniform_le_log, H_single_le_log      (Fixation/Upper.lean)
    The same for N >= 12 with the constants 4800 (random start) and 9600 (every single start).
theorem_one_complete
    At r = 1 the conditional fixation time of K_N is (N-1)^2, for a uniformly random start and for every single start.
ratio_tendsto_zero
    At r = 1 the ratio of the two times tends to 0.
complete_graph_not_fastest
    For every N >= 2^35 there is r0 > 1 such that H_N is connected and strictly faster than K_N for all r with 1 <= r < r0.
complete_graph_not_fastest_every_start
    The same for every pair of single starting vertices, for N >= 2^36.
not_completeGraphFastest
    It is not true that K_N has the smallest conditional fixation time among all connected graphs for all N >= 2 and r > 1.

AXIOMS

There is no "sorry", no added axiom and no compiled code that has to be trusted: axioms.txt has the output of
Fixation/AxiomReport.lean, which lists only propext, Classical.choice and Quot.sound.  The checker nanoda, which is independent of
Lean's own kernel, accepts the theorems and everything they rest on.

TO BUILD IT

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1, fixed in lean-toolchain and lake-manifest.json:
    lake exe cache get
    lake build
    lake env lean Fixation/AxiomReport.lean
Apart from Mathlib this takes a few minutes.
