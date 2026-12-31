# Graphs that beat the complete graph: programs and Lean proofs

Programs, recorded output and formal proofs for the paper "Graphs that beat the complete graph: fixation times of the Birth-death Moran process" by Zackary Loevseth (December 2026). The paper is on Hexagon: [hexagon:2612.13087](https://hexagonmath.org/abs/2612.13087). The numbers of theorems below are the paper's.

In the Birth-death Moran process on a connected graph with N vertices, one mutant of fitness r starts at a random vertex, and its lineage takes over the graph or dies out. Is the complete graph K_N the graph on which this takes the fewest steps on average? For large N the answer is no: for the mean time given fixation at r = 1 and at every fixed r > 1, and for the mean absorption time at every r ≥ 1.

## Earlier work

The first graph that beats K_N is due to Peiwei Wu and Qian Peng (Zenodo, doi 10.5281/zenodo.24710320, 1 December 2026): 160 vertices, r = 1.0001. For r = 1 and large N, Sebastian Senge was the first to prove that K_N is not the fastest ([Hexagon 2612.08785](https://hexagonmath.org/abs/2612.08785), 26 December 2026), with the layered graphs called H_N here and the bound C·N·(log N)³, which is better than the bound of Theorem 4.1 below. He left the order of the smallest time open; Theorem 1.1 of the paper gives it. Theorem 1.6 is the argument of Haslegrave and Puljiz (2017) carried over. The paper has the full references.

## What is proved in Lean

All of it is in [lean/](lean/), and [lean/README.txt](lean/README.txt) names the Lean statement for each result.

| Paper | Statement | In Lean |
|---|---|---|
| Theorem 1.2 | Absorption time, every r ≥ 1: some graph needs at most C·N steps, every graph at least N/(r+1), and K_N at least (N−1)/(2r)·ln(N/2) | yes |
| Theorem 1.3 | Time given fixation, r a little above 1: some graph is faster than K_N by any given factor, from every starting vertex | yes, by a second proof (lean/theorem-1.3.pdf) |
| Theorem 1.5 | The graph with layers of 1, 4, 7, 15 and 32 vertices beats K_59 for every r from 1 to 1.01, in all three means | yes |
| Theorem 1.6 | K_N is the fastest regular graph, every r > 0 | yes, by a second proof (lean/theorem-1.6.pdf) |
| Proposition 1.7 | At r = 1 the time given fixation is at least N² times the slope of the fixation probability | yes |
| Theorem 4.1 | At r = 1 the graph H_N needs at most C·N·(ln N)⁵ steps; for N ≥ 12 with C = 4800 (random start) and 9600 (every start); H_N beats K_N for every N ≥ 2³⁵ | yes |
| Theorem 1.1 | At r = 1 the smallest time given fixation has the exact order N·(ln N)³/(ln ln N)² | no |
| Theorem 1.4 | At every fixed r > 1 some graph beats K_N by a constant factor for large N | no |
| Propositions 2.4, 3.2, A.1 | Lower bound for every graph; all graphs with at most ten vertices; two families for Conjecture 1.8 | no (3.2 is an exact integer computation, see below) |

So the answer "no" to each of the three questions is proved in Lean. The exact order at r = 1 and the statement for every fixed r > 1 are proved in the paper only.

There is no `sorry`, no added axiom and no `native_decide`. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`): [lean/axioms.txt](lean/axioms.txt). A build from a fresh copy and a second checker, [nanoda](https://github.com/ammkrn/nanoda_lib), which is separate from Lean's kernel, are recorded in [lean/logs/](lean/logs/). GitHub builds everything again at every change (Actions, "Build").

```
cd lean
lake exe cache get
lake build
lake env lean Fixation/AxiomReport.lean
```

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean/lean-toolchain`, `lean/lake-manifest.json`).

## Programs

[README.txt](README.txt) says what each program does, which statement of the paper it belongs to and how to run it. Two of them are parts of proofs and work in exact integer or rational arithmetic: `neutral_all_graphs.cpp` (Proposition 3.2, all 11,989,762 connected graphs with 3 to 10 vertices) and `layered_graph_certificate.py` (Table 3). `update_rules_certificate.py` confirms the four graphs of Remark 4.2 in rational arithmetic. The others are simulations, searches and floating-point checks, and no proof depends on them. The recorded output is in [output/](output/).

## Credit

Anthropic's Claude found the graphs of Theorems 1.1 to 1.5 and wrote the proofs, the Lean proofs and the programs. OpenAI's GPT found the proofs of Appendix A and the short proof of Proposition 2.4, and repeated the computation for Proposition 3.2 and two rows of Table 4 with its own programs. The written proofs were checked by the model that did not write them and by Google's Gemini. Zackary Loevseth designed and ran the workflow.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
