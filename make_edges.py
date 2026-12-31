"""make_edges.py

Writes the edge list of a layered graph for direct_simulation.cpp: first the number of vertices, then one edge "u v" per line.
Consecutive layers are completely joined.  The last layer is a clique; with --cliques every layer is one.

    python3 make_edges.py 1,4,7,15,32 > G59.txt                     the graph of Theorem 1.5
    python3 make_edges.py 59 > K59.txt                              the complete graph
    python3 make_edges.py --cliques 1,2,4,8,16,32,64 > H127.txt     the graph H_127
    python3 make_edges.py --cliques 20,10,130 > WP160.txt           two cliques with 30 and 140 vertices that share 10 (Wu and Peng)
"""
import sys

sizes = [int(x) for x in sys.argv[-1].split(',')]
cliques = '--cliques' in sys.argv
layers, first = [], 0
for n in sizes:
    layers.append(range(first, first + n))
    first += n
print(first)
for i, layer in enumerate(layers):
    for u in layer:
        if cliques or i == len(layers) - 1:
            for v in layer:
                if v > u:
                    print(u, v)
        if i + 1 < len(layers):
            for v in layers[i + 1]:
                print(u, v)
