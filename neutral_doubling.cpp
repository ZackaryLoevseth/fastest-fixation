// neutral_doubling.cpp : the graphs of Section 4.3 (Theorem 1.1(b)) at r = 1, with k = 0 or a few doubling levels.
//
// At r = 1 the conditional fixation time from a uniformly random start is N times E[C], where C is the time at which the lineages of
// all N individuals have merged, when every vertex reproduces at rate 1.  This program simulates the merging lineages exactly and
// prints the mean of C.
//
// The graph: blocks of vertices that form a rooted tree.  Every block is a clique, and it is completely joined to its parent and to its
// children.  The block at level i has 2^i vertices, a block at level i > 0 has one child at level i-1, or two if i is one of the k
// doubling levels  l, 2l, ..., kl  with  l = floor(L/(k+1)).  The root is at level L and holds all other vertices, so that there are
// N = 2^(L+2) in all.  k = 0 gives a chain of halving blocks, essentially the graph H_N of Section 4.1.
//
// Within a block the lineages are exchangeable, so it is enough to know their number in every block.  A lineage at a vertex of block b
// jumps to a given neighbour in block c at rate 1/d_c, where d_c is the degree of the vertices of c; it merges with the lineage it
// finds there, if there is one.
//
// usage: neutral_doubling L k runs seed
// output: the number of blocks, E[C] with its standard error, and the ratio of N E[C] to T_con(K_N,1) = (N-1)^2.
//
// g++ -O2 -o neutral_doubling neutral_doubling.cpp
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;

struct Block { double n, d; int parent, level; vector<int> child; };

int main(int argc, char** argv) {
  if (argc < 5) { fprintf(stderr, "usage: neutral_doubling L k runs seed\n"); return 1; }
  int L = atoi(argv[1]), k = atoi(argv[2]), runs = atoi(argv[3]);
  mt19937_64 rng(atoi(argv[4]));
  auto uniform = [&]() { return (rng() >> 11) * 0x1.0p-53; };

  // the blocks
  const double N = ldexp(1.0, L + 2);
  const int l = L / (k + 1);
  vector<Block> B;
  B.push_back({0, 0, -1, L, {}});
  double used = 0;
  for (size_t b = 0; b < B.size(); b++) {
    int i = B[b].level;
    if (i == 0) continue;
    int children = (k > 0 && i % l == 0 && i / l <= k) ? 2 : 1;
    for (int c = 0; c < children; c++) {
      Block x{ldexp(1.0, i - 1), 0, (int)b, i - 1, {}};
      used += x.n;
      B[b].child.push_back(B.size());
      B.push_back(x);
    }
  }
  B[0].n = N - used;
  const int blocks = B.size();
  for (auto& x : B) {
    x.d = x.n - 1;
    if (x.parent >= 0) x.d += B[x.parent].n;
    for (int c : x.child) x.d += B[c].n;
  }

  // a lineage in block b leaves it at rate out[b]
  vector<double> q(blocks), out(blocks, 0.0);
  for (int b = 0; b < blocks; b++) q[b] = B[b].n / B[b].d;
  for (int b = 0; b < blocks; b++) {
    if (B[b].parent >= 0) out[b] += q[B[b].parent];
    for (int c : B[b].child) out[b] += q[c];
  }

  // binary tree of partial sums of the jump rates (only jumps that move a lineage or merge two)
  int size = 1;
  while (size < blocks) size *= 2;
  vector<double> tree(2 * size);
  double sum = 0, squares = 0;
  for (int run = 0; run < runs; run++) {
    vector<double> m(blocks);                                                  // lineages in each block
    double lineages = 0;
    for (int b = 0; b < blocks; b++) { m[b] = B[b].n; lineages += m[b]; }
    auto rate = [&](int b) { return m[b] * (out[b] + (m[b] - 1) / B[b].d); };
    fill(tree.begin(), tree.end(), 0.0);
    for (int b = 0; b < blocks; b++) tree[size + b] = rate(b);
    for (int i = size - 1; i > 0; i--) tree[i] = tree[2 * i] + tree[2 * i + 1];
    auto update = [&](int b) {
      int i = size + b;
      tree[i] = rate(b);
      for (i /= 2; i > 0; i /= 2) tree[i] = tree[2 * i] + tree[2 * i + 1];
    };
    double t = 0;
    while (lineages > 1.5) {
      t += -log(1 - uniform()) / tree[1];
      double x = uniform() * tree[1];
      int i = 1;
      while (i < size) { i *= 2; if (x >= tree[i]) { x -= tree[i]; i++; } }
      int b = i - size;
      if (b >= blocks || m[b] <= 0) continue;                                  // rounding at the end of the tree
      double inside = (m[b] - 1) / B[b].d, y = uniform() * (out[b] + inside);
      if (y < inside) { m[b]--; lineages--; update(b); continue; }             // two lineages of the same block merge
      y -= inside;
      int to = -1;
      if (B[b].parent >= 0) { if (y < q[B[b].parent]) to = B[b].parent; else y -= q[B[b].parent]; }
      if (to < 0) for (int c : B[b].child) { to = c; if (y < q[c]) break; y -= q[c]; }
      if (to < 0) continue;
      m[b]--;
      if (uniform() * B[to].n < m[to]) lineages--; else m[to]++;               // the vertex there holds a lineage, or not
      update(b);
      update(to);
    }
    sum += t;
    squares += t * t;
  }
  double mean = sum / runs, error = sqrt(max(0.0, squares / runs - mean * mean) / max(1, runs - 1));
  printf("N = 2^%d, k = %d: %d blocks, E[C] = %.1f +- %.1f, ratio to K_N %.6f\n", L + 2, k, blocks, mean, error, N * mean / ((N - 1) * (N - 1)));
}
