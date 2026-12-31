
// direct_simulation.cpp
// The Birth-death process on a graph, simulated from its definition.
//
// In each step a parent is chosen with probability proportional to fitness (mutant r,
// resident 1), then one of its neighbours uniformly at random, and the neighbour takes the
// parent's type.  Every step is counted, also a step that changes nothing.  The first mutant
// is at a uniformly random vertex.  No duality, no lumping of states, no skipped steps.
//
// The parent is chosen by rejection: take a uniformly random vertex and accept it with
// probability fitness/max(r,1).  Rejected proposals are not steps.
//
// build: g++ -O3 -march=native -std=c++17 -o direct_simulation direct_simulation.cpp
// usage: direct_simulation EDGES r RUNS SEED [mt]
//   EDGES: text file, first line N, then one edge "u v" per line, 0 <= u,v < N (make_edges.py)
//   mt:    use std::mt19937_64 instead of PCG64
// output: one line per starting vertex:
//   v runs fixations sum(T;fix) sum(T^2;fix) sum(T) sum(T^2)
// direct_simulation_summary.py adds these lines up.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
typedef unsigned __int128 u128;
struct Pcg64 { // PCG XSL-RR 128/64 (O'Neill 2014)
  u128 state, inc;
  static u128 mult() { return ((u128)2549297995355413924ULL << 64) + 4865540595714422341ULL; }
  explicit Pcg64(uint64_t seed) {
    std::seed_seq q{(uint32_t)seed, (uint32_t)(seed >> 32), 0x5eedu};
    uint32_t w[8];
    q.generate(w, w + 8);
    state = ((u128)(((uint64_t)w[0] << 32) | w[1]) << 64) | (((uint64_t)w[2] << 32) | w[3]);
    inc = (((u128)(((uint64_t)w[4] << 32) | w[5]) << 64) | (((uint64_t)w[6] << 32) | w[7])) | 1;
    (*this)();
  }
  uint64_t operator()() {
    state = state * mult() + inc;
    uint64_t x = (uint64_t)(state >> 64) ^ (uint64_t)state;
    unsigned r = state >> 122;
    return (x >> r) | (x << ((-r) & 63));
  }
};
template <class G> inline uint32_t below(G &g, uint32_t n) { // uniform on 0..n-1, exact
  uint64_t x = g() >> 32;
  uint64_t m = x * n;
  uint32_t l = (uint32_t)m;
  if (l < n) {
    uint32_t t = (-n) % n;
    while (l < t) {
      x = g() >> 32;
      m = x * n;
      l = (uint32_t)m;
    }
  }
  return m >> 32;
}
template <class G>
void run(G &g, int N, const std::vector<int> &off, const std::vector<int> &adj, double r, long runs) {
  std::vector<long> cnt(N, 0), fx(N, 0);
  std::vector<long double> f1(N, 0), f2(N, 0), a1(N, 0), a2(N, 0);
  std::vector<unsigned char> mut(N, 0);
  const double top = r > 1 ? r : 1;
  const double pm = r / top, pr = 1 / top; // acceptance probabilities
  const uint64_t am = pm >= 1 ? ~0ULL : (uint64_t)(pm * 18446744073709551616.0L),
                 ar = pr >= 1 ? ~0ULL : (uint64_t)(pr * 18446744073709551616.0L);
  const bool neutral = (r == 1);
  for (long k = 0; k < runs; k++) {
    std::memset(mut.data(), 0, N);
    int v0 = below(g, N);
    mut[v0] = 1;
    int m = 1;
    long t = 0;
    while (m != 0 && m != N) {
      int u;
      if (neutral) u = below(g, N);
      else
        for (;;) {
          u = below(g, N);
          uint64_t lim = mut[u] ? am : ar;
          if (lim == ~0ULL || g() < lim) break;
        }
      int w = adj[off[u] + below(g, off[u + 1] - off[u])];
      m += (int)mut[u] - (int)mut[w];
      mut[w] = mut[u];
      t++;
    }
    long double x = t;
    cnt[v0]++;
    a1[v0] += x;
    a2[v0] += x * x;
    if (m == N) {
      fx[v0]++;
      f1[v0] += x;
      f2[v0] += x * x;
    }
  }
  for (int v = 0; v < N; v++)
    printf("%d %ld %ld %.0Lf %.0Lf %.0Lf %.0Lf\n", v, cnt[v], fx[v], f1[v], f2[v], a1[v], a2[v]);
}
int main(int c, char **a) {
  if (c < 5) {
    fprintf(stderr, "usage: %s EDGES r RUNS SEED [mt]\n", a[0]);
    return 1;
  }
  FILE *f = fopen(a[1], "r");
  int N;
  if (!f || fscanf(f, "%d", &N) != 1) return 1;
  std::vector<std::vector<int>> nb(N);
  int u, v;
  while (fscanf(f, "%d %d", &u, &v) == 2) {
    if (u == v || u < 0 || v < 0 || u >= N || v >= N) return 2;
    nb[u].push_back(v);
    nb[v].push_back(u);
  }
  std::vector<int> off(1, 0), adj;
  for (auto &x : nb) {
    for (int y : x) adj.push_back(y);
    off.push_back(adj.size());
  }
  std::vector<int> st{0};
  std::vector<char> seen(N, 0);
  seen[0] = 1;
  int k = 1;
  while (!st.empty()) {
    int x = st.back();
    st.pop_back();
    for (int y : nb[x])
      if (!seen[y]) {
        seen[y] = 1;
        k++;
        st.push_back(y);
      }
  }
  if (k != N) {
    fprintf(stderr, "not connected\n");
    return 3;
  }
  double r = atof(a[2]);
  long runs = atol(a[3]);
  uint64_t seed = strtoull(a[4], 0, 10);
  if (c > 5) {
    std::mt19937_64 g(seed);
    run(g, N, off, adj, r, runs);
  } else {
    Pcg64 g(seed);
    run(g, N, off, adj, r, runs);
  }
}
