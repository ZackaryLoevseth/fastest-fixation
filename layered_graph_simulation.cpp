// layered_graph_simulation.cpp
// T_con and T_unc of the Birth-death process on explicit layered graphs with up to a few million vertices, by simulation of the
// single vertices.  Used for Table 4 in Section 8.3.
//
// The graph.  Layer j has n_j vertices, and edges join vertices of the same layer or of neighbouring layers.  The edges inside a layer,
// and those between two neighbouring layers, form a blow-up of a random regular (biregular) simple graph: the vertices are divided into
// groups of equal size, and two groups are joined completely or not at all.  So all vertices of a layer have the same degree.  A vertex
// belongs to one group for the join below its layer, to another one for the join above it, and to a third one for the edges inside.
//
// Input (standard input):   m                                  number of layers
//                           n_0 ... n_{m-1}                    sizes
//                           m lines "g k"                      layer j: groups of g vertices, each joined to k other groups (k = 0: no edges)
//                           m-1 lines "g h k"                  layers j, j+1: groups of g vertices of layer j, each joined to k groups of h
//                                                              vertices of layer j+1 (k = 0: all pairs of vertices are joined)
//
// The process.  Every individual reproduces at a rate equal to its fitness and its offspring goes to a uniformly random neighbour.  Only
// events that involve a mutant are simulated (a mutant reproduces, or it is hit), or, when the mutants have the majority, only events
// that involve a resident.  In a configuration X the process makes N + (r-1)|X| steps per unit of time, so the number of steps between
// two simulated events is replaced by its conditional mean.  This changes no mean.
//
// The estimate.  Give a vertex x the weight (smallest degree)/deg(x); at r = 1 the fixation probability from x is proportional to it.  A run
// that ends with fixation is cut at the first time at which the mutants have a total weight of at least M1, and at the first later time
// with only M2 residents.  In every block the program simulates EARLY first parts, continues the last of them through the middle part, and
// then simulates LATE last parts from the configuration reached there.  T_con is estimated by the mean over the blocks of (mean of the
// first parts) + (middle part) + (mean of the last parts).  With EARLY = LATE = 1 these are simply complete runs, and a run in which the
// mutants die out after the first cut is counted among the runs without fixation.  With more parts per block the estimate is unbiased as
// long as this never happens; for the values of M1 used there it has a tiny probability (of the order of r^-M1), and the program stops
// with an error if it occurs.  The standard error is computed from the blocks, which are independent.
//
// build: g++ -O3 -march=native -std=c++17 -o layered_graph_simulation layered_graph_simulation.cpp
// usage: layered_graph_simulation r BLOCKS EARLY LATE M1 M2 GRAPH_SEED SEED < graph.txt
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <utility>
#include <vector>
using namespace std;

[[noreturn]] void fail(const string &what) { fprintf(stderr, "error: %s\n", what.c_str()); exit(1); }

struct Rng {  // xoshiro256**, seeded with splitmix64
  uint64_t s[4];
  static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
  explicit Rng(uint64_t seed) {
    for (uint64_t &a : s) {
      uint64_t z = (seed += 0x9e3779b97f4a7c15ULL);
      z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
      z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
      a = z ^ (z >> 31);
    }
  }
  uint64_t next() {
    uint64_t out = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
    s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
    return out;
  }
  double unit() { return (next() >> 11) * 0x1.0p-53; }                                       // [0,1)
  uint32_t below(uint32_t n) { return (uint32_t)(((next() >> 32) * (uint64_t)n) >> 32); }    // 0 ... n-1
};

// A random simple biregular graph: `left` groups with a neighbours each, `right` groups with c each (left*a = right*c).  The half-edges are
// paired at random, then double edges are removed by switches with random other edges.
void biregular(uint32_t left, uint32_t right, uint32_t a, uint32_t c, vector<uint32_t> &up, vector<uint32_t> &down, Rng &g) {
  if ((uint64_t)left * a != (uint64_t)right * c || a > right || c > left) fail("the two layers cannot be joined like this");
  size_t e = (size_t)left * a;
  up.resize(e);
  for (size_t i = 0; i < e; i++) up[i] = i / c;
  for (size_t i = e; i > 1; i--) swap(up[i - 1], up[g.next() % i]);
  auto has = [&](size_t row, uint32_t x, size_t except) {
    for (size_t i = row * a; i < (row + 1) * a; i++) if (i != except && up[i] == x) return true;
    return false;
  };
  for (bool again = true; again;) {
    again = false;
    for (size_t i = 0; i < e; i++)
      while (has(i / a, up[i], i)) {
        size_t k = g.next() % e;
        if (k / a != i / a && !has(i / a, up[k], i) && !has(k / a, up[i], k)) { swap(up[i], up[k]); again = true; break; }
      }
  }
  down.assign(e, 0);
  vector<uint32_t> filled(right, 0);
  for (size_t i = 0; i < e; i++) down[(size_t)up[i] * c + filled[up[i]]++] = i / a;
}

// A random simple k-regular graph on n groups: a circulant graph, changed by 5 random switches for every edge.
void regular(uint32_t n, uint32_t k, vector<uint32_t> &nb, Rng &g) {
  if (k >= n || (k % 2 && n % 2)) fail("no regular graph with this degree");
  vector<pair<uint32_t, uint32_t>> edge;
  for (uint32_t d = 1; d <= k / 2; d++) for (uint32_t i = 0; i < n; i++) edge.push_back({i, (i + d) % n});
  if (k % 2) for (uint32_t i = 0; i < n / 2; i++) edge.push_back({i, i + n / 2});
  vector<vector<uint32_t>> a(n);
  for (auto &x : edge) { a[x.first].push_back(x.second); a[x.second].push_back(x.first); }
  auto joined = [&](uint32_t x, uint32_t y) { return find(a[x].begin(), a[x].end(), y) != a[x].end(); };
  auto change = [&](uint32_t x, uint32_t y, uint32_t z) { *find(a[x].begin(), a[x].end(), y) = z; };
  for (size_t t = 0; t < 5 * edge.size(); t++) {
    size_t i = g.next() % edge.size(), l = g.next() % edge.size();
    auto [x, y] = edge[i];
    auto [z, w] = edge[l];
    if (g.next() & 1) swap(z, w);
    if (x == z || x == w || y == z || y == w || joined(x, w) || joined(z, y)) continue;
    change(x, y, w); change(y, x, z); change(z, w, y); change(w, z, x);      // xy, zw  ->  xw, zy
    edge[i] = {x, w};
    edge[l] = {z, y};
  }
  nb.clear();
  for (auto &row : a) nb.insert(nb.end(), row.begin(), row.end());
}

struct Join {          // layers j and j+1
  bool all;            // every pair joined
  uint32_t gsize, hsize, k, c;       // group sizes below and above; a lower group has k upper neighbours, an upper group has c lower ones
  uint32_t lower, upper;             // numbers of groups
  vector<uint32_t> up, down;
};
struct Graph {
  int m;
  uint32_t N;
  vector<uint32_t> n, first, isize, ideg;       // sizes, first vertex of each layer, group size and degree inside
  vector<vector<uint32_t>> inside;
  vector<Join> join;
  vector<uint8_t> layer;
  vector<double> dDown, dIn, dUp, deg;          // numbers of neighbours in the layer below, in the same layer, in the layer above
  vector<double> hDown, hIn, hUp, hit;          // sum over those neighbours u of 1/deg(u): the rate at which residents there hit the vertex
  double maxHit;

  void read(Rng &g) {
    if (scanf("%d", &m) != 1 || m < 1 || m > 200) fail("number of layers");
    n.resize(m); isize.resize(m); ideg.resize(m); inside.resize(m); join.resize(m - 1); first.assign(m + 1, 0);
    for (auto &x : n) if (scanf("%u", &x) != 1) fail("sizes");
    for (int j = 0; j < m; j++) {
      if (scanf("%u %u", &isize[j], &ideg[j]) != 2) fail("edges inside a layer");
      if (ideg[j]) { if (n[j] % isize[j]) fail("group size inside a layer"); regular(n[j] / isize[j], ideg[j], inside[j], g); }
      first[j + 1] = first[j] + n[j];
    }
    N = first[m];
    for (int j = 0; j + 1 < m; j++) {
      Join &q = join[j];
      if (scanf("%u %u %u", &q.gsize, &q.hsize, &q.k) != 3) fail("edges between layers");
      q.all = q.k == 0;
      if (q.all) continue;
      if (n[j] % q.gsize || n[j + 1] % q.hsize) fail("group size between layers");
      q.lower = n[j] / q.gsize;
      q.upper = n[j + 1] / q.hsize;
      if ((uint64_t)q.lower * q.k % q.upper) fail("not biregular");
      q.c = (uint64_t)q.lower * q.k / q.upper;
      biregular(q.lower, q.upper, q.k, q.c, q.up, q.down, g);
    }
    for (auto *v : {&dDown, &dIn, &dUp, &deg, &hDown, &hIn, &hUp, &hit}) v->assign(m, 0);
    for (int j = 0; j < m; j++) {
      dIn[j] = (double)isize[j] * ideg[j];
      if (j) dDown[j] = join[j - 1].all ? n[j - 1] : (double)join[j - 1].gsize * join[j - 1].c;
      if (j + 1 < m) dUp[j] = join[j].all ? n[j + 1] : (double)join[j].hsize * join[j].k;
      deg[j] = dDown[j] + dIn[j] + dUp[j];
    }
    maxHit = 0;
    for (int j = 0; j < m; j++) {
      hIn[j] = dIn[j] / deg[j];
      if (j) hDown[j] = dDown[j] / deg[j - 1];
      if (j + 1 < m) hUp[j] = dUp[j] / deg[j + 1];
      hit[j] = hDown[j] + hIn[j] + hUp[j];
      maxHit = max(maxHit, hit[j]);
    }
    layer.resize(N);
    for (int j = 0; j < m; j++) fill(layer.begin() + first[j], layer.begin() + first[j + 1], (uint8_t)j);
  }
  // A uniformly random neighbour of x in the layer below, in the same layer, in the layer above.  The groups for the join below and for the
  // edges inside are blocks of consecutive vertices; those for the join above are the residue classes modulo the number of groups.
  uint32_t below(uint32_t x, int j, Rng &g) const {
    const Join &q = join[j - 1];
    if (q.all) return first[j - 1] + g.below(n[j - 1]);
    uint32_t h = q.down[(size_t)((x - first[j]) / q.hsize) * q.c + g.below(q.c)];
    return first[j - 1] + h + q.lower * g.below(q.gsize);
  }
  uint32_t same(uint32_t x, int j, Rng &g) const {
    uint32_t h = inside[j][(size_t)((x - first[j]) / isize[j]) * ideg[j] + g.below(ideg[j])];
    return first[j] + h * isize[j] + g.below(isize[j]);
  }
  uint32_t above(uint32_t x, int j, Rng &g) const {
    const Join &q = join[j];
    if (q.all) return first[j + 1] + g.below(n[j + 1]);
    uint32_t h = q.up[(size_t)((x - first[j]) % q.lower) * q.k + g.below(q.k)];
    return first[j + 1] + h * q.hsize + g.below(q.hsize);
  }
  uint32_t pick(uint32_t x, int j, double u, double down, double in, Rng &g) const {
    if (u < down) return below(x, j, g);
    if (u < down + in) return same(x, j, g);
    return j + 1 < m ? above(x, j, g) : (dIn[j] > 0 ? same(x, j, g) : below(x, j, g));   // (the last case only catches rounding)
  }
  uint32_t child(uint32_t x, Rng &g) const { int j = layer[x]; return pick(x, j, g.unit() * deg[j], dDown[j], dIn[j], g); }      // uniform
  uint32_t source(uint32_t x, Rng &g) const { int j = layer[x]; return pick(x, j, g.unit() * hit[j], hDown[j], hIn[j], g); }     // weight 1/deg
};

struct Process {
  const Graph &G;
  double r;
  Rng &g;
  vector<uint8_t> mutant;
  vector<uint32_t> list, place;       // the individuals of the followed type, and the place of each of them in the list
  uint32_t count = 0;
  vector<double> value;               // the weight of a vertex, by layer
  double weight = 0;                  // the total weight of the individuals in the list
  bool followMutants = true;
  Process(const Graph &G_, double r_, Rng &g_) : G(G_), r(r_), g(g_), mutant(G_.N, 0), list(G_.N), place(G_.N), value(G_.m) {
    double least = *min_element(G.deg.begin(), G.deg.end());
    for (int j = 0; j < G.m; j++) value[j] = least / G.deg[j];
  }
  void clear() { count = 0; weight = 0; }
  void add(uint32_t x) { place[x] = count; list[count++] = x; weight += value[G.layer[x]]; }
  void remove(uint32_t x) { uint32_t y = list[--count]; list[place[x]] = y; place[y] = place[x]; weight -= value[G.layer[x]]; }
  void follow(bool mutants) {
    followMutants = mutants;
    clear();
    for (uint32_t x = 0; x < G.N; x++) if ((bool)mutant[x] == mutants) add(x);
  }
  uint32_t mutants() const { return followMutants ? count : G.N - count; }
  // One event.  Returns the mean number of steps of the process up to it.
  double event() {
    double steps = G.N + (r - 1) * mutants();
    uint32_t x = list[g.below(count)];
    double birth = followMutants ? r : 1, hitting = (followMutants ? 1 : r) * G.maxHit;      // rates for each individual in the list
    steps /= count * (birth + hitting);
    double u = g.unit() * (birth + hitting);
    if (u < birth) {
      uint32_t y = G.child(x, g);
      if ((bool)mutant[y] != followMutants) { mutant[y] = followMutants; add(y); }
    } else if ((u - birth) / hitting * G.maxHit < G.hit[G.layer[x]]) {
      uint32_t y = G.source(x, g);
      if ((bool)mutant[y] != followMutants) { mutant[x] = !followMutants; remove(x); }
    }
    return steps;
  }
};

int main(int argc, char **argv) {
  if (argc != 9) fail("usage: layered_graph_simulation r BLOCKS EARLY LATE M1 M2 GRAPH_SEED SEED < graph.txt");
  double r = atof(argv[1]);
  long blocks = atol(argv[2]), early = atol(argv[3]), late = atol(argv[4]);
  double M1 = atof(argv[5]);
  uint32_t M2 = atol(argv[6]);
  Rng graphRng(atol(argv[7])), rng(1000003ULL * atol(argv[8]) + 17);
  Graph G;
  G.read(graphRng);
  const double N = G.N;
  if (!(r >= 1) || blocks < 2 || early < 1 || late < 1 || !(M1 > 0) || M2 < 1 || 4.0 * M2 > N) fail("arguments");
  printf("r = %g, N = %u, graph seed %s, seed %s, %ld blocks, %ld first and %ld last parts in each, M1 = %g, M2 = %u\n", r, G.N, argv[7], argv[8], blocks, early, late, M1, M2);
  for (int j = 0; j < G.m; j++)
    printf("  layer %d: %u vertices of degree %.0f = %.0f + %.0f + %.0f (below, same, above)\n", j, G.n[j], G.deg[j], G.dDown[j], G.dIn[j], G.dUp[j]);
  Process P(G, r, rng);
  vector<double> con, lost, tries;            // for every block: estimate of T_con/N, steps/N of the runs that died out, number of starts
  double sA = 0, sAA = 0, nA = 0, sB = 0, sBB = 0, nB = 0, sC = 0, sCC = 0, nC = 0;
  vector<long> starts(G.m, 0);
  vector<uint32_t> left;
  for (long b = 0; b < blocks; b++) {
    double A = 0, B = 0, C = 0, dead = 0, started = 0;
    bool fixed = false;
    while (!fixed) {
      A = B = C = 0;
      for (long i = 0; i < early;) {                                   // first parts: from one mutant to weight M1
        uint32_t x0 = rng.below(G.N);
        P.followMutants = true;
        P.clear();
        P.add(x0);
        P.mutant[x0] = 1;
        double t = 0;
        started++;
        while (P.count > 0 && P.weight < M1) t += P.event() / N;
        if (P.count == 0) { dead += t; continue; }
        A += t; sA += t; sAA += t * t; nA++;
        starts[G.layer[x0]]++;
        if (++i < early) { for (uint32_t k = 0; k < P.count; k++) P.mutant[P.list[k]] = 0; }
      }
      while (true) {                                                   // middle part: until M2 residents are left
        if (P.followMutants && P.count > N / 2) P.follow(false);
        else if (!P.followMutants && P.count > 0.6 * N) P.follow(true);
        if (P.count == 0 || (!P.followMutants && P.count <= M2)) break;
        B += P.event() / N;
      }
      sB += B; sBB += B * B; nB++;
      fixed = P.count > 0;
      if (fixed) {                                                     // last parts: until no resident is left
        left.assign(P.list.begin(), P.list.begin() + P.count);
        for (long i = 0; i < late && fixed; i++) {
          if (i) { P.followMutants = false; P.clear(); for (uint32_t x : left) { P.mutant[x] = 0; P.add(x); } }
          double t = 0;
          while (P.mutants() < G.N && P.mutants() > 0) {
            if (!P.followMutants && P.count > 0.6 * N) P.follow(true);
            else if (P.followMutants && P.count > N / 2) P.follow(false);
            t += P.event() / N;
          }
          fixed = P.mutants() > 0;
          C += t; sC += t; sCC += t * t; nC++;
        }
      }
      if (!fixed) {
        if (early > 1 || late > 1) fail("mutants of weight M1 died out");
        dead += A + B + C;
      }
    }
    fill(P.mutant.begin(), P.mutant.end(), 0);
    con.push_back(A / early + B + C / late);
    lost.push_back(dead);
    tries.push_back(started);
  }
  auto sd = [](double s, double ss, double k) { return sqrt(max(0.0, ss / k - s / k * (s / k)) * k / (k - 1)); };
  double nb = blocks, S = 0, SS = 0, L = 0, R = 0;
  for (long b = 0; b < blocks; b++) { S += con[b]; SS += con[b] * con[b]; L += lost[b]; R += tries[b]; }
  double tcon = S / nb, se = sd(S, SS, nb) / sqrt(nb), rho = nb * early / R, tunc = L / R + rho * tcon, var = 0;
  for (long b = 0; b < blocks; b++) {                  // jackknife over the blocks for T_unc
    double r1 = R - tries[b], q = (L - lost[b]) / r1 + (nb - 1) * early / r1 * ((S - con[b]) / (nb - 1));
    var += (q - tunc) * (q - tunc);
  }
  printf("first parts: %.0f, mean %.4f, sd %.4f; middle parts: %.0f, mean %.4f, sd %.4f; last parts: %.0f, mean %.4f, sd %.4f\n", nA, sA / nA, sd(sA, sAA, max(nA, 2.0)), nB,
         sB / nB, sd(sB, sBB, max(nB, 2.0)), nC, sC / nC, sd(sC, sCC, max(nC, 2.0)));
  printf("starts of the runs that reached weight M1, by layer:");
  for (long x : starts) printf(" %ld", x);
  printf("\nfixation probability %.6f from %.0f starts\n", rho, R);
  printf("T_con/N = %.4f +- %.4f\nT_unc/N = %.4f +- %.4f\n", tcon, se, tunc, sqrt(var * (nb - 1) / nb));
}
