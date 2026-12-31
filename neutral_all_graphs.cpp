// neutral_all_graphs.cpp
//
// Neutral evolution (r = 1) on every connected graph with N <= 10 vertices, checked in exact integer arithmetic:
//   (i)  T_con(G,1) > (N-1)^2                        unless G is the complete graph K_N
//   (ii) T_con(G,1) > 2 N (N-1) rho_G'(1)            unless G is the complete graph K_N
//
// Usage:   geng -cq N | ./neutral_all_graphs          (geng is part of nauty; graphs arrive in graph6 format, one size per run)
//
// Method.  Lineages: one at every vertex; a lineage at v jumps to each neighbour u at rate 1/d_u; lineages that meet merge.
// For a set A of occupied vertices let T(A) be the mean time until one lineage is left.  Then T_con(G,1) = N T(V), the mean
// meeting time of the lineages from u and v is m_uv = T({u,v}), and rho_G'(1) = (1/(M N)) sum m_uv/(d_u d_v) over ordered pairs
// of neighbours, M = sum 1/d_v.  The equations for T are solved size by size in double precision; a jump never makes A larger.
//
// Certificate.  The solution is rounded to integers t(A) (multiples of 2^-30).  With L = lcm(1..N-1) the numbers
//   res(A) = sum_{v in A} sum_{u ~ v} (L/d_u) (t(A) - t(A - v + u))        (t = 0 on single vertices)
// are integers, computed exactly.  The matrix of the equations has a nonnegative inverse, so if lo <= res(A) <= hi for all A
// with 2 <= |A| <= k, then  t(A) L/hi <= T(A) <= t(A) L/lo  for these A (both sides in the same unit).
// Moreover T(V) >= T(A) for every A.  So we stop at a size k at which some A already proves (i) and (ii) with room to spare.
//
// The program ends with an error unless both inequalities are proved for every graph that is not complete.
//
// Ranking.  A graph that is not solved completely has both ratios  T_con/(N-1)^2  and  T_con/(2N(N-1) rho_G'(1))  above
// room/100, where room is 200 for N <= 8 and 105 for N = 9, 10.  For the other graphs the program keeps, for each ratio, the
// smallest certified lower bound, a certified upper bound for the same graph, and the second smallest lower bound ("next").
// If the upper bound is below room/100 and below the second lower bound, this graph is the only one with the smallest ratio.
// All printed bounds are rounded outwards.
//
// Overflow.  Every entry of t is at most 2^41 and every res(A) lies between L 2^29 and L 2^31 (both are checked), L <= 2520,
// WM <= N L and SL <= max(t) N (N-1) L^2.  So all 64-bit numbers stay below 2^56 and all products below 2^127.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
typedef long long ll;
typedef __int128 big;

[[noreturn]] static void stop(const char* why) { fprintf(stderr, "stopped: %s\n", why); exit(1); }

// floor(10^9 a/b) for up = false, and an upper bound for 10^9 a/b, at most 2 too large, for up = true  (a, b > 0, a/b < 8)
static ll nano(big a, big b, bool up) {
  while (b >> 90) { a = up ? (a >> 1) + 1 : a >> 1; b = up ? b >> 1 : (b >> 1) + 1; }
  big q = a / b, rest = a % b;
  for (int i = 0; i < 9; i++) { rest *= 10; q = 10 * q + rest / b; rest %= b; }
  return (ll)q + (up ? 1 : 0);
}

struct Least {                          // the smallest and the second smallest lower bound of a ratio (in units of 10^-9)
  ll first = -1, first_upper = -1, second = -1;
  std::string graph = "-";
  void add(ll lower, ll upper, const std::string& g) {
    if (first < 0 || lower < first) { second = first; first = lower; first_upper = upper; graph = g; }
    else if (second < 0 || lower < second) second = lower;
  }
  void print(const char* name) const {
    printf(" %s [%.9f, %.9f] %s next >= %.9f", name, first * 1e-9, first_upper * 1e-9, graph.c_str(), second < 0 ? 0.0 : second * 1e-9);
  }
};

int main() {
  std::string line;
  int N = 0;
  ll L = 1;
  std::vector<std::vector<int>> sets;   // sets[k]: all subsets with k elements, as bit masks
  std::vector<int> index;               // position of a subset in its list
  std::vector<double> T, M;
  std::vector<ll> t;
  ll graphs = 0, complete = 0, failed_i = 0, failed_ii = 0, solved_completely = 0;
  Least least_i, least_ii;             // over the graphs that were solved completely
  while (std::getline(std::cin, line)) {
    int n = line.empty() ? 0 : line[0] - 63;
    if (n < 3 || n > 10) stop("only graphs with 3 to 10 vertices in graph6 format");
    if ((int)line.size() != 1 + (n * (n - 1) / 2 + 5) / 6) stop("a line has the wrong length");
    if (N && n != N) stop("one number of vertices per run");
    if (!N) {
      N = n; L = 1;
      for (int d = 1; d < N; d++) L = std::lcm(L, (ll)d);
      sets.assign(N + 1, {}); index.assign(1 << N, 0); T.assign(1 << N, 0.0); t.assign(1 << N, 0);
      for (int A = 1; A < (1 << N); A++) { int k = __builtin_popcount(A); index[A] = sets[k].size(); sets[k].push_back(A); }
    }
    int adj[10] = {0}, bit = 0;
    for (int j = 1; j < N; j++) for (int i = 0; i < j; i++, bit++)
      if (((line[1 + bit / 6] - 63) >> (5 - bit % 6)) & 1) { adj[i] |= 1 << j; adj[j] |= 1 << i; }
    int reached = 1;                     // the graph has to be connected
    for (int round = 0; round < N; round++) for (int v = 0; v < N; v++) if (reached >> v & 1) reached |= adj[v];
    if (reached != (1 << N) - 1) stop("a graph is not connected");
    ll w[10], WM = 0;                    // w[u] = L/d_u, WM = L * M
    double q[10], tau[10];
    bool is_complete = true;
    for (int u = 0; u < N; u++) { int d = __builtin_popcount(adj[u]); w[u] = L / d; q[u] = 1.0 / d; WM += w[u]; if (d != N - 1) is_complete = false; }
    for (int v = 0; v < N; v++) { tau[v] = 0; for (int u = 0; u < N; u++) if (adj[v] >> u & 1) tau[v] += q[u]; }
    graphs++;
    if (is_complete) { complete++; continue; }

    ll lo = 0, hi = 0;
    big SL = 0;                          // sum of w[u] w[v] t({u,v}) over ordered pairs of neighbours
    bool ok_i = false, ok_ii = false;
    for (int A : sets[1]) { T[A] = 0; t[A] = 0; }
    for (int k = 2; k <= N; k++) {
      const std::vector<int>& S = sets[k];
      int m = S.size(), c = m + 1;
      M.assign((size_t)m * c, 0.0);
      for (int a = 0; a < m; a++) {
        int A = S[a]; double* row = &M[(size_t)a * c];
        double diag = 0, rhs = 1, mu = 1;  // the chain is reversible with weights mu(A) = product of 1/d_v over A
        for (int v = 0; v < N; v++) if (A >> v & 1) mu *= q[v];
        for (int v = 0; v < N; v++) if (A >> v & 1) {
          diag += tau[v];
          for (int u = 0; u < N; u++) if (adj[v] >> u & 1) {
            int A2 = (A & ~(1 << v)) | (1 << u);
            if (A >> u & 1) rhs += q[u] * T[A2]; else row[index[A2]] -= mu * q[u];
          }
        }
        row[a] += mu * diag; row[m] = mu * rhs;
      }
      for (int i = 0; i < m; i++) {       // symmetric elimination (positive definite matrix, only the upper triangle is used)
        double* pi = &M[(size_t)i * c]; double inv = 1 / pi[i];
        for (int r = i + 1; r < m; r++) {
          double* pr = &M[(size_t)r * c]; double f = pi[r] * inv;
          if (f != 0) for (int j = r; j < c; j++) pr[j] -= f * pi[j];
        }
      }
      for (int i = m - 1; i >= 0; i--) {
        double* pi = &M[(size_t)i * c]; double x = pi[m];
        for (int j = i + 1; j < m; j++) x -= pi[j] * T[S[j]];
        T[S[i]] = x / pi[i];
      }
      // ---- exact part ----
      ll tmax = 0;
      for (int A : S) {
        if (!(std::isfinite(T[A]) && T[A] > 0 && T[A] <= 2048)) stop("a numerical solution is out of range");
        t[A] = llround(std::ldexp(T[A], 30)); tmax = std::max(tmax, t[A]);
      }
      for (int A : S) {
        ll res = 0;
        for (int v = 0; v < N; v++) if (A >> v & 1)
          for (int u = 0; u < N; u++) if (adj[v] >> u & 1) res += w[u] * (t[A] - t[(A & ~(1 << v)) | (1 << u)]);
        if (k == 2 && A == S[0]) lo = hi = res;
        lo = std::min(lo, res); hi = std::max(hi, res);
      }
      if (lo < (L << 29) || hi > (L << 31)) stop("a residual is out of range");
      if (k == 2) for (int v = 0; v < N; v++) for (int u = 0; u < N; u++) if (adj[v] >> u & 1) SL += (big)(w[u] * w[v]) * t[(1 << v) | (1 << u)];
      // (i):  N t L/hi > (N-1)^2.   (ii):  N (WM/L) (t L/hi) > 2 (N-1) SL/(L lo).
      big left_i = (big)N * tmax * L, right_i = (big)(N - 1) * (N - 1) * hi;
      big left_ii = (big)N * WM * tmax * L * lo, right_ii = (big)2 * (N - 1) * SL * hi;
      // while k < N ask for some room, so that the graphs that come close are solved completely
      const int room = N <= 8 ? 200 : 105;
      if (k < N) { if (100 * left_i > room * right_i && 100 * left_ii > room * right_ii) { ok_i = ok_ii = true; break; } }
      else {
        solved_completely++;
        ok_i = left_i > right_i; ok_ii = left_ii > right_ii;
        // upper bounds:  T_con <= N t(V) L/lo,  and  rho' >= (sum over pairs) L/hi / (M N)
        big upper_i = (big)(N - 1) * (N - 1) * lo, upper_ii = (big)2 * (N - 1) * SL * lo;
        least_i.add(nano(left_i, right_i, false), nano(left_i, upper_i, true), line);
        least_ii.add(nano(left_ii, right_ii, false), nano((big)N * WM * tmax * L * hi, upper_ii, true), line);
      }
    }
    if (!ok_i) failed_i++;
    if (!ok_ii) failed_ii++;
  }
  printf("N %d graphs %lld complete %lld solved_completely %lld not_proved_i %lld not_proved_ii %lld",
         N, graphs, complete, solved_completely, failed_i, failed_ii);
  if (solved_completely) { least_i.print("least_i"); least_ii.print("least_ii"); }
  printf("\n");
  return failed_i || failed_ii ? 1 : 0;
}
