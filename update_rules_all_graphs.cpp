// update_rules_all_graphs.cpp
//
// Remark 4.2.  Neutral evolution (r = 1) from N distinct types on every connected graph of a list: the mean number of steps until
// one type is left, under Birth-death (Bd) and under death-Birth (dB) updating.  Double precision, N <= 10.
//
// Build:   g++ -O3 -march=native -std=c++17 -o update_rules_all_graphs update_rules_all_graphs.cpp
// Usage:   geng -cq N | ./update_rules_all_graphs           (geng is part of nauty; graphs arrive in graph6 format)
//
// Method.  Lineages: one at every vertex; a lineage at v jumps to each neighbour u at rate 1/d_u (Bd) or 1/d_v (dB); lineages
// that meet merge.  The time is N times the mean time until one lineage is left.  The equations for the mean times from all sets
// of occupied vertices are solved size by size; they are symmetric after multiplication with the product of 1/d_v (Bd) or d_v (dB).
#include <algorithm>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>

int main() {
  std::string line;
  int N = 0;
  std::vector<std::vector<int>> sets;
  std::vector<int> index;
  std::vector<double> T, M;
  long long graphs = 0, slower = 0, equal = 0;
  std::vector<std::pair<double, std::string>> found;
  while (std::getline(std::cin, line)) {
    int n = line[0] - 63;
    if (n != N) {
      if (n > 10) { fprintf(stderr, "N <= 10 only\n"); return 1; }
      N = n;
      sets.assign(N + 1, {}); index.assign(1 << N, 0); T.assign(1 << N, 0.0);
      for (int A = 1; A < (1 << N); A++) { int k = __builtin_popcount(A); index[A] = sets[k].size(); sets[k].push_back(A); }
    }
    int adj[10] = {0}, bit = 0;
    for (int j = 1; j < N; j++) for (int i = 0; i < j; i++, bit++)
      if (((line[1 + bit / 6] - 63) >> (5 - bit % 6)) & 1) { adj[i] |= 1 << j; adj[j] |= 1 << i; }
    double d[10], time[2];
    for (int u = 0; u < N; u++) d[u] = __builtin_popcount(adj[u]);
    for (int rule = 0; rule < 2; rule++) {       // 0: Bd, 1: dB
      for (int A : sets[1]) T[A] = 0;
      for (int k = 2; k <= N; k++) {
        const std::vector<int>& S = sets[k];
        int m = S.size(), c = m + 1;
        M.assign((size_t)m * c, 0.0);
        for (int a = 0; a < m; a++) {
          int A = S[a]; double* row = &M[(size_t)a * c];
          double diag = 0, rhs = 1, mu = 1;
          for (int v = 0; v < N; v++) if (A >> v & 1) mu *= rule == 0 ? 1 / d[v] : d[v] / N;
          for (int v = 0; v < N; v++) if (A >> v & 1)
            for (int u = 0; u < N; u++) if (adj[v] >> u & 1) {
              double q = rule == 0 ? 1 / d[u] : 1 / d[v];
              int A2 = (A & ~(1 << v)) | (1 << u);
              diag += q;
              if (A >> u & 1) rhs += q * T[A2]; else row[index[A2]] -= mu * q;
            }
          row[a] += mu * diag; row[m] = mu * rhs;
        }
        for (int i = 0; i < m; i++) {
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
      }
      time[rule] = N * T[(1 << N) - 1];
    }
    graphs++;
    double q = time[1] / time[0];
    if (q > 1 + 1e-9) { slower++; found.push_back({q, line}); } else if (q > 1 - 1e-9) equal++;
  }
  std::sort(found.rbegin(), found.rend());
  printf("N %d graphs %lld equal_times %lld dB_slower_than_Bd %lld\n", N, graphs, equal, slower);
  for (auto& f : found) printf("   dB/Bd %.9f  %s\n", f.first, f.second.c_str());
}
