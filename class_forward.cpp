// class_forward.cpp
// The Birth-death process on graphs made of classes of vertices.  Every class is a clique or an independent set, and any
// two classes are completely joined or not joined at all.  The process is simulated in the numbers of mutants in the
// classes.  Steps that change nothing are not simulated; their mean number is added, so that the averages are those of the
// full process.
//
// build: g++ -O3 -march=native -std=c++17 -pthread -o class_forward class_forward.cpp
// usage: class_forward eval   r FIXATIONS SEED THREADS c n_1 ... n_c EDGES end
//        class_forward search r N c SECONDS SEED FIXATIONS WHICH EDGES end
//   EDGES: i-j for two joined classes, i-i for a class that is a clique
//   WHICH: 0 for T_con, 1 for T_unc, 2 for T_eq
// A search changes sizes and edges at random and keeps what looks better.  The value it calls best is the lowest of many
// noisy ones.  The graph is then simulated again with ten times as many fixations, and only these values are meaningful.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <cstdint>
#include <vector>
#include <thread>
#include <chrono>
#include <string>
#include <algorithm>
using namespace std;
const int K = 14;
struct Rng {
  uint64_t s[4];
  static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
  Rng(uint64_t seed) {
    uint64_t z = seed;
    for (int i = 0; i < 4; i++) {
      z += 0x9e3779b97f4a7c15ULL;
      uint64_t t = z;
      t = (t ^ (t >> 30)) * 0xbf58476d1ce4e5b9ULL;
      t = (t ^ (t >> 27)) * 0x94d049bb133111ebULL;
      s[i] = t ^ (t >> 31);
    }
  }
  uint64_t next() {
    uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
    s[2] ^= s[0];
    s[3] ^= s[1];
    s[1] ^= s[2];
    s[0] ^= s[3];
    s[2] ^= t;
    s[3] = rotl(s[3], 45);
    return r;
  }
  double u() { return ((next() >> 11) + 0.5) * (1.0 / 9007199254740992.0); }
  int below(int n) { return (int)(u() * n); }
};
struct G {
  int c;
  int n[K];
  unsigned char A[K][K];
};
int total(const G &g) {
  int s = 0;
  for (int i = 0; i < g.c; i++) s += g.n[i];
  return s;
}
bool ok(const G &g) {
  for (int i = 0; i < g.c; i++) {
    if (g.n[i] < 1) return false;
    int d = 0;
    for (int j = 0; j < g.c; j++)
      if (g.A[i][j]) d += g.n[j] - (i == j);
    if (d <= 0) return false;
  }
  int seen = 1, q = 1;
  while (q) {
    int i = __builtin_ctz(q);
    q &= q - 1;
    for (int j = 0; j < g.c; j++)
      if (g.A[i][j] && !(seen >> j & 1)) {
        seen |= 1 << j;
        q |= 1 << j;
      }
  }
  return seen == (1 << g.c) - 1;
}
struct R {
  double runs[K], fix[K], f1[K], f2[K], a1[K], a2[K];
  R() { memset(this, 0, sizeof(*this)); }
  void add(const R &o) {
    for (int i = 0; i < K; i++) {
      runs[i] += o.runs[i];
      fix[i] += o.fix[i];
      f1[i] += o.f1[i];
      f2[i] += o.f2[i];
      a1[i] += o.a1[i];
      a2[i] += o.a2[i];
    }
  }
  double F() const {
    double s = 0;
    for (int i = 0; i < K; i++) s += fix[i];
    return s;
  }
  double Rn() const {
    double s = 0;
    for (int i = 0; i < K; i++) s += runs[i];
    return s;
  }
};
void sim(const G &g, double r, double wantfix, Rng &rg, R &o) {
  int c = g.c, N = total(g);
  double inv[K];
  for (int i = 0; i < c; i++) {
    int d = 0;
    for (int j = 0; j < c; j++)
      if (g.A[i][j]) d += g.n[j] - (i == j);
    inv[i] = 1.0 / d;
  }
  int nb[K][K], nn[K];
  for (int i = 0; i < c; i++) {
    nn[i] = 0;
    for (int j = 0; j < c; j++)
      if (g.A[i][j]) nb[i][nn[i]++] = j;
  }
  double b0[K];
  for (int j = 0; j < c; j++) {
    b0[j] = 0;
    for (int i = 0; i < c; i++)
      if (g.A[i][j]) b0[j] += g.n[i] * inv[i];
  }
  double nfix = 0;
  while (nfix < wantfix) {
    int k[K] = {0};
    int x = rg.below(N), s = 0;
    while (x >= g.n[s]) x -= g.n[s++];
    k[s] = 1;
    int M = 1;
    double T = 0;
    double a[K];
    for (int j = 0; j < c; j++) a[j] = g.A[s][j] ? inv[s] : 0; // a[j] = sum over neighbouring classes i of k_i/d_i
    while (M > 0 && M < N) {
      double up[K], dn[K], tot = 0;
      for (int j = 0; j < c; j++) {
        up[j] = r * (g.n[j] - k[j]) * a[j];
        double w = b0[j] - a[j];
        dn[j] = k[j] ? k[j] * (w > 0 ? w : 0) : 0;
        tot += up[j] + dn[j];
      }
      T += (N + (r - 1) * M) / tot;
      double z = rg.u() * tot;
      int j = 0, sg = 0;
      for (j = 0; j < c; j++) {
        if ((z -= up[j]) < 0) {
          sg = 1;
          break;
        }
        if ((z -= dn[j]) < 0) {
          sg = -1;
          break;
        }
      }
      if (!sg) continue;
      k[j] += sg;
      M += sg;
      double e = sg * inv[j];
      for (int q = 0; q < nn[j]; q++) a[nb[j][q]] += e;
      if (M <= 2) {
        for (int q = 0; q < c; q++) {
          a[q] = 0;
          for (int i = 0; i < c; i++)
            if (g.A[i][q]) a[q] += k[i] * inv[i];
        }
      }
    }
    o.runs[s]++;
    o.a1[s] += T;
    o.a2[s] += T * T;
    if (M == N) {
      o.fix[s]++;
      o.f1[s] += T;
      o.f2[s] += T * T;
      nfix++;
    }
  }
}
double KNcon(int N, double r) {
  if (r == 1) return (N - 1.0) * (N - 1.0);
  double s = r - 1, t = 0, q = -expm1(-N * log(r));
  for (int k = 1; k < N; k++) t += (1.0 / k + r / (N - k)) * (-expm1(-k * log(r))) * (-expm1(-(N - k) * log(r))) / q;
  return (N - 1) / s * t;
}
double KNunc(int N, double r) {
  if (r == 1) {
    double h = 0;
    for (int k = 1; k < N; k++) h += 1.0 / k;
    return (N - 1) * h;
  }
  double t = 0, q = -expm1(-N * log(r));
  for (int k = 1; k < N; k++) {
    double v = (1 + r) / r * (-expm1(-(N - k) * log(r))) / q;
    t += v * (N - 1) * (N + (r - 1) * k) / ((r + 1) * k * (double)(N - k));
  }
  return t;
}
struct E {
  double con, sc, eq, se, unc, su, rho;
};
E est(const G &g, const R &o) {
  int N = total(g);
  double F = o.F(), Rn = o.Rn(), f1 = 0, f2 = 0, a1 = 0, a2 = 0, eq = 0, v = 0;
  for (int i = 0; i < g.c; i++) {
    f1 += o.f1[i];
    f2 += o.f2[i];
    a1 += o.a1[i];
    a2 += o.a2[i];
    if (o.fix[i] > 0) {
      double m = o.f1[i] / o.fix[i];
      eq += g.n[i] * m / N;
      v += pow((double)g.n[i] / N, 2) * max(0.0, o.f2[i] / o.fix[i] - m * m) / o.fix[i];
    } else eq = NAN;
  }
  E e;
  e.con = f1 / F;
  e.sc = sqrt(max(0.0, f2 / F - e.con * e.con) / F);
  e.eq = eq;
  e.se = sqrt(v);
  e.unc = a1 / Rn;
  e.su = sqrt((a2 / Rn - e.unc * e.unc) / Rn);
  e.rho = F / Rn;
  return e;
}
void show(const G &g) {
  printf("sizes");
  for (int i = 0; i < g.c; i++) printf(" %d", g.n[i]);
  printf(" edges");
  for (int i = 0; i < g.c; i++)
    for (int j = i; j < g.c; j++)
      if (g.A[i][j]) printf(" %d-%d", i + 1, j + 1);
}
void edges(G &g, int ac, char **av, int p) {
  memset(g.A, 0, sizeof g.A);
  for (; p < ac && strcmp(av[p], "end"); p++) {
    int i, j;
    if (sscanf(av[p], "%d-%d", &i, &j) == 2) { g.A[i - 1][j - 1] = g.A[j - 1][i - 1] = 1; }
  }
}
int main(int ac, char **av) {
  string mode = av[1];
  double r = atof(av[2]);
  if (mode == "eval") {
    double fix = atof(av[3]);
    uint64_t seed = atoll(av[4]);
    int th = atoi(av[5]);
    G g;
    g.c = atoi(av[6]);
    for (int i = 0; i < g.c; i++) g.n[i] = atoi(av[7 + i]);
    edges(g, ac, av, 7 + g.c);
    if (!ok(g)) {
      puts("bad graph");
      return 1;
    }
    vector<R> o(th);
    vector<thread> t;
    for (int i = 0; i < th; i++)
      t.emplace_back([&, i] {
        Rng rg(seed * 1000 + i);
        sim(g, r, fix / th, rg, o[i]);
      });
    for (auto &x : t) x.join();
    R s;
    for (auto &x : o) s.add(x);
    E e = est(g, s);
    int N = total(g);
    double c = KNcon(N, r), u = KNunc(N, r);
    printf("r %.4f N %d fix %.0f | con %.2f/%.2f = %.5f +- %.5f | eq %.5f +- %.5f | unc %.3f/%.3f = %.5f +- %.5f | "
           "rho %.4f | ",
           r, N, s.F(), e.con, c, e.con / c, e.sc / c, e.eq / c, e.se / c, e.unc, u, e.unc / u, e.su / u, e.rho);
    show(g);
    puts("");
    return 0;
  }
  int N = atoi(av[3]);
  G g;
  g.c = atoi(av[4]);
  double secs = atof(av[5]);
  Rng rg(atoll(av[6]) * 7919 + 13);
  double fix = atof(av[7]);
  int which = atoi(av[8]);
  edges(g, ac, av, 9);
  int c = g.c;
  double kn = which ? KNunc(N, r) : KNcon(N, r);
  auto score = [&](const G &h, double f) {
    R o;
    sim(h, r, f, rg, o);
    E e = est(h, o);
    return (which == 0 ? e.con : which == 1 ? e.unc : e.eq) / kn;
  };
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  G best = g;
  double bv = 1e99;
  while (el() < secs * 0.25) {
    G h = g;
    double rat = 1.2 + 2.3 * rg.u(), t = 0;
    vector<double> x(c);
    for (int i = 0; i < c; i++) {
      x[i] = pow(rat, i) * (0.6 + 0.8 * rg.u());
      t += x[i];
    }
    int s = 0;
    for (int i = 0; i < c; i++) {
      h.n[i] = max(1, (int)(x[i] / t * N));
      s += h.n[i];
    }
    int bg = max_element(h.n, h.n + c) - h.n;
    h.n[bg] += N - s;
    if (!ok(h)) continue;
    double v = score(h, fix / 4);
    if (v < bv) {
      bv = v;
      best = h;
    }
  }
  G cur = best;
  double cv = score(cur, fix);
  bv = cv;
  long it = 0;
  while (el() < secs) {
    it++;
    double temp = 0.012 * (1 - el() / secs) + 0.0004;
    G h = cur;
    int mv = rg.below(10);
    if (mv < 9) {
      int i = rg.below(c), j = rg.below(c);
      if (i == j) continue;
      int a = 1 + (int)(rg.u() * rg.u() * 0.4 * h.n[i]);
      if (h.n[i] <= a) continue;
      h.n[i] -= a;
      h.n[j] += a;
    } else {
      int i = rg.below(c), j = rg.below(c);
      if (rg.u() < 0.5) j = i;
      h.A[i][j] ^= 1;
      h.A[j][i] = h.A[i][j];
    }
    if (!ok(h)) continue;
    double v = score(h, fix / 5);
    if (v > cv + 3 * temp + 0.03) continue;
    v = score(h, fix);
    if (v < cv || rg.u() < exp((cv - v) / temp)) {
      cur = h;
      cv = v;
      if (v < bv) {
        bv = v;
        best = h;
      }
    }
  }
  R o;
  sim(best, r, fix * 10, rg, o);
  E e = est(best, o);
  printf("r %.3f N %d it %ld best %.5f re-evaluated con %.5f +- %.5f eq %.5f unc %.5f | ", r, N, it, bv,
         e.con / KNcon(N, r), e.sc / KNcon(N, r), e.eq / KNcon(N, r), e.unc / KNunc(N, r));
  show(best);
  puts("");
}
