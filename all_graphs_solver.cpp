// all_graphs_solver.cpp
//
// Fixation times of the Birth-death Moran process on EVERY graph of a list, for any r, in double precision.
//
// Build:   g++ -O3 -march=native -o all_graphs_solver all_graphs_solver.cpp
// Usage:   geng -cq 8 | ./all_graphs_solver 1 1.01 1.1 1.5 2 5      (geng is part of nauty; graphs arrive in graph6 format)
//
// All 2^N sets of mutants are states.  The linear equations for P(fixation), E[T] and E[T; fixation] are solved by block
// elimination over the number of mutants (no pivoting is needed: the matrices are M-matrices).  Every step counts.
// For each r the program prints the number of graphs, the times of K_N, how many graphs beat K_N in the absorption time (unc),
// in E[T; fix]/P(fix) with a uniform start (pooled) and in the mean over the starting vertices of E_v[T | fix] (equal-site),
// and the smallest ratio of a graph other than K_N to K_N, with that graph.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <cmath>
#include <iostream>
#include <array>
using namespace std;
typedef vector<double> V;
static int N; static vector<vector<int>> st; static vector<int> pos;
struct Res{double p,unc,pool,eq;};
static void setupN(int n){ N=n; st.assign(N+1,{}); pos.assign(1<<N,0); for(int x=0;x<(1<<N);x++){int k=__builtin_popcount(x); pos[x]=st[k].size(); st[k].push_back(x);} }
static Res solve(const vector<int>&adj,double r){
  double inv[16]; for(int v=0;v<N;v++) inv[v]=1.0/__builtin_popcount(adj[v]);
  // LU of S_k and P_k = S_k^{-1} Dn_k
  vector<V> LU(N+1),P(N+1),c(N+1);
  vector<vector<vector<pair<int,double>>>> Up(N+1),Dn(N+1); vector<V> dg(N+1),F(N+1);
  for(int k=1;k<N;k++){ int n=st[k].size(); Up[k].resize(n);Dn[k].resize(n);dg[k].assign(n,0);F[k].assign(n,N+(r-1)*k);
    for(int i=0;i<n;i++){int X=st[k][i]; double R=0; for(int v=0;v<N;v++){double q=0; if(X>>v&1){int a=adj[v]&~X&((1<<N)-1); while(a){int u=__builtin_ctz(a);a&=a-1;q+=inv[u];} if(q>0){Dn[k][i].push_back({pos[X^(1<<v)],q});R+=q;}}
        else{int a=adj[v]&X; while(a){int u=__builtin_ctz(a);a&=a-1;q+=inv[u];} q*=r; if(q>0){Up[k][i].push_back({pos[X|(1<<v)],q});R+=q;}}}
      dg[k][i]=R; } }
  for(int k=N-1;k>=1;k--){ int n=st[k].size(),m=st[k-1].size(); V&S=LU[k]; S.assign(n*n,0); for(int i=0;i<n;i++) S[i*n+i]=dg[k][i];
    if(k<N-1){ V&Pn=P[k+1]; for(int i=0;i<n;i++) for(auto&e:Up[k][i]){ double*pr=&Pn[e.first*n]; double*s=&S[i*n]; double w=e.second; for(int j=0;j<n;j++) s[j]-=w*pr[j]; } }
    V&Q=P[k]; Q.assign(n*m,0); for(int i=0;i<n;i++) for(auto&e:Dn[k][i]) Q[i*m+e.first]+=e.second;
    for(int j=0;j<n;j++){ double pv=1/S[j*n+j]; for(int i=j+1;i<n;i++){ double f=S[i*n+j]*pv; if(f==0) continue; S[i*n+j]=f; double*a=&S[i*n],*b=&S[j*n]; for(int l=j+1;l<n;l++) a[l]-=f*b[l]; double*qa=&Q[i*m],*qb=&Q[j*m]; for(int l=0;l<m;l++) qa[l]-=f*qb[l]; } }
    for(int i=n-1;i>=0;i--){ double*qa=&Q[i*m]; for(int j=i+1;j<n;j++){ double f=S[i*n+j]; if(f==0) continue; double*qb=&Q[j*m]; for(int l=0;l<m;l++) qa[l]-=f*qb[l]; } double pv=1/S[i*n+i]; for(int l=0;l<m;l++) qa[l]*=pv; }
  }
  auto lus=[&](int k,V&b){ int n=st[k].size(); V&S=LU[k]; for(int i=0;i<n;i++) for(int j=0;j<i;j++) b[i]-=S[i*n+j]*b[j]; for(int i=n-1;i>=0;i--){ for(int j=i+1;j<n;j++) b[i]-=S[i*n+j]*b[j]; b[i]/=S[i*n+i]; } };
  auto run=[&](double top,const vector<V>&rhs,bool fwd)->vector<V>{ vector<V> cc(N+1); cc[N]=V(1,top);
    for(int k=N-1;k>=1;k--){ int n=st[k].size(); V b=rhs.empty()?V(n,0.0):rhs[k]; for(int i=0;i<n;i++) for(auto&e:Up[k][i]) b[i]+=e.second*cc[k+1][e.first]; lus(k,b); cc[k]=b; }
    if(fwd) for(int k=2;k<N;k++){ int n=st[k].size(),m=st[k-1].size(); for(int i=0;i<n;i++) for(int j=0;j<m;j++) cc[k][i]+=P[k][i*m+j]*cc[k-1][j]; }
    return cc; };
  vector<V> h=run(1.0,{},true); vector<V> b2(N+1); for(int k=1;k<N;k++){ b2[k]=F[k]; for(size_t i=0;i<b2[k].size();i++) b2[k][i]*=h[k][i]; }
  vector<V> t=run(0.0,F,false), s=run(0.0,b2,false);
  Res o{0,0,0,0}; for(int v=0;v<N;v++){ int i=pos[1<<v]; o.p+=h[1][i]/N; o.unc+=t[1][i]/N; o.pool+=s[1][i]/N; o.eq+=s[1][i]/h[1][i]/N; } o.pool/=o.p; return o; }
int main(int argc,char**argv){ vector<double> rs; for(int i=1;i<argc;i++) rs.push_back(atof(argv[i])); string g; int nr=rs.size(); vector<Res> K(nr); vector<long> cnt(nr,0); vector<array<long,3>> wins(nr,{0,0,0}); vector<array<double,3>> best(nr,{9e9,9e9,9e9}); vector<array<string,3>> bg(nr); N=0;
  while(getline(cin,g)){ int n=g[0]-63; if(n!=N){ setupN(n); vector<int> a(n); for(int v=0;v<n;v++) a[v]=((1<<n)-1)&~(1<<v); for(int q=0;q<nr;q++) K[q]=solve(a,rs[q]); }
    vector<int> adj(N,0); int b=0; for(int j=1;j<N;j++) for(int i=0;i<j;i++,b++){ int byte=g[1+b/6]-63; if(byte>>(5-b%6)&1){ adj[i]|=1<<j; adj[j]|=1<<i; } } int e=0; for(int v=0;v<N;v++) e+=__builtin_popcount(adj[v]); bool comp=(e==N*(N-1));
    for(int q=0;q<nr;q++){ if(comp){cnt[q]++;continue;} Res o=solve(adj,rs[q]); double x[3]={o.unc/K[q].unc,o.pool/K[q].pool,o.eq/K[q].eq}; cnt[q]++; for(int c=0;c<3;c++){ if(x[c]<1-1e-10) wins[q][c]++; if(x[c]<best[q][c]){best[q][c]=x[c];bg[q][c]=g;} } } }
  for(int q=0;q<nr;q++) printf("N %d r %.6g graphs %ld | K_N unc %.8g cond %.8g | beat K_N: unc %ld pooled %ld equal-site %ld | best other ratio: unc %.6f %s pooled %.6f %s equal-site %.6f %s\n",N,rs[q],cnt[q],K[q].unc,K[q].pool,wins[q][0],wins[q][1],wins[q][2],best[q][0],bg[q][0].c_str(),best[q][1],bg[q][1].c_str(),best[q][2],bg[q][2].c_str());
}
