// HN_simulation.cpp
//
// Neutral evolution (r = 1) on the graph H_N with vertices 1..N, where x ~ y if |floor(log2 x) - floor(log2 y)| <= 1:
// simulation of the coalescing lineages (one at every vertex) through their numbers in the blocks {2^j, ..., 2^(j+1)-1}.
//
// Build:   g++ -O3 -march=native -o HN_simulation HN_simulation.cpp
// Usage:   ./HN_simulation N runs seed 1        (last argument 0: the same graph without the edges inside the blocks)
//
// Prints N, the number of runs, the mean time C until one lineage is left (N C is the conditional fixation time T_con), its
// standard error, the mean of the integral of the number of lineages up to that time (this is the absorption time T_unc), and
// its standard error.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <cstdint>
using namespace std;
struct Rng{ uint64_t s[4]; static uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
 Rng(uint64_t seed){ uint64_t z=seed; for(int i=0;i<4;i++){ z+=0x9e3779b97f4a7c15ULL; uint64_t t=z; t=(t^(t>>30))*0xbf58476d1ce4e5b9ULL; t=(t^(t>>27))*0x94d049bb133111ebULL; s[i]=t^(t>>31);} }
 uint64_t next(){ uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17; s[2]^=s[0]; s[3]^=s[1]; s[1]^=s[2]; s[0]^=s[3]; s[2]^=t; s[3]=rotl(s[3],45); return r;}
 double u(){ return ((next()>>11)+0.5)*(1.0/9007199254740992.0);} double e(){ return -log(u()); } };
int main(int argc,char**argv){
  long long N=atoll(argv[1]); long long runs=atoll(argv[2]); uint64_t seed=strtoull(argv[3],0,10); int cliq=atoi(argv[4]);
  vector<double> sz; for(long long lo=1; lo<=N; lo*=2){ long long hi=min(N,2*lo-1); sz.push_back((double)(hi-lo+1)); }
  int J=sz.size(); vector<double> d(J),al(J),in(J);
  for(int j=0;j<J;j++){ d[j]=(j?sz[j-1]:0)+(j+1<J?sz[j+1]:0)+(cliq?sz[j]-1:0); }
  for(int j=0;j<J;j++){ al[j]=sz[j]/d[j]; in[j]=cliq?(sz[j]-1)/d[j]:0; }
  Rng R(seed); double sC=0,sC2=0,sU=0,sU2=0;
  vector<double> l(J), out(J);
  for(int j=0;j<J;j++) out[j]=(j?al[j-1]:0)+(j+1<J?al[j+1]:0)+in[j];
  for(long long q=0;q<runs;q++){
    double tot=0; for(int j=0;j<J;j++){ l[j]=sz[j]; tot+=l[j]; }
    double t=0,U=0;
    while(tot>1.5){
      double rate=0; for(int j=0;j<J;j++) rate+=l[j]*out[j];
      double dt=R.e()/rate; t+=dt; U+=tot*dt;
      double x=R.u()*rate; int j=0; for(;j<J-1;j++){ double w=l[j]*out[j]; if(x<w) break; x-=w; }
      if(l[j]<0.5){ // numeric edge
        for(j=0;j<J;j++) if(l[j]>0.5) break; }
      double y=R.u()*out[j]; int k; 
      if(j && y<al[j-1]) k=j-1; else { if(j) y-=al[j-1]; if(j+1<J && y<al[j+1]) k=j+1; else k=j; }
      if(k==j){ if(!cliq){ k=(j+1<J)?j+1:j-1; } }
      if(k==j){ if(R.u()*(sz[j]-1)<l[j]-1){ l[j]-=1; tot-=1; } }
      else { l[j]-=1; if(R.u()*sz[k]<l[k]) tot-=1; else l[k]+=1; }
    }
    sC+=t; sC2+=t*t; sU+=U; sU2+=U*U;
  }
  double mC=sC/runs,mU=sU/runs; printf("%lld %lld %.10g %.3g %.10g %.3g\n",N,runs,mC,sqrt((sC2/runs-mC*mC)/runs),mU,sqrt((sU2/runs-mU*mU)/runs));
}
