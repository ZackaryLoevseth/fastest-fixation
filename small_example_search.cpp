// small_example_search.cpp
//
// Search for small graphs that beat the complete graph at r = 1 (double precision; the examples found this way are then
// certified with layered_graph_certificate.py).  A graph is built from c classes of vertices; each class is a clique or an
// independent set, and two classes are completely joined or not joined at all.
//
// Build:   g++ -O3 -march=native -o small_example_search small_example_search.cpp
// Usage:   ./small_example_search eval   c pattern n_1 ... n_c               times for given class sizes
//          ./small_example_search search c pattern N which starts seed [n_1 ... n_c]
//                which = 0: conditional time, 1: absorption time.  Local search over the class sizes with N vertices in all.
// pattern: c digits for a layered graph (digit i is 1 if layer i is a clique), or the c(c+1)/2 upper-triangular bits as
// printed by class_patterns.py.  Example:  ./small_example_search eval 5 00001 1 4 7 12 27
//
// The equations for the mean number of steps with m = N, N-1, ..., 2 lineages left are solved level by level by Gauss-Seidel
// sweeps.  T_con = N * sum_m tau_m and T_unc = sum_m m tau_m, where tau_m is the mean time with m lineages.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cmath>
#include <algorithm>
#include <map>
#include <random>
#include <string>
using namespace std;
typedef vector<int> VI;
struct Out{double con,unc;};
static double TOL=1e-12;
static bool okdeg(const VI&n,const vector<VI>&A){int c=n.size();for(int i=0;i<c;i++){int d=0;for(int j=0;j<c;j++)if(A[i][j])d+=n[j]-(i==j);if(d<=0)return false;}return true;}
Out evalg(const VI&n,const vector<VI>&A){
  int c=n.size(),N=0; for(int x:n)N+=x; vector<double> inv(c); for(int i=0;i<c;i++){int d=0;for(int j=0;j<c;j++)if(A[i][j])d+=n[j]-(i==j);inv[i]=1.0/d;}
  // drop the largest class from the index
  int big=max_element(n.begin(),n.end())-n.begin(); VI str(c,0); int tot=1; for(int i=c-1;i>=0;i--) if(i!=big){str[i]=tot;tot*=n[i]+1;}
  vector<double> pC(tot,0.0),pU(tot,0.0),cC(tot,0.0),cU(tot,0.0); VI k(c); vector<int> list; 
  vector<double> dg,bC,bU; vector<int> st,to; vector<double> w; Out o{0,0};
  for(int m=2;m<=N;m++){ list.clear();st.clear();to.clear();w.clear();dg.clear();bC.clear();bU.clear();
    for(int x=0;x<tot;x++){ int y=x,s=0; for(int i=0;i<c;i++) if(i!=big){k[i]=y/str[i];y%=str[i];s+=k[i];} k[big]=m-s; if(k[big]<0||k[big]>n[big]) continue;
      list.push_back(x); st.push_back(to.size()); double R=0,rc=0,ru=0;
      for(int i=0;i<c;i++) if(k[i]>0) for(int j=0;j<c;j++) if(A[i][j]){ double co=k[i]*(double)(k[j]-(i==j))*inv[j]; int base=x-(i!=big?str[i]:0); if(co>0){R+=co;rc+=co*pC[base];ru+=co*pU[base];} if(i!=j){double mv=k[i]*(double)(n[j]-k[j])*inv[j]; if(mv>0){R+=mv;to.push_back(base+(j!=big?str[j]:0));w.push_back(mv);}} }
      dg.push_back(1/R); bC.push_back(rc+1); bU.push_back(ru+m); }
    st.push_back(to.size()); int S=list.size();
    for(int s=0;s<S;s++){cC[list[s]]=pC[list[s]];cU[list[s]]=pU[list[s]];}
    for(int it=0;it<20000;it++){ double e=0; for(int q=0;q<S;q++){ int s=(it&1)?S-1-q:q; double a=bC[s],b=bU[s]; for(int z=st[s];z<st[s+1];z++){a+=w[z]*cC[to[z]];b+=w[z]*cU[to[z]];} a*=dg[s];b*=dg[s]; e=max(e,fabs(a-cC[list[s]])/a); e=max(e,fabs(b-cU[list[s]])/b); cC[list[s]]=a;cU[list[s]]=b; } if(e<TOL)break; }
    swap(pC,cC);swap(pU,cU); if(m==N){o.con=N*pC[list[0]];o.unc=pU[list[0]];} }
  return o; }
double H(int m){double s=0;for(int i=1;i<=m;i++)s+=1.0/i;return s;}
int main(int argc,char**argv){
  string mode=argv[1]; int c=atoi(argv[2]);
  // pattern: loops string of length c -> path of layers 0-1-...-c-1 (layer i is a clique iff loops[i]=1); or full upper-triangular bits
  string p=argv[3]; vector<VI>A(c,VI(c,0)); if((int)p.size()==c){for(int i=0;i<c;i++){A[i][i]=p[i]-'0';if(i+1<c)A[i][i+1]=A[i+1][i]=1;}} else {int b=0;for(int i=0;i<c;i++)for(int j=i;j<c;j++,b++)A[i][j]=A[j][i]=p[b]-'0';}
  if(mode=="eval"){ TOL=1e-14; VI n; for(int i=0;i<c;i++)n.push_back(atoi(argv[4+i])); Out o=evalg(n,A); int N=0;for(int x:n)N+=x; printf("N %d con %.8f (%.8f) unc %.8f (%.8f)\n",N,o.con,o.con/((N-1.0)*(N-1)),o.unc,o.unc/((N-1)*H(N-1))); return 0; }
  int N=atoi(argv[4]),which=atoi(argv[5]),starts=atoi(argv[6]); mt19937 rng(atoi(argv[7])); map<VI,double> memo; double K=which==0?(N-1.0)*(N-1):(N-1)*H(N-1); TOL=1e-9;
  auto f=[&](const VI&n){ for(int x:n) if(x<1) return 1e9; if(!okdeg(n,A)) return 1e9; auto it=memo.find(n); if(it!=memo.end())return it->second; Out o=evalg(n,A); double v=(which==0?o.con:o.unc)/K; memo[n]=v; return v; };
  double gb=1e9; VI gn; for(int s=0;s<starts;s++){ VI n(c); if(s==0&&argc>8){for(int i=0;i<c;i++)n[i]=atoi(argv[8+i]);int t=0;for(int x:n)t+=x; int big=max_element(n.begin(),n.end())-n.begin(); n[big]+=N-t;} else { double rat=1.4+1.2*(rng()/4294967296.0); double t=0; vector<double> g(c); for(int i=0;i<c;i++){g[i]=pow(rat,i)*(0.7+0.6*(rng()/4294967296.0));t+=g[i];} int u=0; for(int i=0;i<c;i++){n[i]=max(1,(int)(g[i]/t*N));u+=n[i];} n[max_element(n.begin(),n.end())-n.begin()]+=N-u; }
    double cur=f(n); int step=max(1,N/20); while(step>=1){ bool imp=false; VI best=n; double bv=cur; for(int i=0;i<c;i++)for(int j=0;j<c;j++)if(i!=j&&n[i]>step){ VI q=n;q[i]-=step;q[j]+=step; double v=f(q); if(v<bv-1e-10){bv=v;best=q;imp=true;} } if(imp){n=best;cur=bv;} else step/=2; }
    if(cur<gb){gb=cur;gn=n;} }
  printf("%s N %d %s best ratio %.7f sizes",argv[3],N,which?"unc":"con",gb); for(int x:gn)printf(" %d",x); printf("  (evals %zu)\n",memo.size());
}
