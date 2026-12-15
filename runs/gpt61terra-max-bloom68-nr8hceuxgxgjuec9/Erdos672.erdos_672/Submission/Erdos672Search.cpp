// Exhaustive finite-box check for Erdős 672, independently of Lean.
// Usage: g++ -O3 -fopenmp -std=c++17 Erdos672Search.cpp -o search
//        OMP_NUM_THREADS=32 ./search max_n max_d min_k max_k
// Every positive, coprime n<=max_n,d<=max_d is checked for each indicated k.
// For each prefix product the program maintains exact exponents v_p(P).
// If some exponent is 1 it is not a perfect power; otherwise gcd of the
// positive exponents is computed, and gcd>1 is exactly a perfect-power hit.
// This is a finite computation, not a proof outside the selected box.
// Observed: (10000,10000,4,34): 1,884,644,101 checked, 2 no-singleton, 0 hits.
// Observed: (10000,10000,35,1000): 58,727,941,986 checked, 0 no-singleton, 0 hits.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <omp.h>
using namespace std;
int main(int argc,char** argv){
  if(argc!=5){cerr<<"usage: maxn maxd kmin kmax\n"; return 1;}
  int N=atoi(argv[1]),D=atoi(argv[2]),L=atoi(argv[3]),K=atoi(argv[4]);
  int M=N+(K-1)*D;
  vector<int> spf(M+1); for(int i=2;i<=M;i++) if(!spf[i]) { spf[i]=i; if(1LL*i*i<=M)for(int j=i*i;j<=M;j+=i)if(!spf[j])spf[j]=i; }
  uint64_t pairs=0, checked=0, noSingleton=0, hits=0;
  double start=omp_get_wtime();
  #pragma omp parallel reduction(+:pairs,checked,noSingleton,hits)
  {
    vector<int> val(M+1),stamp(M+1),touched; int epoch=0;
    #pragma omp for schedule(dynamic,1)
    for(int d=1;d<=D;d++){
      for(int n=1;n<=N;n++) {
        if(gcd(n,d)!=1) continue;
        pairs++; epoch++; touched.clear(); int singles=0;
        for(int i=0;i<K;i++){
          int x=n+i*d;
          while(x>1) {
            int p=spf[x], e=0; do {x/=p; e++;} while(x>1 && spf[x]==p);
            int prev=0;
            if(stamp[p]!=epoch){ stamp[p]=epoch; val[p]=0; touched.push_back(p); } else prev=val[p];
            if(prev==1) singles--;
            val[p]+=e;
            if(val[p]==1) singles++;
          }
          int k=i+1;
          if(k>=L){
            checked++;
            if(singles==0){
              noSingleton++; int g=0;
              for(int p:touched){g=gcd(g,val[p]); if(g==1)break;}
              if(g>1){
                hits++;
                #pragma omp critical
                {cout<<"HIT n="<<n<<" d="<<d<<" k="<<k<<" gcdexponents="<<g<<"\n"; cout.flush();}
              }
            }
          }
        }
      }
    }
  }
  cout<<"N="<<N<<" D="<<D<<" L="<<L<<" K="<<K<<" pairs="<<pairs<<" checked="<<checked<<" no_singletons="<<noSingleton<<" hits="<<hits<<" elapsed="<<omp_get_wtime()-start<<"\n";
}
