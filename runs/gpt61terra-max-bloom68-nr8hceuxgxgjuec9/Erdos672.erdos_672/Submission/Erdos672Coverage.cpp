// Independent interval-cover verifier for prime-to-exponent-one witnesses.
// g++ -O3 -fopenmp -std=c++17 Erdos672Coverage.cpp -o coverage
// OMP_NUM_THREADS=32 ./coverage maxn maxd kmin kmax
// For a fixed coprime (n,d), if p^1 || n+i*d and p>i, then p does not divide
// any earlier term and next divides at index i+p. Hence v_p(P_k)=1 throughout
// the integer interval i+1 <= k <= i+p. We greedily cover [kmin,kmax] by
// these intervals, factoring new terms only while the cover can be extended.
// A GAP is the first length not covered; it is not necessarily a power.
// Observed with n,d<=100000,k=4..1000: 6,079,301,507 pairs, exactly
// two first gaps (75,23,k=4) and (676,9071,k=4). With k=5..1000: no gaps.
// Direct factorization shows the two k=4 products have exponent gcd 1.
// This finite-box verification is not a proof for unbounded n,d,k.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <omp.h>
using namespace std;
int main(int argc, char** argv) {
  if(argc != 5) { cerr << "usage: maxn maxd kmin kmax\n"; return 1; }
  int N=atoi(argv[1]), D=atoi(argv[2]), L=atoi(argv[3]), K=atoi(argv[4]);
  int M=N+(K-1)*D;
  vector<int> spf(M+1);
  for(int x=2;x<=M;x++) if(!spf[x]) {
    spf[x]=x;
    if(1LL*x*x<=M) for(int y=x*x;y<=M;y+=x) if(!spf[y]) spf[y]=x;
  }
  uint64_t pairs=0,gaps=0,terms=0;
  double start=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,1) reduction(+:pairs,gaps,terms)
  for(int d=1;d<=D;d++) for(int n=1;n<=N;n++) {
    if(gcd(n,d)!=1) continue;
    ++pairs;
    int frontier=L-1;
    for(int i=0;i<K && i<=frontier && frontier<K;i++) {
      ++terms; int x=n+i*d;
      while(x>1) {
        int p=spf[x], e=0;
        do { x/=p; ++e; } while(x>1 && spf[x]==p);
        if(e==1 && p>i) frontier=max(frontier,i+p);
      }
    }
    if(frontier<K) {
      ++gaps;
      #pragma omp critical
      cout << "GAP n="<<n<<" d="<<d<<" first_k="<<(frontier+1)<<"\n";
    }
  }
  cout<<"N="<<N<<" D="<<D<<" L="<<L<<" K="<<K
      <<" pairs="<<pairs<<" gaps="<<gaps<<" terms_factored="<<terms
      <<" elapsed="<<omp_get_wtime()-start<<"\n";
}
