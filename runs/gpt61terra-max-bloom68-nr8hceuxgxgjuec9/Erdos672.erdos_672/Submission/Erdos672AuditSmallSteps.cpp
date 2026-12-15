// Independent exact sieve certificate for k=110, 1<=d<=D (default 100).
// Requires only a C++17 compiler. No factorization package is used.
// Large D requires about (1600*D^2)*4 bytes of RAM.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
static bool isprime(int x){
    if(x<2)return false;
    for(int j=2;j*j<=x;j++)if(x%j==0)return false;
    return true;
}
int main(int argc,char**argv){
    int D=argc>1 ? atoi(argv[1]) : 100;
    if(D<1 || D>500){cerr<<"choose 1<=D<=500\n";return 2;}
    const uint32_t N=1600ULL*D*D+81ULL*D;
    vector<int> primes;
    for(int p=2;p<110;p++)if(isprime(p))primes.push_back(p);
    if(primes.size()!=29)return 2;
    vector<uint32_t> row(N+1,0);
    // Flip bit(p) once for every power p^e dividing x: row[x] records
    // v_p(x) mod 2 independently for each p<110.
    for(size_t b=0;b<primes.size();b++){
        uint64_t pp=primes[b], bit=uint64_t(1)<<b;
        while(pp<=N){
            for(uint64_t x=pp;x<=N;x+=pp)row[x]^=bit;
            if(pp>N/(uint64_t)primes[b])break;
            pp*=primes[b];
        }
    }
    // Independent direct valuation tests of the sieve and of the sliding
    // recurrence F(n+d)=F(n)*(n+110d)/n in small examples.
    for(int d=1;d<=10 && d<=D;d++)for(int n=1;n<=40;n++){
        uint32_t direct=0, sliding=0;
        for(int i=0;i<110;i++){
            uint32_t x=n+i*d;
            sliding ^= row[x];
            for(size_t b=0;b<primes.size();b++){
                uint32_t t=x; int v=0;
                while(t%primes[b]==0){t/=primes[b];v^=1;}
                if(v)direct ^= uint32_t(1)<<b;
            }
        }
        if(direct!=sliding){cerr<<"parity test failed\n";return 1;}
        uint32_t next=0;
        for(int i=0;i<110;i++)next ^= row[n+(i+1)*d];
        if(next!=(sliding^row[n]^row[n+110*d]))return 1;
    }
    uint64_t tested=0;
    for(int d=1;d<=D;d++){
        // Proven: 4(n+29d)<6400d^2, hence n<=1600d^2-29d-1.
        uint32_t limit=1600ULL*d*d-29ULL*d-1;
        for(int r=1;r<=d;r++){
            if(gcd(r,d)!=1 || (uint32_t)r>limit)continue;
            uint32_t state=0;
            for(int i=0;i<110;i++)state ^= row[r+i*d];
            for(uint32_t n=r;n<=limit;n+=d){
                tested++;
                if(!state){cerr<<"UNRESOLVED small-prime pattern n="<<n<<" d="<<d<<"\n";return 1;}
                if(n+(uint32_t)d<=limit)state ^= row[n]^row[n+110*d];
            }
        }
        if(d%50==0 || d==D)cerr<<"d="<<d<<" tested="<<tested<<"\n";
    }
    vector<uint64_t> phi(D+1);
    for(int j=0;j<=D;j++)phi[j]=j;
    for(int p=2;p<=D;p++)if(phi[p]==(uint64_t)p)
        for(int j=p;j<=D;j+=p)phi[j]-=phi[j]/p;
    uint64_t independent=0;
    for(int d=1;d<=D;d++)independent+=(1600ULL*d-29)*phi[d];
    independent--; // n=1571 is omitted when d=1
    if(tested!=independent){cerr<<"count mismatch\n";return 1;}
    cout<<"k=110: all "<<tested<<" primitive pairs with d<="<<D
        <<" in the proven height region have a prime p<110 with odd valuation.\n";
}
