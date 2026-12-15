#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
// p = 2^31-1 (prime). Atomic byte counters, two parallel multiplication passes.
constexpr uint64_t P=(1ull<<31)-1;
inline uint32_t mul(uint32_t a,uint32_t b) { uint64_t c=(uint64_t)a*b; c=(c&P)+(c>>31); if(c>=P)c-=P; return c; }
int main(int argc,char**argv){
 int nb=argc>1?atoi(argv[1]):384;
 const uint64_t q=P-1;
 vector<uint32_t> part(nb),start(nb);
 double t=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic)
 for(int b=0;b<nb;b++) {uint64_t lo=q*b/nb,hi=q*(b+1)/nb;uint32_t r=1;for(uint64_t i=lo+1;i<=hi;i++)r=mul(r,i);part[b]=r;}
 uint32_t x=1;for(int b=0;b<nb;b++){start[b]=x;x=mul(x,part[b]);}
 fprintf(stderr,"p=%llu q!modp=%u, first pass %.2fs, threads %d\n",(unsigned long long)P,x,omp_get_wtime()-t,omp_get_max_threads());fflush(stderr);
 if(x!=P-1) return 4;
 unsigned char* C=(unsigned char*)calloc(P,1);if(!C){perror("calloc");return 3;}
 double u=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic)
 for(int b=0;b<nb;b++) {uint64_t lo=q*b/nb,hi=q*(b+1)/nb;uint32_t r=start[b];for(uint64_t i=lo+1;i<=hi;i++){r=mul(r,i);__atomic_fetch_add(C+r,(unsigned char)1,__ATOMIC_RELAXED);}}
 fprintf(stderr,"histogram fill %.2fs\n",omp_get_wtime()-u);fflush(stderr);
 unsigned long long freq[256]={0};
 #pragma omp parallel
 {unsigned long long local[256]={0};
 #pragma omp for schedule(static)
  for(uint64_t i=1;i<P;i++) local[C[i]]++;
 #pragma omp critical
  for(int k=0;k<256;k++)freq[k]+=local[k];
 }
 uint64_t support=q-freq[0], n=0; __int128 c2=0,c3=0;
 for(int k=0;k<256;k++){n+=k*freq[k];c2+=(__int128)k*(k-1)/2*freq[k];c3+=(__int128)k*(k-1)*(k-2)/6*freq[k];}
 printf("p=%llu support=%llu ratio=%.12Lf C2=%llu C2/p=%.12Lf C3=%llu C3/p=%.12Lf count=%llu elapsed=%.2fs\n",(unsigned long long)P,(unsigned long long)support,(long double)support/P,(unsigned long long)c2,(long double)c2/P,(unsigned long long)c3,(long double)c3/P,(unsigned long long)n,omp_get_wtime()-t);
 for(int k=0;k<20;k++)printf("r=%d count=%llu fraction=%.12Lf\n",k,freq[k],(long double)freq[k]/q);
 free(C);
}
