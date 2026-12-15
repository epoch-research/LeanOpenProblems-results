// Independent multiplicative implementation of the k=35..37, ell=11
// periodic sieve. Unlike Erdos672Periodic11.cpp this uses actual elements
// of F_23, no discrete-log row arithmetic, a different meet-in-the-middle
// split, and a direct list of eleventh powers mod 121.
// c++ -O3 -std=c++17 -DTEST_K=35 Submission/Erdos672Periodic11Independent.cpp -o /tmp/e672pi
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
#ifndef TEST_K
#define TEST_K 35
#endif
static_assert(TEST_K>=35 && TEST_K<=37,"supported k=35,36,37");
constexpr int K=TEST_K, ell=11, Q=23, N=11;
constexpr int P[N]={2,3,5,7,11,13,17,19,23,29,31};
constexpr int LEFT[5]={0,1,3,7,10}; // 2,3,7,19,31
constexpr int RIGHT[5]={2,4,5,6,9}; // 5,11,13,17,29
using Row=array<uint8_t,K>;
int mpow(int a,int e,int q){int b=1;while(e){if(e&1)b=b*a%q;a=a*a%q;e>>=1;}return b;}
int vp(int x,int p){assert(x);x=abs(x);int v=0;while(x%p==0){x/=p;v++;}return v;}
// Use Legendre's formula for the central coordinate, rather than a sum
// of the off-center entries as in the primary implementation.
Row make_row(int p,int j){
 Row r{};int S=0;for(int64_t m=p;m<=K-1;m*=p)S+=j/m+(K-1-j)/m;
 r[j]=(ell-S%ell)%ell;
 for(int i=0;i<K;i++)if(i!=j)r[i]=vp(i-j,p)%ell;
 return r;
}
struct Choice{Row r;uint64_t mask;int label;array<uint8_t,12> rat;};
vector<Choice> opts[N];
uint8_t exp23[N][11], inv23[23], rootid[23], is11pow[121], inv121[121];
struct Data{array<uint8_t,12> v;uint32_t code;};
vector<Data> generate(const int ix[5]){
 size_t sz=1;for(int j=0;j<5;j++)sz*=opts[ix[j]].size();vector<Data> out;out.reserve(sz);
 array<uint8_t,12> one;one.fill(1);
 auto recur=[&](auto&&self,int level,array<uint8_t,12> v,uint32_t code)->void{
  if(level==5){out.push_back({v,code});return;}
  for(int j=0;j<(int)opts[ix[level]].size();j++){
   auto w=v;for(int t=0;t<12;t++)w[t]=w[t]*opts[ix[level]][j].rat[t]%Q;
   self(self,level+1,w,code|(uint32_t(j)<<(6*level)));
  }
 };recur(recur,0,one,0);assert(out.size()==sz);return out;
}
constexpr int NB=1771561;
uint32_t bucket(const array<uint8_t,12>&v,int off,bool inverse=false){
 uint32_t key=0;for(int i=off;i<off+6;i++)key=11*key+rootid[inverse?inv23[v[i]]:v[i]];
 assert(key<NB);return key;
}
void decode(array<int,N>&choice,const int*ids,uint32_t code){for(int j=0;j<5;j++)choice[ids[j]]=(code>>(6*j))&63;}
uint64_t mask(const array<int,N>&c){uint64_t h=(1ULL<<K)-1;for(int p=0;p<N;p++)h&=opts[p][c[p]].mask;return h;}
string key(const array<int,N>&c){string out;for(int p=0;p<N;p++){if(p)out+=",";out+=to_string(P[p])+":"+to_string(opts[p][c[p]].label);}return out;}
int nbad(const Data&a,const Data&b){int n=0;for(int i=0;i<12;i++)if(a.v[i]*b.v[i]%Q!=1)n++;return n;}
// Direct enumeration of (Z/121Z)^*^11, rather than Fermat-quotient logs.
bool at11(const array<int,N>&c,int j){
 if(j<0)return true;
 assert(opts[4][c[4]].r[j]>=2);
 int base=-1;
 for(int i=0;i<K;i++)if((i-j)%11){
  assert(opts[4][c[4]].r[i]==0);
  int a=1;for(int p=0;p<N;p++)if(P[p]!=11)a=a*mpow(P[p],opts[p][c[p]].r[i],121)%121;
  int u=(i-j+121)%121;int value=a*inv121[u]%121;
  if(base<0)base=value;else if(!is11pow[value*inv121[base]%121])return false;
 }return true;
}
long long pairs=0,first_count=0,ext=0,pass11=0,mixed=0;
set<string> first,final11;
void inspect(const Data&a,const Data&b){
 pairs++;array<int,N>c{};decode(c,LEFT,a.code);decode(c,RIGHT,b.code);
 int u[K];for(int i=0;i<K;i++){
  int x=1;for(int p=0;p<N;p++)if(P[p]!=Q)x=x*exp23[p][opts[p][c[p]].r[i]]%Q;u[i]=x;
 }
 for(int z=0;z<=Q;z++){
  int ref=0;while(z<Q&&ref%Q==z)ref++;
  bool ok=true;for(int i=0;i<K;i++){
   if(z<Q&&i%Q==z)continue;
   int x=z==Q?1:mpow((i-z+Q)%Q,2,Q);
   int y=z==Q?1:mpow((ref-z+Q)%Q,2,Q);
   if(u[i]*y%Q!=u[ref]*x%Q){ok=false;break;}
  }
  if(!ok)continue;
  first_count++;first.insert(to_string(z)+":"+key(c));
  int center=-1,ncenter=0;
  for(int j=0;j<K;j++){
   bool yes=true;for(int p=0;p<N;p++)if(P[p]!=Q&&opts[p][c[p]].r!=make_row(P[p],j)){yes=false;break;}
   if(yes){center=j;ncenter++;}
  }
  if(!ncenter){for(int p=0;p<N;p++)if(P[p]!=Q)assert(opts[p][c[p]].r==Row{});assert(z==Q);}
  else assert(ncenter==1 && center%Q==z);
  for(int ri=0;ri<(int)opts[8].size();ri++){
   bool good=true,zero=true;
   for(int i=0;i<K;i++)if(opts[8][ri].r[i]){zero=false;if(z==Q||i%Q!=z)good=false;}
   if(!good||(!zero&&z==Q)||(zero&&z<Q&&z+Q<K))continue;
   c[8]=ri;ext++;
   if(at11(c,center)){pass11++;if(!mask(c))mixed++;final11.insert(key(c));}
  }
  c[8]=0;
 }
}
int main(int argc,char**){
 for(int x=1;x<Q;x++)inv23[x]=mpow(x,Q-2,Q);
 for(int x=1;x<121;x++)if(x%11){inv121[x]=mpow(x,109,121);is11pow[mpow(x,11,121)]=1;}
 fill(rootid,rootid+Q,255);int r=1;for(int e=0;e<ell;e++){rootid[r]=e;r=r*2%Q;}assert(r==1);
 for(int p=0;p<N;p++)for(int e=0;e<ell;e++)exp23[p][e]=P[p]==Q?1:mpow(P[p]%Q,2*e,Q);
 const uint64_t all=(1ULL<<K)-1;
 for(int p=0;p<N;p++){
  vector<pair<Row,int>> distinct{{Row{},-1}};
  for(int j=0;j<K;j++){auto x=make_row(P[p],j);if(none_of(distinct.begin(),distinct.end(),[&](auto&it){return it.first==x;}))distinct.push_back({x,j});}
  for(auto [rr,label]:distinct){Choice o;o.r=rr;o.label=label;o.mask=rr==Row{}?all:0;
   for(int j=0;j<K;j++)if(make_row(P[p],j)==rr)o.mask|=1ULL<<j;
   for(int i=0;i<12;i++){
    int delta=(int(rr[i])-int(rr[i+Q])+ell)%ell;
    o.rat[i]=exp23[p][delta];
   }opts[p].push_back(o);
  }
  cerr<<P[p]<<":"<<opts[p].size()<<" ";
 }cerr<<"\n";
 auto A=generate(LEFT), B=generate(RIGHT);cerr<<"A="<<A.size()<<" B="<<B.size()<<"\n";
 vector<uint32_t>s0(NB+1),s1(NB+1);
 for(auto &a:A){s0[bucket(a.v,0)+1]++;s1[bucket(a.v,6)+1]++;}
 for(int i=1;i<=NB;i++){s0[i]+=s0[i-1];s1[i]+=s1[i-1];}
 auto t0=s0,t1=s1;vector<uint32_t>o0(A.size()),o1(A.size());
 for(uint32_t i=0;i<A.size();i++){o0[t0[bucket(A[i].v,0)]++]=i;o1[t1[bucket(A[i].v,6)]++]=i;}
 cerr<<"tables built\n";
 for(size_t n=0;n<B.size();n++){
  const auto &b=B[n];int k0=bucket(b.v,0,true),k1=bucket(b.v,6,true);
  for(uint32_t h=s0[k0];h<s0[k0+1];h++){auto &a=A[o0[h]];if(nbad(a,b)<=1)inspect(a,b);}
  for(uint32_t h=s1[k1];h<s1[k1+1];h++){
   auto &a=A[o1[h]];bool equalfirst=true;
   for(int i=0;i<6;i++)if(a.v[i]*b.v[i]%Q!=1){equalfirst=false;break;}
   if(!equalfirst&&nbad(a,b)<=1)inspect(a,b);
  }
  if((n+1)%2000000==0)cerr<<"right="<<n+1<<" periodic="<<pairs<<" first="<<first_count<<"\n";
 }
 if(argc>1){for(auto &s:first)cout<<"FIRST "<<s<<"\n";for(auto&s:final11)cout<<"FINAL11 "<<s<<"\n";}
 cout<<"k="<<K<<" ell=11 independent left="<<A.size()<<" right="<<B.size()<<" periodic="<<pairs<<" first="<<first_count<<" unique_first="<<first.size()<<" extensions="<<ext<<" pass11="<<pass11<<" unique_final="<<final11.size()<<" mixed="<<mixed<<"\n";
 set<string> expectedFirst,expectedFinal;array<int,N>c{};
 expectedFirst.insert(to_string(Q)+":"+key(c));expectedFinal.insert(key(c));
 for(int j=0;j<K;j++){
  for(int p=0;p<N;p++){auto x=make_row(P[p],j);int n=0;while(n<(int)opts[p].size()&&opts[p][n].r!=x)n++;assert(n<(int)opts[p].size());c[p]=n;}
  expectedFinal.insert(key(c));c[8]=0;expectedFirst.insert(to_string(j%Q)+":"+key(c));
 }
 assert(expectedFirst.size()==K+1 && first==expectedFirst);
 assert(expectedFinal.size()==K+1 && final11==expectedFinal && mixed==0);
}
