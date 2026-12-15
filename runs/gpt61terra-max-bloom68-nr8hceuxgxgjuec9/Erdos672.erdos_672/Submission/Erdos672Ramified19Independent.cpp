// Independent F_19-ramified sieve for ell=19, k=35..37: actual multiplicative
// classes in (Z/361Z)^*, different row split, base-19 keys, direct checks of
// every stripped unit equation including indices congruent to the anchor.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
#ifndef TEST_K
#define TEST_K 35
#endif
static_assert(TEST_K>=35&&TEST_K<=37,"supported k=35,36,37");
constexpr int K=TEST_K,L=19,N=11,NP=K-19,NL=NP/2,P[N]={2,3,5,7,11,13,17,19,23,29,31};
constexpr int A[5]={0,1,4,6,10},B[5]={2,3,5,8,9};
using Row=array<uint8_t,K>;
int mod(int x){x%=L;return x<0?x+L:x;}
int mpow(int a,int e,int q){int z=1;while(e){if(e&1)z=z*a%q;a=a*a%q;e>>=1;}return z;}
int vp(int x,int p){x=abs(x);assert(x);int n=0;while(x%p==0){x/=p;n++;}return n;}
Row row(int p,int j){Row r{};int s=0;for(int64_t m=p;m<K;m*=p)s+=j/m+(K-1-j)/m;r[j]=(L-s%L)%L;for(int i=0;i<K;i++)if(i!=j)r[i]=vp(i-j,p)%L;return r;}
int theta(int u){u=(u%361+361)%361;assert(u%19);return mpow(u,18,361);}
int inv[361];
struct Opt{Row r;uint64_t mask;int label;array<uint16_t,NP>rat;};vector<Opt>opts[N];
struct Combo{array<uint16_t,NP>v;uint32_t code;};
vector<Combo> gen(const int ids[5]){
 size_t n=1;for(int j=0;j<5;j++)n*=opts[ids[j]].size();vector<Combo>out;out.reserve(n);
 array<uint16_t,NP> one;one.fill(1);
 auto rec=[&](auto&&self,int j,array<uint16_t,NP>v,uint32_t code)->void{
  if(j==5){out.push_back({v,code});return;}
  for(int s=0;s<(int)opts[ids[j]].size();s++){
   auto w=v;for(int i=0;i<NP;i++)w[i]=w[i]*opts[ids[j]][s].rat[i]%361;
   self(self,j+1,w,code|(uint32_t(s)<<(6*j)));
  }
 };rec(rec,0,one,0);assert(out.size()==n);return out;
}
void decode(array<int,N>&c,const int*ids,uint32_t code){for(int j=0;j<5;j++)c[ids[j]]=(code>>(6*j))&63;}
string key(const array<int,N>&c){string s;for(int p=0;p<N;p++){if(p)s+=",";s+=to_string(P[p])+":"+to_string(opts[p][c[p]].label);}return s;}
uint64_t mask(const array<int,N>&c){uint64_t v=(1ULL<<K)-1;for(int p=0;p<N;p++)v&=opts[p][c[p]].mask;return v;}
array<array<uint16_t,NP>,20>tar;
uint64_t bucket(const array<uint16_t,NP>&v,int a,int b,const array<uint16_t,NP>*target=nullptr){
 uint64_t code=0;
 for(int i=a;i<b;i++){
  int x=target?(*target)[i]*inv[v[i]]%361:v[i];assert(x%19==1);code=code*19+(x-1)/19;
 }return code;
}
long long partial=0,offroot=0,full=0,mixed=0;set<string>results,rejected;
void inspect(const Combo&a,const Combo&b,int r){
 for(int i=0;i<NP;i++)if(i!=r && a.v[i]*b.v[i]%361!=tar[r][i])return;
 partial++;array<int,N>c{};decode(c,A,a.code);decode(c,B,b.code);
 int x[K];for(int i=0;i<K;i++){
  int z=1;for(int p=0;p<N;p++)if(P[p]!=19)z=z*mpow(P[p],18*opts[p][c[p]].r[i],361)%361;x[i]=z;
 }
 if(r==19){
  int ratio=x[1]*inv[x[0]]%361;assert(ratio%19==1);int u=mod(-(ratio-1)/19);
  for(int i=0;i<K;i++)if(x[i]*inv[x[0]]%361!=theta(1+19*u*i))return;
  offroot++;full++;if(!mask(c))mixed++;results.insert("INF:"+to_string(u)+":"+key(c));return;
 }
 for(int j=r;j<K;j+=19){
  int ref=0;while((ref-j)%19==0)ref++;int v0=x[ref]*inv[theta(ref-j)]%361;bool ok=true;
  for(int i=0;i<K;i++)if((i-j)%19){if(x[i]*inv[theta(i-j)]%361!=v0){ok=false;break;}}
  if(!ok)continue;
  int h=0;while(h<(int)opts[7].size()&&opts[7][h].r!=row(19,j))h++;assert(h<(int)opts[7].size());c[7]=h;offroot++;
  for(int i=0;i<K;i++)if(i!=j){
   int d=i-j,n=vp(d,19);for(int z=0;z<n;z++)d/=19;assert(opts[7][c[7]].r[i]==n);
   if(x[i]*inv[theta(d)]%361!=v0){ok=false;break;}
  }
  string rec="FIN:"+to_string(j)+":"+key(c);
  if(ok){full++;if(!mask(c))mixed++;results.insert(rec);}else rejected.insert(rec);
  c[7]=0;
 }
}
int main(int argc,char**){
 for(int i=1;i<361;i++)if(i%19)inv[i]=mpow(i,341,361);
 for(int r=0;r<20;r++)for(int i=0;i<NP;i++){
  if(r==19||r==i)tar[r][i]=1;
  else {int v=mpow(mod(i-r),17,19);tar[r][i]=(1+19*mod(-v))%361;}
 }
 uint64_t all=(1ULL<<K)-1;
 for(int p=0;p<N;p++){
  vector<pair<Row,int>>ds{{Row{},-1}};for(int j=0;j<K;j++){auto r=row(P[p],j);if(none_of(ds.begin(),ds.end(),[&](auto&x){return x.first==r;}))ds.push_back({r,j});}
  for(auto [r,label]:ds){Opt o{};o.r=r;o.label=label;o.mask=r==Row{}?all:0;
   for(int j=0;j<K;j++)if(r==row(P[p],j))o.mask|=1ULL<<j;
   for(int i=0;i<NP;i++)o.rat[i]=P[p]==19?1:mpow(P[p],18*mod(int(r[i+19])-int(r[i])),361);
   opts[p].push_back(o);
  }cerr<<P[p]<<":"<<opts[p].size()<<" ";
 }cerr<<"\n";
 for(int j=0;j<K;j++){auto r=row(19,j);assert(r[j]==18 || r[j]==0);for(int i=0;i<K;i++)if(i!=j)assert(r[i]<=1);}
 auto left=gen(A),right=gen(B);cerr<<"left="<<left.size()<<" right="<<right.size()<<"\n";
 unordered_multimap<uint64_t,uint32_t>lo,hi;lo.reserve(left.size()*2);hi.reserve(left.size()*2);
 for(uint32_t i=0;i<left.size();i++){lo.emplace(bucket(left[i].v,0,NL),i);hi.emplace(bucket(left[i].v,NL,NP),i);}
 cerr<<"tables built\n";
 for(size_t n=0;n<right.size();n++){
  auto &b=right[n];for(int r=0;r<20;r++){
   if(r<NL){auto range=hi.equal_range(bucket(b.v,NL,NP,&tar[r]));for(auto it=range.first;it!=range.second;it++)inspect(left[it->second],b,r);}
   else{auto range=lo.equal_range(bucket(b.v,0,NL,&tar[r]));for(auto it=range.first;it!=range.second;it++)inspect(left[it->second],b,r);}
  }
  if((n+1)%1000000==0)cerr<<"right="<<n+1<<" partial="<<partial<<" full="<<full<<"\n";
 }
 if(argc>1){for(auto&s:results)cout<<"RESULT "<<s<<"\n";for(auto&s:rejected)cout<<"REJECT "<<s<<"\n";}
 cout<<"k="<<K<<" ell=19 independent left="<<left.size()<<" right="<<right.size()<<" partial="<<partial<<" offroot="<<offroot<<" full="<<full<<" unique="<<results.size()<<" mixed="<<mixed<<"\n";
 set<string>expected;array<int,N>c{};expected.insert("INF:0:"+key(c));
 for(int j=0;j<K;j++){
  for(int p=0;p<N;p++){auto r=row(P[p],j);int h=0;while(h<(int)opts[p].size()&&opts[p][h].r!=r)h++;assert(h<(int)opts[p].size());c[p]=h;}
  expected.insert("FIN:"+to_string(j)+":"+key(c));
 }
 assert(expected==results&&mixed==0);
}
