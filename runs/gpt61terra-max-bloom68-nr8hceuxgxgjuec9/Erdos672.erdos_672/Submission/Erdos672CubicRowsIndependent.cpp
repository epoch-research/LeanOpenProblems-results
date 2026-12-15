// Independent first-prime match-list enumerator; different split, base-3
// sampled keys, ordinary scalar F_3 arithmetic, full direct field recheck.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
#ifndef TEST_K
#define TEST_K 35
#endif
static_assert(TEST_K>=35&&TEST_K<=37,"supported k is 35, 36, or 37");
constexpr int K=TEST_K,NP=11,NS=22,Q=37;
constexpr int P[NP]={2,3,5,7,11,13,17,19,23,29,31};
// Q=37 hides primes 11,23,29,31. The split differs from the primary code.
constexpr int LEFT[3]={0,3,5},RIGHT[4]={1,2,6,7};
using Row=array<int,K>;
int vp(int x,int p){x=abs(x);int e=0;assert(x);while(x%p==0){e++;x/=p;}return e;}
Row deep(int p,int j){Row r{};int s=0;for(int i=0;i<K;i++)if(i!=j){r[i]=vp(i-j,p)%3;s+=r[i];}r[j]=(3-s%3)%3;return r;}
int mod(int x){return (x%3+3)%3;}
int powmod(int a,int e,int q){int b=1;while(e){if(e&1)b=b*a%q;a=a*a%q;e>>=1;}return b;}
struct Option{Row r, weighted;int label;};
vector<Option> opt[NP];
struct Combo{Row val{};array<uint8_t,4> sel{};};
vector<Combo> build(const vector<int>&p){
 vector<Combo> v;Combo e{};
 auto rec=[&](auto&& self,int d,Combo a)->void{
  if(d==(int)p.size()){v.push_back(a);return;}
  for(int j=0;j<(int)opt[p[d]].size();j++){
   Combo b=a;b.sel[d]=j;for(int i=0;i<K;i++)b.val[i]=(a.val[i]+opt[p[d]][j].weighted[i])%3;self(self,d+1,b);
  }
 };rec(rec,0,e);return v;
}
struct Target{int tau,zero,ref;Row chars;array<int,NS> pos;};
int main(int argc,char**){
 vector<int> log(Q,-1);int a=1;for(int i=0;i<Q-1;i++){assert(log[a]==-1);log[a]=i%3;a=a*2%Q;}assert(a==1);
 for(int p=0;p<NP;p++){
  vector<pair<Row,int>> rows{{Row{},-1}};
  for(int j=0;j<K;j++){auto r=deep(P[p],j);if(none_of(rows.begin(),rows.end(),[&](auto&x){return x.first==r;}))rows.push_back({r,j});}
  for(auto [r,j]:rows){Option x{r,{},j};for(int i=0;i<K;i++)x.weighted[i]=log[P[p]]*r[i]%3;opt[p].push_back(x);}
 }
 for(int p:{4,8,9,10})assert(log[P[p]]==0);
 vector<Target> T;
 for(int tau=0;tau<=Q;tau++){
  Target t{};t.tau=tau;t.zero=-1;
  if(tau<Q)for(int i=0;i<K;i++)if((tau+i)%Q==0)t.zero=i;
  t.ref=t.zero==0?1:0;
  for(int i=0;i<K;i++)if(i!=t.zero)t.chars[i]=tau==Q?0:log[(tau+i)%Q];
  int r=0;for(int i=K-1;i>=0&&r<NS;i--)if(i!=t.zero&&i!=t.ref)t.pos[r++]=i;assert(r==NS);T.push_back(t);
 }
 auto L=build(vector<int>(LEFT,LEFT+3)),R=build(vector<int>(RIGHT,RIGHT+4));
 vector<string> records;
 #pragma omp parallel for schedule(dynamic)
 for(int ti=0;ti<(int)T.size();ti++){
  auto&t=T[ti];unordered_multimap<uint64_t,int> map;map.reserve(2*L.size());
  for(int u=0;u<(int)L.size();u++){
   uint64_t x=0;for(int i:t.pos)x=3*x+mod(L[u].val[i]-L[u].val[t.ref]);map.emplace(x,u);
  }
  vector<string> got;
  for(auto &b:R){
   uint64_t x=0;for(int i:t.pos)x=3*x+mod(t.chars[i]-t.chars[t.ref]-b.val[i]+b.val[t.ref]);
   auto range=map.equal_range(x);
   for(auto h=range.first;h!=range.second;h++){
    auto &c=L[h->second];bool ok=true;
    for(int i=0;i<K;i++)if(i!=t.zero&&mod(c.val[i]+b.val[i]-c.val[t.ref]-b.val[t.ref]-t.chars[i]+t.chars[t.ref])){ok=false;break;}
    if(!ok)continue;
    array<int,NP> sel{};for(int j=0;j<3;j++)sel[LEFT[j]]=c.sel[j];for(int j=0;j<4;j++)sel[RIGHT[j]]=b.sel[j];
    // Independently recheck all nonzero coordinates as elements of F_37.
    int v[K];for(int i=0;i<K;i++){v[i]=1;for(int p=0;p<NP;p++)if(log[P[p]])v[i]=v[i]*powmod(powmod(P[p],12,Q),opt[p][sel[p]].r[i],Q)%Q;}
    int cref=t.tau==Q?1:powmod((t.tau+t.ref)%Q,12,Q);
    for(int i=0;i<K;i++)if(i!=t.zero){int ci=t.tau==Q?1:powmod((t.tau+i)%Q,12,Q);assert(v[i]*cref%Q==v[t.ref]*ci%Q);}
    string record="ROW tau="+to_string(t.tau);for(int p=0;p<NP;p++)if(log[P[p]])record+=" "+to_string(P[p])+":"+to_string(opt[p][sel[p]].label);got.push_back(record);
   }
  }
  #pragma omp critical
  records.insert(records.end(),got.begin(),got.end());
 }
 sort(records.begin(),records.end());assert(adjacent_find(records.begin(),records.end())==records.end());
 if(argc>1)for(auto&s:records)cout<<s<<'\n';
 cout<<"k="<<K<<" independent first37="<<records.size()<<'\n';
}
