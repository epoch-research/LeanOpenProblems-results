// Independent cubic-character certificate, k=38,...,50.
// Different visible split, scalar base-3 sampled keys, and a DIFFERENT field
// order (163,61,97). Every sampled hit is rechecked at every coordinate.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
#ifndef TEST_K
#define TEST_K 39
#endif
static_assert(TEST_K>=38&&TEST_K<=50,"supported k=38,...,50");
constexpr int K=TEST_K,NP=(K>=48?15:(K>=44?14:(K>=42?13:12))),NS=22,NQ=3;
constexpr int P[15]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
constexpr int Q[NQ]={163,61,97},G[NQ]={2,2,5};
using Row=array<int,K>;
int vp(int x,int p){x=abs(x);assert(x);int e=0;while(x%p==0){e++;x/=p;}return e;}
Row deep(int p,int j){Row r{};int s=0;for(int i=0;i<K;i++)if(i!=j){r[i]=vp(i-j,p)%3;s+=r[i];}r[j]=(3-s%3)%3;return r;}
int mod(int x){return (x%3+3)%3;}
int powmod(int a,int e,int q){int b=1;while(e){if(e&1)b=b*a%q;a=a*a%q;e>>=1;}return b;}
struct Option{Row r;array<Row,NQ> weighted;int label;};vector<Option> opts[NP];
struct Combo{array<Row,NQ> val{};array<uint8_t,5> sel{};};
vector<Combo> build(const vector<int>&ids){
 assert(ids.size()<=5);vector<Combo> out;Combo e{};
 auto rec=[&](auto&&self,int depth,Combo c)->void{
  if(depth==(int)ids.size()){out.push_back(c);return;}
  if(depth>=5)std::abort();
  for(int j=0;j<(int)opts[ids[depth]].size();j++){
   Combo z=c;z.sel[depth]=j;for(int q=0;q<NQ;q++)for(int i=0;i<K;i++)z.val[q][i]=(c.val[q][i]+opts[ids[depth]][j].weighted[q][i])%3;
   self(self,depth+1,z);
  }
 };rec(rec,0,e);return out;
}
struct Target{int tau,zero,ref;Row chars{};array<int,NS> pos;};
array<vector<Target>,NQ> targets;array<vector<int>,NQ> logs;
uint64_t sample(const Row&r,const Target&t){uint64_t x=0;for(int i:t.pos)x=3*x+mod(r[i]-r[t.ref]);return x;}
uint64_t complement(const Target&t,const Row&a,const Row&b){uint64_t x=0;for(int i:t.pos)x=3*x+mod(t.chars[i]-t.chars[t.ref]-a[i]+a[t.ref]-b[i]+b[t.ref]);return x;}
bool match(const Target&t,const Row&r){for(int i=0;i<K;i++)if(i!=t.zero&&mod(r[i]-r[t.ref]-t.chars[i]+t.chars[t.ref]))return false;return true;}
Row addrow(const Row&a,const Row&b){Row r{};for(int i=0;i<K;i++)r[i]=(a[i]+b[i])%3;return r;}
int direct(const array<int,NP>&choice,const vector<int>&ids,int q,int forced){
 int x[K];for(int i=0;i<K;i++){x[i]=1;for(int p:ids)x[i]=x[i]*powmod(powmod(P[p],(q-1)/3,q),opts[p][choice[p]].r[i],q)%q;}
 int zero=-1;if(forced<q)for(int i=0;i<K;i++)if((forced+i)%q==0)zero=i;int ref=zero==0?1:0;
 int yr=forced==q?1:powmod((forced+ref)%q,(q-1)/3,q);
 for(int i=0;i<K;i++)if(i!=zero){int y=forced==q?1:powmod((forced+i)%q,(q-1)/3,q);if(x[i]*yr%q!=x[ref]*y%q)return 0;}return 1;
}
struct Match{int a,b,t;};
struct Partial{array<int,NP> choice;Row q97;int t1,t2;};
int main(int argc,char**){
 for(int q=0;q<NQ;q++){
  logs[q].assign(Q[q],-1);int a=1;for(int i=0;i<Q[q]-1;i++){assert(logs[q][a]==-1);logs[q][a]=i%3;a=a*G[q]%Q[q];}assert(a==1);
  for(int tau=0;tau<=Q[q];tau++){
   Target t{};t.tau=tau;t.zero=-1;if(tau<Q[q])for(int i=0;i<K;i++)if((tau+i)%Q[q]==0)t.zero=i;t.ref=t.zero==0?1:0;
   for(int i=0;i<K;i++)if(i!=t.zero)t.chars[i]=tau==Q[q]?0:logs[q][(tau+i)%Q[q]];
   int n=0;for(int i=K-1;i>=0&&n<NS;i--)if(i!=t.zero&&i!=t.ref)t.pos[n++]=i;assert(n==NS);targets[q].push_back(t);
  }
 }
 for(int pi=0;pi<NP;pi++){
  vector<pair<Row,int>> rows{{Row{},-1}};
  for(int j=0;j<K;j++){Row r=deep(P[pi],j);if(none_of(rows.begin(),rows.end(),[&](auto&x){return x.first==r;}))rows.push_back({r,j});}
  for(auto [r,j]:rows){Option x{r,{},j};for(int q=0;q<NQ;q++)for(int i=0;i<K;i++)x.weighted[q][i]=logs[q][P[pi]]*r[i]%3;opts[pi].push_back(x);}
 }
 // Visible split differs from the primary enumerator.
 vector<int> left={0,1,3},right={4,7,9};if(K>=42)left.push_back(12);if(K>=44)right.push_back(13);if(K==48){left={1,3,4,12};right={0,7,9,13,14};}
 if(K==49){left={1,4,7,9};right={0,3,12,13,14};}
 if(K==50){left={3,4,7,9};right={0,1,12,13,14};}
 vector<int> visible=left;visible.insert(visible.end(),right.begin(),right.end());sort(visible.begin(),visible.end());
 vector<int> all;for(int i=0;i<NP;i++)all.push_back(i);
 // In the 163-hidden block, 23 and 37 remain invisible at 61; add them last.
 vector<int> activeA={2,5},activeB={6,10};
 for(int p:{2,5,6,8,10,11})assert(logs[0][P[p]]==0);
 for(int p:{2,5,6,10})assert(logs[1][P[p]]!=0);
 for(int p:{8,11})assert(logs[1][P[p]]==0);
 for(int p:visible)assert(logs[0][P[p]]!=0);
 auto L=build(left),R=build(right),A=build(activeA),B=build(activeB);vector<Match> first;
 #pragma omp parallel for schedule(dynamic)
 for(int ti=0;ti<(int)targets[0].size();ti++){
  auto &t=targets[0][ti];unordered_multimap<uint64_t,int> map;map.reserve(2*L.size());
  for(int i=0;i<(int)L.size();i++)map.emplace(sample(L[i].val[0],t),i);
  vector<Match> found;Row zero{};
  for(int j=0;j<(int)R.size();j++){
   auto range=map.equal_range(complement(t,zero,R[j].val[0]));
   for(auto it=range.first;it!=range.second;it++)if(match(t,addrow(L[it->second].val[0],R[j].val[0])))found.push_back({it->second,j,ti});
  }
  #pragma omp critical
  first.insert(first.end(),found.begin(),found.end());
 }
 const int expected[]={53,62,57,50,43,52,79,108,121,124,175,206,209};assert((int)first.size()==expected[K-38]);
 vector<string> records;
 for(auto m:first){
  array<int,NP> choice{};for(int j=0;j<(int)left.size();j++)choice[left[j]]=L[m.a].sel[j];for(int j=0;j<(int)right.size();j++)choice[right[j]]=R[m.b].sel[j];
  int t1=targets[0][m.t].tau;assert(direct(choice,visible,163,t1));string s="ROW tau="+to_string(t1);
  for(int p:visible)s+=" "+to_string(P[p])+":"+to_string(opts[p][choice[p]].label);records.push_back(s);
 }
 // Meet in middle for Q=61, before the Q=97 test, while 23 and 37 are hidden.
 vector<Partial> partial;
 #pragma omp parallel for schedule(dynamic)
 for(int ti=0;ti<(int)targets[1].size();ti++){
  auto &t=targets[1][ti];unordered_multimap<uint64_t,int> map;map.reserve(2*A.size());
  for(int i=0;i<(int)A.size();i++)map.emplace(sample(A[i].val[1],t),i);
  vector<Partial> got;
  for(auto m:first){
   Row base=addrow(L[m.a].val[1],R[m.b].val[1]);
   for(auto &b:B){
    auto range=map.equal_range(complement(t,base,b.val[1]));
    for(auto it=range.first;it!=range.second;it++){
     auto &a=A[it->second];Row field=addrow(addrow(base,a.val[1]),b.val[1]);if(!match(t,field))continue;
     Partial v{};for(int j=0;j<(int)left.size();j++)v.choice[left[j]]=L[m.a].sel[j];for(int j=0;j<(int)right.size();j++)v.choice[right[j]]=R[m.b].sel[j];
     for(int j=0;j<2;j++){v.choice[activeA[j]]=a.sel[j];v.choice[activeB[j]]=b.sel[j];}
     v.q97=addrow(addrow(L[m.a].val[2],R[m.b].val[2]),addrow(a.val[2],b.val[2]));
     v.t1=targets[0][m.t].tau;v.t2=t.tau;got.push_back(v);
    }
   }
  }
  #pragma omp critical
  partial.insert(partial.end(),got.begin(),got.end());
 }
 vector<string> final;
 #pragma omp parallel for schedule(dynamic)
 for(int z=0;z<(int)partial.size();z++){
  auto v=partial[z];vector<string> got;
  for(int a=0;a<(int)opts[8].size();a++)for(int b=0;b<(int)opts[11].size();b++){
   Row field=addrow(addrow(v.q97,opts[8][a].weighted[2]),opts[11][b].weighted[2]);
   for(auto &t:targets[2])if(match(t,field)){
    v.choice[8]=a;v.choice[11]=b;
    assert(direct(v.choice,all,163,v.t1));assert(direct(v.choice,all,61,v.t2));assert(direct(v.choice,all,97,t.tau));
    string s="FINAL";for(int p:all)s+=" "+to_string(P[p])+":"+to_string(opts[p][v.choice[p]].label);got.push_back(s);
   }
  }
  #pragma omp critical
  final.insert(final.end(),got.begin(),got.end());
 }
 sort(final.begin(),final.end());final.erase(unique(final.begin(),final.end()),final.end());assert(final.size()==K+1);
 // Compare complete row arrays with the actual all-zero and boundary arrays.
 unordered_set<string> expected_final;
 for(int j=-1;j<K;j++){
  string s="FINAL";for(int p:all){Row r=j<0?Row{}:deep(P[p],j);auto it=find_if(opts[p].begin(),opts[p].end(),[&](auto&x){return x.r==r;});assert(it!=opts[p].end());s+=" "+to_string(P[p])+":"+to_string(it->label);}expected_final.insert(s);
 }
 assert(expected_final.size()==K+1&&unordered_set<string>(final.begin(),final.end())==expected_final);
 records.insert(records.end(),final.begin(),final.end());sort(records.begin(),records.end());if(argc>1)for(auto&s:records)cout<<s<<'\n';
 cout<<"k="<<K<<" independent first163="<<first.size()<<" partial163,61="<<partial.size()<<" final="<<final.size()<<'\n';
}
