// Exhaustive three-prime cubic-character certificate for k=38,...,50.
// Field order 163,97,61; projective parameters are independent at each field.
// Example: c++ -O3 -std=c++17 -fopenmp -DTEST_K=39 Submission/Erdos672CubicExtended.cpp -o /tmp/cube
//          OMP_NUM_THREADS=8 /tmp/cube --list
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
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
constexpr int K=TEST_K,NV=(K+15)/16,NP=(K>=48?15:(K>=44?14:(K>=42?13:12))),NQ=2;
constexpr int P[15]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
constexpr int Q[NQ]={163,97},G[NQ]={2,5};
using Row=array<uint8_t,K>;
int vp(int x,int p){x=abs(x);assert(x);int e=0;while(x%p==0){x/=p;e++;}return e;}
Row deep(int p,int j){Row r{};int s=0;for(int i=0;i<K;i++)if(i!=j){r[i]=vp(i-j,p)%3;s+=r[i];}r[j]=(3-s%3)%3;return r;}
uint64_t add3(uint64_t a,uint64_t b){uint64_t x=a+b;return x-3*(((x+0x5555555555555555ULL)&0x8888888888888888ULL)>>3);}
uint64_t sub3(uint64_t a,uint64_t b){uint64_t x=a+(0x3333333333333333ULL-b);return x-3*(((x+0x5555555555555555ULL)&0x8888888888888888ULL)>>3);}
struct Vec{array<uint64_t,NV> v{};bool operator==(const Vec&x)const{return v==x.v;}};
Vec add(Vec a,Vec b){for(int i=0;i<NV;i++)a.v[i]=add3(a.v[i],b.v[i]);return a;}
Vec sub(Vec a,Vec b){for(int i=0;i<NV;i++)a.v[i]=sub3(a.v[i],b.v[i]);return a;}
Vec pack(const Row&r){Vec v;for(int i=0;i<K;i++)v.v[i/16]|=uint64_t(r[i])<<(4*(i%16));return v;}
Vec trim(Vec v,int zero){if(K%16)v.v[NV-1]&=((1ULL<<(4*(K%16)))-1);if(zero>=0)v.v[zero/16]&=~(0xFULL<<(4*(zero%16)));return v;}
Vec norm(Vec v,int ref,int zero){int d=(v.v[ref/16]>>(4*(ref%16)))&3;uint64_t z=d*0x1111111111111111ULL;for(auto &x:v.v)x=sub3(x,z);return trim(v,zero);}
struct Hash{size_t operator()(const Vec&x)const{uint64_t y=x.v[0];for(int i=1;i<NV;i++)y^=x.v[i]+0x9e3779b97f4a7c15ULL+(y<<6)+(y>>2);y^=y>>30;y*=0xbf58476d1ce4e5b9ULL;y^=y>>27;y*=0x94d049bb133111ebULL;return y^(y>>31);}};
struct Target{int tau,zero,ref;Vec v;};
array<vector<int>,NQ> logs;array<vector<Target>,NQ> targets;
struct Opt{Row r;array<Vec,NQ> c;uint64_t mask;int label;};vector<Opt> opts[NP];
struct Combo{array<Vec,NQ> c;uint64_t mask;array<uint8_t,5> sel;};
vector<Combo> build(const vector<int>&ids){
 assert(ids.size()<=5);vector<Combo> v;Combo init{};init.mask=(1ULL<<K)-1;
 auto rec=[&](auto&&self,int ix,Combo a)->void{
  if(ix==(int)ids.size()){v.push_back(a);return;}
  int p=ids[ix];for(int j=0;j<(int)opts[p].size();j++){Combo b=a;b.sel[ix]=j;b.mask&=opts[p][j].mask;for(int q=0;q<NQ;q++)b.c[q]=add(a.c[q],opts[p][j].c[q]);self(self,ix+1,b);}
 };rec(rec,0,init);return v;
}
int powmod(int a,int e,int q){int b=1;while(e){if(e&1)b=b*a%q;a=a*a%q;e>>=1;}return b;}
// Exact direct root-of-unity field test, with one omitted zero and infinity.
int direct(const array<int,NP>&choice,const vector<int>&which,int q,int forced=-1){
 int x[K];for(int i=0;i<K;i++){x[i]=1;for(int pi:which)x[i]=x[i]*powmod(powmod(P[pi],(q-1)/3,q),opts[pi][choice[pi]].r[i],q)%q;}
 int begin=forced<0?0:forced,end=forced<0?q:forced;
 for(int tau=begin;tau<=end;tau++){
  int zero=-1;if(tau<q)for(int i=0;i<K;i++)if((tau+i)%q==0)zero=i;int ref=zero==0?1:0;
  int yref=tau==q?1:powmod((tau+ref)%q,(q-1)/3,q);bool ok=true;
  for(int i=0;i<K;i++)if(i!=zero){int y=tau==q?1:powmod((tau+i)%q,(q-1)/3,q);if(x[i]*yref%q!=x[ref]*y%q){ok=false;break;}}
  if(ok)return tau;
 }return -1;
}
struct Match{int li,ri,ti;};
struct Hit{array<int,NP> choice;int t1,t2;bool mixed;};
int main(int argc,char**){
 for(int a=0;a<3;a++)for(int b=0;b<3;b++){
  assert(add3(a*0x1111111111111111ULL,b*0x1111111111111111ULL)==uint64_t((a+b)%3)*0x1111111111111111ULL);
  assert(sub3(a*0x1111111111111111ULL,b*0x1111111111111111ULL)==uint64_t((a+3-b)%3)*0x1111111111111111ULL);
 }
 for(int q=0;q<NQ;q++){
  logs[q].assign(Q[q],-1);int a=1;
  for(int i=0;i<Q[q]-1;i++){assert(logs[q][a]==-1);logs[q][a]=i%3;a=a*G[q]%Q[q];}assert(a==1);
  for(int tau=0;tau<=Q[q];tau++){
   Target t{tau,-1,0,{}};Row r{};
   if(tau<Q[q])for(int i=0;i<K;i++)if((tau+i)%Q[q]==0)t.zero=i;t.ref=t.zero==0?1:0;
   for(int i=0;i<K;i++)if(i!=t.zero)r[i]=tau==Q[q]?0:logs[q][(tau+i)%Q[q]];
   t.v=norm(pack(r),t.ref,t.zero);targets[q].push_back(t);
  }
 }
 for(int pi=0;pi<NP;pi++){
  vector<pair<Row,int>> rows{{Row{},-1}};
  for(int j=0;j<K;j++){Row r=deep(P[pi],j);if(none_of(rows.begin(),rows.end(),[&](auto&x){return x.first==r;}))rows.push_back({r,j});}
  for(auto [r,j]:rows){
   Opt x{r,{},0,j};if(r==Row{})x.mask=(1ULL<<K)-1;else for(int z=0;z<K;z++)if(r==deep(P[pi],z))x.mask|=1ULL<<z;
   for(int q=0;q<NQ;q++){Row y{};for(int i=0;i<K;i++)y[i]=logs[q][P[pi]]*r[i]%3;x.c[q]=pack(y);}opts[pi].push_back(x);
  }
 }
 vector<int> left={0,3,7},right={1,4,9},ha={2,6,11},hb={5,8,10};
 if(K>=42&&K<=43)left.push_back(12);
 if(K>=44&&K<=47){left.push_back(13);right.push_back(12);}
 if(K==48){left={0,3,4,12};right={1,7,9,13,14};}
 if(K==49){left={1,3,7,9};right={0,4,12,13,14};}
 if(K==50){left={1,3,4,7};right={0,9,12,13,14};}
 vector<int> visible=left;visible.insert(visible.end(),right.begin(),right.end());sort(visible.begin(),visible.end());
 vector<int> all;for(int i=0;i<NP;i++)all.push_back(i);
 for(int p:ha)assert(logs[0][P[p]]==0&&logs[1][P[p]]!=0);
 for(int p:hb)assert(logs[0][P[p]]==0&&logs[1][P[p]]!=0);
 for(int p:visible)assert(logs[0][P[p]]!=0);
 auto L=build(left),R=build(right),A=build(ha),B=build(hb);vector<Match> matches;
 #pragma omp parallel for schedule(dynamic)
 for(int ti=0;ti<(int)targets[0].size();ti++){
  auto t=targets[0][ti];unordered_multimap<Vec,int,Hash> map;map.reserve(2*L.size());
  for(int i=0;i<(int)L.size();i++)map.emplace(norm(L[i].c[0],t.ref,t.zero),i);
  vector<Match> found;for(int j=0;j<(int)R.size();j++){
   Vec want=trim(sub(t.v,norm(R[j].c[0],t.ref,t.zero)),t.zero);auto range=map.equal_range(want);
   for(auto it=range.first;it!=range.second;it++)found.push_back({it->second,j,ti});
  }
  #pragma omp critical
  matches.insert(matches.end(),found.begin(),found.end());
 }
 const int first_expected[]={53,62,57,50,43,52,79,108,121,124,175,206,209};
 const int second_expected[]={49,60,69,68,71,78,91,96,93,82,77,74,69};
 const int mixed_expected[]={10,20,28,26,28,34,46,50,46,34,28,24,18};
 assert((int)matches.size()==first_expected[K-38]);
 vector<string> records;
 for(auto m:matches){
  array<int,NP> choice{};auto &l=L[m.li],&r=R[m.ri];
  for(int j=0;j<(int)left.size();j++)choice[left[j]]=l.sel[j];for(int j=0;j<(int)right.size();j++)choice[right[j]]=r.sel[j];
  int t1=targets[0][m.ti].tau;assert(direct(choice,visible,163,t1)==t1);
  string s="ROW tau="+to_string(t1);for(int p:visible)s+=" "+to_string(P[p])+":"+to_string(opts[p][choice[p]].label);records.push_back(s);
 }
 vector<Hit> hits;
 #pragma omp parallel for schedule(dynamic)
 for(int ti=0;ti<(int)targets[1].size();ti++){
  auto t=targets[1][ti];unordered_multimap<Vec,int,Hash> map;map.reserve(2*A.size());
  for(int i=0;i<(int)A.size();i++)map.emplace(norm(A[i].c[1],t.ref,t.zero),i);
  vector<Hit> local;
  for(auto m:matches){
   auto &l=L[m.li],&r=R[m.ri];Vec base=norm(add(l.c[1],r.c[1]),t.ref,t.zero);Vec need=trim(sub(t.v,base),t.zero);
   for(auto &b:B){Vec want=trim(sub(need,norm(b.c[1],t.ref,t.zero)),t.zero);auto range=map.equal_range(want);
    for(auto it=range.first;it!=range.second;it++){
     auto &a=A[it->second];Hit h{};
     for(int j=0;j<(int)left.size();j++)h.choice[left[j]]=l.sel[j];for(int j=0;j<(int)right.size();j++)h.choice[right[j]]=r.sel[j];
     for(int j=0;j<3;j++){h.choice[ha[j]]=a.sel[j];h.choice[hb[j]]=b.sel[j];}
     h.t1=targets[0][m.ti].tau;h.t2=t.tau;h.mixed=!(l.mask&r.mask&a.mask&b.mask);local.push_back(h);
    }
   }
  }
  #pragma omp critical
  hits.insert(hits.end(),local.begin(),local.end());
 }
 auto key=[](const array<int,NP>&choice){string s;for(int i=0;i<NP;i++)s+=to_string(P[i])+":"+to_string(opts[i][choice[i]].label)+",";return s;};
 unordered_set<string> expected;
 for(int j=-1;j<K;j++){
  array<int,NP> choice{};for(int pi=0;pi<NP;pi++){Row r=j<0?Row{}:deep(P[pi],j);int x=0;while(opts[pi][x].r!=r)x++;choice[pi]=x;}expected.insert(key(choice));
 }
 assert(expected.size()==K+1);
 assert((int)hits.size()==second_expected[K-38]);int mixed=0,third=0;unordered_set<string> two,three;
 for(auto &h:hits){
  assert(direct(h.choice,all,97,h.t2)==h.t2);two.insert(key(h.choice));mixed+=h.mixed;
  string s="SECOND t1="+to_string(h.t1)+" t2="+to_string(h.t2);
  for(int p:all)s+=" "+to_string(P[p])+":"+to_string(opts[p][h.choice[p]].label);records.push_back(s);
  if(direct(h.choice,all,61)>=0){third++;assert(!h.mixed);three.insert(key(h.choice));string f="FINAL";for(int p:all)f+=" "+to_string(P[p])+":"+to_string(opts[p][h.choice[p]].label);records.push_back(f);}
 }
 assert((int)two.size()==second_expected[K-38]&&mixed==mixed_expected[K-38]);
 assert(third==K+1&&three==expected);
 sort(records.begin(),records.end());if(argc>1)for(auto&s:records)cout<<s<<'\n';
 cout<<"k="<<K<<" ell=3: first163="<<matches.size()<<" pass163,97="<<hits.size()
     <<" mixed2="<<mixed<<" pass163,97,61="<<third<<" boundary="<<three.size()<<'\n';
}
