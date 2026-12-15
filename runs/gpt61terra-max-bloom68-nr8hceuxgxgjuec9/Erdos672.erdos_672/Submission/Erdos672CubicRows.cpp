// Exhaustive two-prime cubic-character sieve at k=35,36,37.
// Compile: c++ -O3 -std=c++17 -fopenmp -DTEST_K=35 Erdos672CubicRows.cpp -o /tmp/e672cube
// Run: OMP_NUM_THREADS=8 /tmp/e672cube --list
// Every coordinate except an actual finite-field zero is used in each key.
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
#define TEST_K 35
#endif
static_assert(TEST_K>=35 && TEST_K<=37,"supported k is 35, 36, or 37");
constexpr int K=TEST_K, NP=11, NQ=2;
constexpr int P[NP]={2,3,5,7,11,13,17,19,23,29,31};
constexpr int Q[NQ]={37,67}, G[NQ]={2,2};
constexpr int LEFT[3]={0,1,2}, RIGHT[4]={3,5,6,7}, HIDDEN[4]={4,8,9,10};
using Row=array<uint8_t,K>;
int vp(int x,int p){x=abs(x);assert(x>0);int e=0;while(x%p==0){x/=p;e++;}return e;}
Row deep(int p,int j){Row r{};int s=0;for(int i=0;i<K;i++)if(i!=j){r[i]=vp(i-j,p)%3;s+=r[i];}r[j]=(3-s%3)%3;return r;}
// Each nibble is a separate F_3 digit; no carries pass between nibbles.
uint64_t add3(uint64_t a,uint64_t b){uint64_t x=a+b;return x-3*(((x+0x5555555555555555ULL)&0x8888888888888888ULL)>>3);}
uint64_t sub3(uint64_t a,uint64_t b){uint64_t x=a+(0x3333333333333333ULL-b);return x-3*(((x+0x5555555555555555ULL)&0x8888888888888888ULL)>>3);}
struct Vec{array<uint64_t,3> v{};bool operator==(const Vec&x)const{return v==x.v;}};
Vec add(Vec a,Vec b){for(int i=0;i<3;i++)a.v[i]=add3(a.v[i],b.v[i]);return a;}
Vec sub(Vec a,Vec b){for(int i=0;i<3;i++)a.v[i]=sub3(a.v[i],b.v[i]);return a;}
Vec pack(const Row&r){Vec v;for(int i=0;i<K;i++)v.v[i/16]|=uint64_t(r[i])<<(4*(i%16));return v;}
Vec norm(Vec v,int ref,int zero){
 int d=(v.v[ref/16]>>(4*(ref%16)))&3;uint64_t z=d*0x1111111111111111ULL;
 for(auto &x:v.v)x=sub3(x,z);
 v.v[2]&=((1ULL<<(4*(K%16)))-1);
 if(zero>=0)v.v[zero/16]&=~(0xFULL<<(4*(zero%16)));
 return v;
}
struct Hash{size_t operator()(const Vec&x)const{uint64_t y=x.v[0];for(int i=1;i<3;i++)y^=x.v[i]+0x9e3779b97f4a7c15ULL+(y<<6)+(y>>2);y^=y>>30;y*=0xbf58476d1ce4e5b9ULL;y^=y>>27;y*=0x94d049bb133111ebULL;return y^(y>>31);}};
struct Target{int tau,zero,ref;Vec v;};
array<vector<int>,NQ> logs;
array<vector<Target>,NQ> targets;
struct Opt{Row r;array<Vec,NQ> c;uint64_t mask;int label;};
vector<Opt> opts[NP];
struct Combo{array<Vec,NQ> c;uint64_t mask;array<uint8_t,4> sel;};
vector<Combo> build(const vector<int>&ids){
 vector<Combo> v;Combo init{};init.mask=(1ULL<<K)-1;
 auto rec=[&](auto&&self,int ix,Combo a)->void{
  if(ix==(int)ids.size()){v.push_back(a);return;}
  int p=ids[ix];for(int j=0;j<(int)opts[p].size();j++){
   Combo b=a;b.sel[ix]=j;b.mask&=opts[p][j].mask;
   for(int q=0;q<NQ;q++)b.c[q]=add(a.c[q],opts[p][j].c[q]);
   self(self,ix+1,b);
  }
 };rec(rec,0,init);return v;
}
bool local(Vec v,int q){for(const auto&t:targets[q])if(norm(v,t.ref,t.zero)==t.v)return true;return false;}
struct Match{int li,ri,ti;};
int mpow(int a,int e,int q){int b=1;while(e){if(e&1)b=b*a%q;a=a*a%q;e>>=1;}return b;}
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
   if(tau<Q[q])for(int i=0;i<K;i++)if((tau+i)%Q[q]==0)t.zero=i;
   t.ref=t.zero==0?1:0;
   for(int i=0;i<K;i++)if(i!=t.zero)r[i]=tau==Q[q]?0:logs[q][(tau+i)%Q[q]];
   t.v=norm(pack(r),t.ref,t.zero);targets[q].push_back(t);
  }
 }
 for(int pi=0;pi<NP;pi++){
  vector<pair<Row,int>> rows{{Row{},-1}};
  for(int j=0;j<K;j++){Row r=deep(P[pi],j);if(none_of(rows.begin(),rows.end(),[&](auto&x){return x.first==r;}))rows.push_back({r,j});}
  for(auto [r,j]:rows){
   Opt x{r,{},0,j};
   if(r==Row{})x.mask=(1ULL<<K)-1;
   else for(int z=0;z<K;z++)if(r==deep(P[pi],z))x.mask|=1ULL<<z;
   for(int q=0;q<NQ;q++){Row y{};for(int i=0;i<K;i++)y[i]=logs[q][P[pi]]*r[i]%3;x.c[q]=pack(y);}
   opts[pi].push_back(x);
  }
 }
 for(int p:HIDDEN)assert(logs[0][P[p]]==0);
 const vector<int> left(LEFT,LEFT+3),right(RIGHT,RIGHT+4);
 auto L=build(left),R=build(right);vector<Match> matches;
 #pragma omp parallel for schedule(dynamic)
 for(int ti=0;ti<(int)targets[0].size();ti++){
  auto t=targets[0][ti];unordered_multimap<Vec,int,Hash> h;h.reserve(2*L.size());
  for(int i=0;i<(int)L.size();i++)h.emplace(norm(L[i].c[0],t.ref,t.zero),i);
  vector<Match> found;
  for(int j=0;j<(int)R.size();j++){
   auto want=sub(t.v,norm(R[j].c[0],t.ref,t.zero));
   want.v[2]&=((1ULL<<(4*(K%16)))-1);
   if(t.zero>=0)want.v[t.zero/16]&=~(0xFULL<<(4*(t.zero%16)));
   auto range=h.equal_range(want);for(auto z=range.first;z!=range.second;z++)found.push_back({z->second,j,ti});
  }
  #pragma omp critical
  matches.insert(matches.end(),found.begin(),found.end());
 }
 const int first_expected[]={42,41,40}, survivors_expected[]={36,37,38};
 const long long extensions_expected[]={2211300,3835755,6152640};
 assert((int)matches.size()==first_expected[K-35]);
 vector<string> records;long long extensions=0,passing=0,mixed=0;unordered_set<string> unique;
 auto key=[](const array<int,NP>&v){string s;for(int i=0;i<NP;i++)s+=to_string(P[i])+":"+to_string(opts[i][v[i]].label)+",";return s;};
 for(auto m:matches){
  auto l=L[m.li],r=R[m.ri];auto t=targets[0][m.ti];array<int,NP> choice{};
  for(int j=0;j<3;j++)choice[LEFT[j]]=l.sel[j];for(int j=0;j<4;j++)choice[RIGHT[j]]=r.sel[j];
  // Recheck each first-prime hit using direct powers in F_37, not log keys.
  int v[K];for(int i=0;i<K;i++){v[i]=1;for(int pi:left)v[i]=v[i]*mpow(mpow(P[pi],12,37),opts[pi][choice[pi]].r[i],37)%37;for(int pi:right)v[i]=v[i]*mpow(mpow(P[pi],12,37),opts[pi][choice[pi]].r[i],37)%37;}
  int cr=t.tau==37?1:mpow((t.tau+t.ref)%37,12,37);
  for(int i=0;i<K;i++)if(i!=t.zero){int ci=t.tau==37?1:mpow((t.tau+i)%37,12,37);assert(v[i]*cr%37==v[t.ref]*ci%37);}
  string rec="ROW tau="+to_string(t.tau);
  for(int pi=0;pi<NP;pi++)if(logs[0][P[pi]])rec+=" "+to_string(P[pi])+":"+to_string(opts[pi][choice[pi]].label);
  records.push_back(rec);
  Vec base=add(l.c[1],r.c[1]);uint64_t mask=l.mask&r.mask;
  for(int a=0;a<(int)opts[4].size();a++)for(int b=0;b<(int)opts[8].size();b++)
   for(int c=0;c<(int)opts[9].size();c++)for(int d=0;d<(int)opts[10].size();d++){
    extensions++;auto &w=opts[4][a],&x=opts[8][b],&y=opts[9][c],&z=opts[10][d];
    Vec v67=add(add(add(add(base,w.c[1]),x.c[1]),y.c[1]),z.c[1]);if(!local(v67,1))continue;
    passing++;if(!(mask&w.mask&x.mask&y.mask&z.mask))mixed++;
    choice[4]=a;choice[8]=b;choice[9]=c;choice[10]=d;unique.insert(key(choice));
   }
 }
 assert(extensions==extensions_expected[K-35]&&passing==survivors_expected[K-35]&&mixed==0);
 unordered_set<string> expected;
 for(int j=-1;j<K;j++){
  array<int,NP> choice{};
  for(int pi=0;pi<NP;pi++){
   Row r=j<0?Row{}:deep(P[pi],j);int idx=0;while(opts[pi][idx].r!=r)idx++;choice[pi]=idx;
  }expected.insert(key(choice));
 }
 assert((int)expected.size()==survivors_expected[K-35]&&unique==expected);
 sort(records.begin(),records.end());if(argc>1)for(auto&s:records)cout<<s<<'\n';
 cout<<"k="<<K<<" ell=3: first37="<<matches.size()<<" extensions="<<extensions
     <<" pass37,67="<<passing<<" unique="<<unique.size()<<" mixed="<<mixed<<"\n";
}
