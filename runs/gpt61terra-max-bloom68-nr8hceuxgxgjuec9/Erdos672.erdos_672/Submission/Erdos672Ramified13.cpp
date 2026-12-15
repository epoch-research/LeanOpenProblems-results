// k=35..37, ell=13: exhaustive ramified-character (mod 169) sieve,
// followed by the 13th-power character over F_131.
// c++ -O3 -std=c++17 -DTEST_K=35 Submission/Erdos672Ramified13.cpp -o /tmp/e672r13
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
static_assert(TEST_K>=35&&TEST_K<=37,"k=35,36,37 only");
constexpr int K=TEST_K,L=13,NP=11,Q=131,NS=12;
constexpr int P[NP]={2,3,5,7,11,13,17,19,23,29,31};
constexpr int A[4]={0,1,2,9}; // 2,3,5,29
constexpr int B[4]={3,4,6,10}; // 7,11,17,31
using Row=array<uint8_t,K>;
int mod(int x){x%=L;return x<0?x+L:x;}
int mpow(int a,int e,int q){int b=1;while(e){if(e&1)b=b*a%q;a=a*a%q;e>>=1;}return b;}
int vp(int x,int p){x=abs(x);assert(x);int e=0;while(x%p==0){x/=p;e++;}return e;}
Row row(int p,int j){Row x{};int s=0;for(int i=0;i<K;i++)if(i!=j){x[i]=vp(i-j,p)%L;s+=x[i];}x[j]=mod(-s);return x;}
// Fermat quotient, the additive 13th-power class on (Z/169Z)^*.
int fq(int x){x=(x%169+169)%169;assert(x%13);int v=mpow(x,12,169);assert(v%13==1);return (v-1)/13;}
constexpr uint64_t ONES=[](){uint64_t z=0;for(int i=0;i<NS;i++)z|=1ULL<<(5*i);return z;}();
constexpr uint64_t HIGH=ONES<<4;
uint64_t sub13(uint64_t a,uint64_t b){uint64_t z=a+13*ONES-b;return z-13*(((z+3*ONES)&HIGH)>>4);}
struct Choice{Row r,c13,c131;uint64_t mask;int label;};
vector<Choice> opt[NP];
struct Combo{Row v{};uint32_t code=0;};
vector<Combo> gen(const int ids[4]){
 vector<Combo>out;size_t sz=1;for(int i=0;i<4;i++)sz*=opt[ids[i]].size();out.reserve(sz);
 auto rec=[&](auto&&self,int level,Combo c)->void{
  if(level==4){out.push_back(c);return;}
  auto &o=opt[ids[level]];for(int a=0;a<(int)o.size();a++){
   Combo v=c;v.code|=uint32_t(a)<<(6*level);for(int i=0;i<K;i++)v.v[i]=mod(v.v[i]+o[a].c13[i]);self(self,level+1,v);
  }
 };rec(rec,0,Combo{});assert(out.size()==sz);return out;
}
void decode(array<int,NP>&c,const int ids[4],uint32_t code){for(int a=0;a<4;a++)c[ids[a]]=(code>>(6*a))&63;}
string key(const array<int,NP>&c){string s;for(int p=0;p<NP;p++){if(p)s+=",";s+=to_string(P[p])+":"+to_string(opt[p][c[p]].label);}return s;}
uint64_t anchor(const array<int,NP>&c){uint64_t z=(1ULL<<K)-1;for(int p=0;p<NP;p++)z&=opt[p][c[p]].mask;return z;}
struct Target{int kind,param,ref;array<int,NS>sample;Row value;uint64_t packed;};
// kind=0: active 13 row at j=param; kind=1: 13|d, with d/n=13u mod169.
vector<Target> targ13(){
 vector<Target> out;
 for(int which=0;which<2;which++)for(int x=0;x<(which?13:K);x++){
  Target t{};t.kind=which;t.param=x;t.ref=0;
  while(!which&&(t.ref-x)%13==0)t.ref++;
  for(int i=0;i<K;i++){
   if(!which&&(i-x)%13==0)continue;
   t.value[i]=which?mod(-x*(i-t.ref)):mod(fq(i-x)-fq(t.ref-x));
  }
  int n=0;for(int i=0;i<K&&n<NS;i++)if(i!=t.ref&&(which||(i-x)%13))t.sample[n++]=i;
  assert(n==NS);t.packed=0;for(int a=0;a<NS;a++)t.packed|=uint64_t(t.value[t.sample[a]])<<(5*a);
  out.push_back(t);
 }return out;
}
uint64_t sig(const Combo&c,const Target&t){uint64_t z=0;for(int j=0;j<NS;j++)z|=uint64_t(mod(c.v[t.sample[j]]-c.v[t.ref]))<<(5*j);return z;}
bool full13(const Combo&a,const Combo&b,const Target&t){
 int ref=mod(a.v[t.ref]+b.v[t.ref]);for(int i=0;i<K;i++){
  if(t.kind==0&&(i-t.param)%13==0)continue;
  if(mod(a.v[i]+b.v[i]-ref)!=t.value[i])return false;
 }return true;
}
struct FieldTarget{int zero,ref;Row vals;};
vector<FieldTarget> targets131(const vector<int>&log){
 vector<FieldTarget> t;for(int u=0;u<=Q;u++){
  FieldTarget x{};x.zero=-1;if(u<Q)for(int i=0;i<K;i++)if((u+i)%Q==0)x.zero=i;
  x.ref=x.zero==0?1:0;
  for(int i=0;i<K;i++)if(i!=x.zero)x.vals[i]=u==Q?0:mod(log[(u+i)%Q]-log[(u+x.ref)%Q]);
  t.push_back(x);
 }return t;
}
bool field131(const array<int,NP>&c,const vector<FieldTarget>&T){
 Row v{};for(int p=0;p<NP;p++)for(int i=0;i<K;i++)v[i]=mod(v[i]+opt[p][c[p]].c131[i]);
 for(const auto&t:T){bool good=true;for(int i=0;i<K;i++)if(i!=t.zero&&mod(v[i]-v[t.ref])!=t.vals[i]){good=false;break;}if(good)return true;}
 return false;
}
long long sampled=0,first=0,ext=0,passed=0,mixed=0;
set<string> firsts,finals,mixeds;
int main(int argc,char**){
 for(int a=0;a<L;a++)for(int b=0;b<L;b++)assert(sub13(uint64_t(a)*ONES,uint64_t(b)*ONES)==uint64_t(mod(a-b))*ONES);
 vector<int>log(Q,-1);int x=1;for(int i=0;i<Q-1;i++){assert(log[x]<0);log[x]=i%L;x=x*2%Q;}assert(x==1);
 assert(fq(19)==0&&fq(23)==0);
 auto T=targets131(log);const uint64_t all=(1ULL<<K)-1;
 for(int p=0;p<NP;p++){
  vector<pair<Row,int>> d{{Row{},-1}};for(int j=0;j<K;j++){auto r=row(P[p],j);if(none_of(d.begin(),d.end(),[&](auto&x){return x.first==r;}))d.push_back({r,j});}
  for(auto [r,j]:d){Choice c{};c.r=r;c.label=j;c.mask=r==Row{}?all:0;
   for(int h=0;h<K;h++)if(r==row(P[p],h))c.mask|=1ULL<<h;
   for(int i=0;i<K;i++){c.c13[i]=P[p]==13?0:mod(fq(P[p])*r[i]);c.c131[i]=mod(log[P[p]]*r[i]);}
   opt[p].push_back(c);
  }
  cerr<<P[p]<<":"<<opt[p].size()<<" ";
 }cerr<<"\n";
 // Every nonzero 13-row has one unique central digit 11 or 12, and is
 // therefore associated with its unique j. This gives v_13(T_j)>=2.
 assert(opt[5].size()==K+1);
 for(int j=0;j<K;j++){auto r=row(13,j);assert(r[j]>=2);for(int i=0;i<K;i++)if(i!=j)assert(r[i]<=1);}
 auto left=gen(A),right=gen(B);cerr<<"left="<<left.size()<<" right="<<right.size()<<"\n";
 auto targets=targ13();vector<vector<int>> groups;
 for(int ti=0;ti<(int)targets.size();ti++){
  int g=0;for(;g<(int)groups.size();g++)if(targets[groups[g][0]].ref==targets[ti].ref&&targets[groups[g][0]].sample==targets[ti].sample)break;
  if(g==(int)groups.size())groups.emplace_back();
  groups[g].push_back(ti);
 }
 for(size_t gi=0;gi<groups.size();gi++){
  auto &g=groups[gi];const auto &base=targets[g[0]];unordered_multimap<uint64_t,int> H;H.reserve(left.size()*2);
  for(int i=0;i<(int)left.size();i++)H.emplace(sig(left[i],base),i);
  for(auto &b:right){auto sb=sig(b,base);for(int ti:g){auto &t=targets[ti];auto rng=H.equal_range(sub13(t.packed,sb));
   for(auto it=rng.first;it!=rng.second;it++){
    sampled++;auto &a=left[it->second];if(!full13(a,b,t))continue;
    first++;array<int,NP>c{};decode(c,A,a.code);decode(c,B,b.code);
    if(t.kind==0){int j=0;while(j<(int)opt[5].size()&&opt[5][j].r!=row(13,t.param))j++;assert(j<(int)opt[5].size());c[5]=j;}
    firsts.insert(to_string(t.kind)+":"+to_string(t.param)+":"+key(c));
    for(int h19=0;h19<(int)opt[7].size();h19++)for(int h23=0;h23<(int)opt[8].size();h23++){
     c[7]=h19;c[8]=h23;ext++;if(!field131(c,T))continue;
     passed++;auto s=key(c);finals.insert(s);if(!anchor(c)){mixed++;mixeds.insert(s);}
    }
   }
  }}
  cerr<<"group="<<gi+1<<"/"<<groups.size()<<" sampled="<<sampled<<" first="<<first<<" ext="<<ext<<" pass="<<passed<<"\n";
 }
 if(argc>1){for(auto&s:firsts)cout<<"FIRST "<<s<<"\n";for(auto&s:finals)cout<<"FINAL "<<s<<"\n";}
 cout<<"k="<<K<<" ell=13 left="<<left.size()<<" right="<<right.size()<<" sample="<<sampled<<" first="<<first<<" unique_first="<<firsts.size()<<" extensions="<<ext<<" pass131="<<passed<<" unique="<<finals.size()<<" mixed="<<mixed<<" mixedunique="<<mixeds.size()<<"\n";
 for(auto&s:mixeds)cout<<"MIXED "<<s<<"\n";
 set<string> expectedFirst,expectedFinal;array<int,NP> c{};
 expectedFirst.insert("1:0:"+key(c));expectedFinal.insert(key(c));
 for(int j=0;j<K;j++){
  for(int p=0;p<NP;p++){
   auto r=row(P[p],j);int h=0;while(h<(int)opt[p].size()&&opt[p][h].r!=r)h++;
   assert(h<(int)opt[p].size());c[p]=h;
  }
  expectedFinal.insert(key(c));c[7]=c[8]=0;expectedFirst.insert("0:"+to_string(j)+":"+key(c));
 }
 assert(expectedFirst.size()==K+1 && firsts==expectedFirst);
 assert(expectedFinal.size()==K+1 && finals==expectedFinal && mixed==0);
}
