// Complete ramified-19 necessary-condition search for k=35,36,37.
// Each local candidate is verified on all stripped unit equations.
// Run: c++ -O3 -std=c++17 Submission/Erdos672Ramified19Explore.cpp -o /tmp/e672r19 && /tmp/e672r19 --list
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
#ifndef TEST_K
#define TEST_K 35
#endif
static_assert(TEST_K>=35 && TEST_K<=37,"supported k=35..37");
constexpr int K=TEST_K,L=19,N=11,Q=19,NP=K-19,NL=NP/2,NH=NP-NL;
constexpr int P[N]={2,3,5,7,11,13,17,19,23,29,31};
// 15,116,544 and 15,163,200 combinations respectively.
constexpr int A[5]={0,1,2,3,10}, B[5]={4,5,6,8,9};
using Row=array<uint8_t,K>;
int mod(int x){x%=L;return x<0?x+L:x;}
int mpow(int a,int e,int q){a=(a%q+q)%q;int z=1;while(e){if(e&1)z=z*a%q;a=a*a%q;e>>=1;}return z;}
int vp(int x,int p){x=abs(x);assert(x);int e=0;while(x%p==0){x/=p;e++;}return e;}
Row row(int p,int j){Row r{};int s=0;for(int i=0;i<K;i++)if(i!=j){r[i]=vp(i-j,p)%L;s+=r[i];}r[j]=mod(-s);return r;}
int fq(int x){x=(x%361+361)%361;assert(x%19);int u=mpow(x,18,361);assert(u%19==1);return (u-1)/19;}
constexpr uint64_t ones(int n){uint64_t x=0;for(int i=0;i<n;i++)x|=1ULL<<(6*i);return x;}
constexpr uint64_t OL=ones(NL),OH=ones(NH);
uint64_t add19(uint64_t a,uint64_t b,uint64_t o){uint64_t z=a+b;return z-19*(((z+13*o)&(o<<5))>>5);}
uint64_t sub19(uint64_t a,uint64_t b,uint64_t o){uint64_t z=a+19*o-b;return z-19*(((z+13*o)&(o<<5))>>5);}
struct Sig{uint64_t lo=0,hi=0;};
Sig add(Sig a,Sig b){return {add19(a.lo,b.lo,OL),add19(a.hi,b.hi,OH)};}
Sig sub(Sig a,Sig b){return {sub19(a.lo,b.lo,OL),sub19(a.hi,b.hi,OH)};}
struct Opt{Row r;int label;Sig sig;};vector<Opt>opt[N];
struct Combo{Sig s;uint32_t code;};
vector<Combo> gen(const int ids[5]){
 size_t count=1;for(int j=0;j<5;j++)count*=opt[ids[j]].size();vector<Combo> out;out.reserve(count);
 auto rec=[&](auto&&self,int j,Sig s,uint32_t code)->void{
  if(j==5){out.push_back({s,code});return;}
  for(int v=0;v<(int)opt[ids[j]].size();v++)self(self,j+1,add(s,opt[ids[j]][v].sig),code|(uint32_t(v)<<(6*j)));
 };rec(rec,0,{},0);assert(out.size()==count);return out;
}
void decode(array<int,N>&c,const int*ids,uint32_t code){for(int j=0;j<5;j++)c[ids[j]]=(code>>(6*j))&63;}
string key(const array<int,N>&c){string out;for(int p=0;p<N;p++){if(p)out+=",";out+=to_string(P[p])+":"+to_string(opt[p][c[p]].label);}return out;}
Sig target[20];long long partial=0,offroot=0,full=0;set<string> results,rejected;
void inspect(const Combo&a,const Combo&b,int r){
 Sig delta=sub(add(a.s,b.s),target[r]);
 if(r<NL)delta.lo&=~(63ULL<<(6*r));else if(r<NP)delta.hi&=~(63ULL<<(6*(r-NL)));
 if(delta.lo||delta.hi)return;
 partial++;array<int,N>c{};decode(c,A,a.code);decode(c,B,b.code);
 int v[K]={};for(int p=0;p<N;p++)if(P[p]!=19)for(int i=0;i<K;i++)v[i]=mod(v[i]+fq(P[p])*opt[p][c[p]].r[i]);
 if(r==19){
  int u=mod(v[0]-v[1]);for(int i=0;i<K;i++)if(mod(v[i]-v[0])!=mod(-u*i))return;
  offroot++;full++;results.insert("INF:"+to_string(u)+":"+key(c));return;
 }
 for(int j=r;j<K;j+=19){
  int ref=0;while((ref-j)%19==0)ref++;
  bool good=true;for(int i=0;i<K;i++)if((i-j)%19){if(mod(v[i]-v[ref])!=mod(fq(i-j)-fq(ref-j))){good=false;break;}}
  if(!good)continue;
  int h=0;while(h<(int)opt[7].size()&&opt[7][h].r!=row(19,j))h++;assert(h<(int)opt[7].size());c[7]=h;
  offroot++;int base=-1;bool allunits=true;
  for(int i=0;i<K;i++)if(i!=j){
   int diff=i-j,power=vp(diff,19);for(int a=0;a<power;a++)diff/=19;
   assert(opt[7][c[7]].r[i]==power);
   int x=mod(v[i]-fq(diff));
   if(base<0)base=x;else if(base!=x){allunits=false;break;}
  }
  if(!allunits){rejected.insert("FIN:"+to_string(j)+":"+key(c));c[7]=0;continue;}
  full++;results.insert("FIN:"+to_string(j)+":"+key(c));c[7]=0;
 }
}
int main(int argc,char**){
 for(uint64_t o:{OL,OH})for(int a=0;a<L;a++)for(int b=0;b<L;b++){
  assert(add19(a*o,b*o,o)==uint64_t((a+b)%L)*o);assert(sub19(a*o,b*o,o)==uint64_t(mod(a-b))*o);
 }
 for(int p=0;p<N;p++){
  vector<pair<Row,int>> d{{Row{},-1}};for(int j=0;j<K;j++){auto r=row(P[p],j);if(none_of(d.begin(),d.end(),[&](auto&x){return x.first==r;}))d.push_back({r,j});}
  for(auto [r,label]:d){Opt x{};x.r=r;x.label=label;
   if(P[p]!=19){int w=fq(P[p]);assert(w);for(int i=0;i<NP;i++){
    uint64_t v=mod(w*(int(r[i+19])-int(r[i])));
    if(i<NL)x.sig.lo|=v<<(6*i);else x.sig.hi|=v<<(6*(i-NL));
   }}opt[p].push_back(x);
  }cerr<<P[p]<<":"<<opt[p].size()<<" ";
 }cerr<<"\n";
 for(int j=0;j<K;j++){auto r=row(19,j);assert((r[j]==18)||(r[j]==0));for(int i=0;i<K;i++)if(i!=j)assert(r[i]<=1);}
 for(int r=0;r<19;r++)for(int i=0;i<NP;i++)if(i!=r){
  int x=mod(-mpow(mod(i-r),17,19));
  if(i<NL)target[r].lo|=uint64_t(x)<<(6*i);else target[r].hi|=uint64_t(x)<<(6*(i-NL));
 }
 auto left=gen(A),right=gen(B);cerr<<"left="<<left.size()<<" right="<<right.size()<<"\n";
 unordered_multimap<uint64_t,uint32_t> low,high;low.reserve(left.size()*2);high.reserve(left.size()*2);
 for(uint32_t j=0;j<left.size();j++){low.emplace(left[j].s.lo,j);high.emplace(left[j].s.hi,j);}
 cerr<<"tables built\n";
 for(size_t n=0;n<right.size();n++){
  auto&b=right[n];for(int r=0;r<20;r++){
   if(r<NL){auto range=high.equal_range(sub19(target[r].hi,b.s.hi,OH));for(auto it=range.first;it!=range.second;it++)inspect(left[it->second],b,r);}
   else{auto range=low.equal_range(sub19(target[r].lo,b.s.lo,OL));for(auto it=range.first;it!=range.second;it++)inspect(left[it->second],b,r);}
  }
  if((n+1)%1000000==0)cerr<<"right="<<n+1<<" partial="<<partial<<" full="<<full<<"\n";
 }
 if(argc>1){for(auto&s:results)cout<<"RESULT "<<s<<"\n";for(auto&s:rejected)cout<<"REJECT "<<s<<"\n";}
 cout<<"k="<<K<<" ell="<<L<<" left="<<left.size()<<" right="<<right.size()<<" partial="<<partial<<" offroot="<<offroot<<" full="<<full<<" unique="<<results.size()<<" rejected="<<rejected.size()<<"\n";
 set<string> expected;array<int,N>c{};expected.insert("INF:0:"+key(c));
 for(int j=0;j<K;j++){
  for(int p=0;p<N;p++){auto r=row(P[p],j);int h=0;while(h<(int)opt[p].size()&&opt[p][h].r!=r)h++;assert(h<(int)opt[p].size());c[p]=h;}
  expected.insert("FIN:"+to_string(j)+":"+key(c));
 }
 cerr<<"expected="<<expected.size()<<" missing=";int n=0;for(auto&s:expected)if(!results.count(s)){n++;cerr<<s<<" ";}cerr<<" ("<<n<<") extras=";
 n=0;for(auto&s:results)if(!expected.count(s)){n++;cerr<<s<<" ";}cerr<<" ("<<n<<")\n";
 assert(results==expected);
}
