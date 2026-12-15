// k=35..37, ell=17: ramified 17-adic unit-character sieve, using
// periodic differences at index pairs i,i+17 and two exact hash joins.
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
constexpr int K=TEST_K,L=17,N=11,P[N]={2,3,5,7,11,13,17,19,23,29,31};
constexpr int A[5]={0,1,2,8,9}, B[5]={3,4,5,7,10};
using Row=array<uint8_t,K>;
int mod(int x){x%=L;return x<0?x+L:x;}
int mpow(int a,int e,int q){int z=1;while(e){if(e&1)z=z*a%q;a=a*a%q;e>>=1;}return z;}
int vp(int x,int p){x=abs(x);assert(x);int e=0;while(x%p==0){x/=p;e++;}return e;}
Row row(int p,int j){Row r{};int sum=0;for(int i=0;i<K;i++)if(i!=j){r[i]=vp(i-j,p)%L;sum+=r[i];}r[j]=mod(-sum);return r;}
int fq(int x){x=(x%289+289)%289;assert(x%17);int u=mpow(x,16,289);assert(u%17==1);return (u-1)/17;}
constexpr uint64_t ones(int n){uint64_t x=0;for(int i=0;i<n;i++)x|=1ULL<<(6*i);return x;}
constexpr uint64_t O8=ones(8),O9=ones(9);
uint64_t add(uint64_t a,uint64_t b,uint64_t o){uint64_t z=a+b;return z-17*(((z+15*o)&(o<<5))>>5);}
uint64_t sub(uint64_t a,uint64_t b,uint64_t o){uint64_t z=a+17*o-b;return z-17*(((z+15*o)&(o<<5))>>5);}
struct Sig{uint64_t lo=0,hi=0;};
Sig add(Sig a,Sig b){return {add(a.lo,b.lo,O8),add(a.hi,b.hi,O9)};}
Sig sub(Sig a,Sig b){return {sub(a.lo,b.lo,O8),sub(a.hi,b.hi,O9)};}
struct Opt{Row r;uint64_t mask;int label;Sig sig;};vector<Opt>opt[N];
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
uint64_t mask(const array<int,N>&c){uint64_t z=(1ULL<<K)-1;for(int p=0;p<N;p++)z&=opt[p][c[p]].mask;return z;}
Sig target[18];long long partial=0,offroot=0,full=0,mixed=0;set<string> results,rejected;
void inspect(const Combo&a,const Combo&b,int r){
 Sig delta=sub(add(a.s,b.s),target[r]);
 if(r<8)delta.lo&=~(63ULL<<(6*r));else if(r<17)delta.hi&=~(63ULL<<(6*(r-8)));
 if(delta.lo||delta.hi)return;
 partial++;array<int,N>c{};decode(c,A,a.code);decode(c,B,b.code);
 int v[K]={};for(int p=0;p<N;p++)if(P[p]!=17)for(int i=0;i<K;i++)v[i]=mod(v[i]+fq(P[p])*opt[p][c[p]].r[i]);
 if(r==17){
  int u=mod(v[0]-v[1]);for(int i=0;i<K;i++)if(mod(v[i]-v[0])!=mod(-u*i))return;
  offroot++;full++;if(!mask(c))mixed++;results.insert("INF:"+to_string(u)+":"+key(c));return;
 }
 for(int j=r;j<K;j+=17){
  int ref=0;while((ref-j)%17==0)ref++;
  bool good=true;for(int i=0;i<K;i++)if((i-j)%17){if(mod(v[i]-v[ref])!=mod(fq(i-j)-fq(ref-j))){good=false;break;}}
  if(!good)continue;
  int h=0;while(h<(int)opt[6].size()&&opt[6][h].r!=row(17,j))h++;assert(h<(int)opt[6].size());c[6]=h;
  offroot++;
  // At i != j, remove 17^v_17(i-j); T_j has valuation >= 3, so the
  // stripped unit equation is valid mod 17^2 even for i == j mod 17.
  int base=-1;bool allunits=true;
  for(int i=0;i<K;i++)if(i!=j){
   int diff=i-j, power=vp(diff,17);for(int a=0;a<power;a++)diff/=17;
   assert(opt[6][c[6]].r[i]==power);
   int x=mod(v[i]-fq(diff));
   if(base<0)base=x;else if(base!=x){allunits=false;break;}
  }
  if(!allunits){rejected.insert("FIN:"+to_string(j)+":"+key(c));c[6]=0;continue;}
  full++;if(!mask(c))mixed++;results.insert("FIN:"+to_string(j)+":"+key(c));c[6]=0;
 }
}
int main(int argc,char**){
 for(int n:{8,9}){uint64_t o=ones(n);for(int a=0;a<L;a++)for(int b=0;b<L;b++){
  assert(add(a*o,b*o,o)==uint64_t((a+b)%L)*o);assert(sub(a*o,b*o,o)==uint64_t(mod(a-b))*o);
 }}
 uint64_t all=(1ULL<<K)-1;
 for(int p=0;p<N;p++){
  vector<pair<Row,int>> d{{Row{},-1}};for(int j=0;j<K;j++){auto r=row(P[p],j);if(none_of(d.begin(),d.end(),[&](auto&x){return x.first==r;}))d.push_back({r,j});}
  for(auto [r,label]:d){Opt x{};x.r=r;x.label=label;x.mask=r==Row{}?all:0;
   for(int j=0;j<K;j++)if(r==row(P[p],j))x.mask|=1ULL<<j;
   if(P[p]!=17){int w=fq(P[p]);assert(w);for(int i=0;i<17;i++){
    uint64_t d=mod(w*(int(r[i+17])-int(r[i])));
    if(i<8)x.sig.lo|=d<<(6*i);else x.sig.hi|=d<<(6*(i-8));
   }}opt[p].push_back(x);
  }cerr<<P[p]<<":"<<opt[p].size()<<" ";
 }cerr<<"\n";
 assert(opt[6].size()==K+1);for(int j=0;j<K;j++){auto r=row(17,j);assert(r[j]>=2);for(int i=0;i<K;i++)if(i!=j)assert(r[i]<=1);}
 for(int r=0;r<17;r++)for(int i=0;i<17;i++)if(i!=r){
  int x=mod(-mpow(mod(i-r),15,17));
  if(i<8)target[r].lo|=uint64_t(x)<<(6*i);else target[r].hi|=uint64_t(x)<<(6*(i-8));
 }
 auto left=gen(A),right=gen(B);cerr<<"left="<<left.size()<<" right="<<right.size()<<"\n";
 unordered_multimap<uint64_t,uint32_t> low,high;low.reserve(left.size()*2);high.reserve(left.size()*2);
 for(uint32_t j=0;j<left.size();j++){low.emplace(left[j].s.lo,j);high.emplace(left[j].s.hi,j);}
 cerr<<"tables built\n";
 for(size_t n=0;n<right.size();n++){
  auto&b=right[n];for(int r=0;r<18;r++){
   if(r<8){auto range=high.equal_range(sub(target[r].hi,b.s.hi,O9));for(auto it=range.first;it!=range.second;it++)inspect(left[it->second],b,r);}
   else{auto range=low.equal_range(sub(target[r].lo,b.s.lo,O8));for(auto it=range.first;it!=range.second;it++)inspect(left[it->second],b,r);}
  }
  if((n+1)%1000000==0)cerr<<"right="<<n+1<<" partial="<<partial<<" full="<<full<<"\n";
 }
 if(argc>1){for(auto&s:results)cout<<"RESULT "<<s<<"\n";for(auto&s:rejected)cout<<"REJECT "<<s<<"\n";}
 cout<<"k="<<K<<" ell=17 left="<<left.size()<<" right="<<right.size()<<" partial="<<partial<<" offroot="<<offroot<<" full="<<full<<" unique="<<results.size()<<" mixed="<<mixed<<"\n";
 set<string> expected;array<int,N>c{};expected.insert("INF:0:"+key(c));
 for(int j=0;j<K;j++){
  for(int p=0;p<N;p++){auto r=row(P[p],j);int h=0;while(h<(int)opt[p].size()&&opt[p][h].r!=r)h++;assert(h<(int)opt[p].size());c[p]=h;}
  expected.insert("FIN:"+to_string(j)+":"+key(c));
 }
 if(results!=expected || mixed){
  cerr<<"RESULT MISMATCH actual="<<results.size()<<" expected="<<expected.size()<<" mixed="<<mixed<<" full="<<full<<"\n";
  for(auto&s:expected)if(!results.count(s))cerr<<"MISSING "<<s<<"\n";
  for(auto&s:results)if(!expected.count(s))cerr<<"EXTRA "<<s<<"\n";
 }
 assert(results==expected && mixed==0);
}
