// Independent ramified sieve: different row split, branch groups and sample order;
// an additive necessary prefilter and direct multiplicative (Z/ell^2 Z)^*
// checks on every hit surviving the prefilter.
// Supports k=35,36,37 and ell=19,23,29,31 (ell < k < 2ell).
// Compile: c++ -O3 -std=c++17 -DTEST_K=35 -DTEST_ELL=23 \
//          Submission/Erdos672RamifiedLargeIndependent.cpp -o /tmp/e672large
// Final accepted joins are rechecked in the multiplicative unit group.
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
#ifndef TEST_ELL
#define TEST_ELL 23
#endif
constexpr int K=TEST_K,L=TEST_ELL,N=11,NS=14, NL=10,NH=4;
static_assert(K>=35&&K<=37&& (L==19||L==23||L==29||L==31) && L<K && K<2*L);
constexpr int P[N]={2,3,5,7,11,13,17,19,23,29,31};
using Row=array<uint8_t,K>;
int mod(int x){x%=L;return x<0?x+L:x;}
int mpow(int a,int e,int q){a=(a%q+q)%q;int z=1;while(e){if(e&1)z=z*a%q;a=a*a%q;e>>=1;}return z;}
int vp(int x,int p){x=abs(x);assert(x);int n=0;while(x%p==0){x/=p;n++;}return n;}
Row row(int p,int j){Row r{};int s=0;for(int64_t h=p;h<K;h*=p)s+=j/h+(K-1-j)/h;for(int i=0;i<K;i++)if(i!=j)r[i]=vp(i-j,p)%L;r[j]=mod(-s);return r;}
int theta(int x){int q=L*L;x=(x%q+q)%q;assert(x%L);return mpow(x,L-1,q);}
int fq(int x){int t=theta(x);assert(t%L==1);return (t-1)/L;}
constexpr uint64_t ones(int n){uint64_t r=0;for(int i=0;i<n;i++)r|=1ULL<<(6*i);return r;}
constexpr uint64_t OL=ones(NL),OH=ones(NH);
uint64_t add0(uint64_t a,uint64_t b,uint64_t o){uint64_t z=a+b;return z-L*(((z+(32-L)*o)&(o<<5))>>5);}
uint64_t sub0(uint64_t a,uint64_t b,uint64_t o){uint64_t z=a+L*o-b;return z-L*(((z+(32-L)*o)&(o<<5))>>5);}
struct Key{uint64_t lo=0,hi=0;bool operator==(const Key&b)const{return lo==b.lo&&hi==b.hi;}};
Key add(Key a,Key b){return {add0(a.lo,b.lo,OL),add0(a.hi,b.hi,OH)};}
Key sub(Key a,Key b){return {sub0(a.lo,b.lo,OL),sub0(a.hi,b.hi,OH)};}
struct Hash{size_t operator()(Key x)const{uint64_t z=x.lo^(x.hi+0x9e3779b97f4a7c15ULL+(x.lo<<6)+(x.lo>>2));z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;z*=0x94d049bb133111ebULL;return z^(z>>31);}};
vector<int> groups[2]; int residue_group[L];
struct Opt{Row r;int label;array<Key,2>sig;};vector<Opt> opt[N];
struct Combo{array<Key,2>s;uint32_t code=0;};
vector<Combo> gen(const vector<int>&ids){
 size_t n=1;for(int p:ids)n*=opt[p].size();vector<Combo>out;out.reserve(n);
 auto rec=[&](auto&&self,int j,Combo c)->void{
  if(j==5){out.push_back(c);return;}
  int p=ids[j];for(int v=0;v<(int)opt[p].size();v++){
   Combo d=c;d.code|=uint32_t(v)<<(6*j);for(int g=0;g<2;g++)d.s[g]=add(c.s[g],opt[p][v].sig[g]);self(self,j+1,d);
  }
 };rec(rec,0,Combo{});assert(out.size()==n);return out;
}
void decode(array<int,N>&c,const vector<int>&ids,uint32_t code){for(int j=0;j<5;j++)c[ids[j]]=(code>>(6*j))&63;}
string key(const array<int,N>&c){string z;for(int p=0;p<N;p++){if(p)z+=",";z+=to_string(P[p])+":"+to_string(opt[p][c[p]].label);}return z;}
struct Target{int type,param,g;Key sig;};
vector<Target> targets;
long long sampled=0,offroot=0,full=0;set<string> results,rejected;
void inspect(const Combo&a,const Combo&b,const vector<int>&A,const vector<int>&B,const Target&t,int iq){
 sampled++;array<int,N>c{};decode(c,A,a.code);decode(c,B,b.code);
 // Reject hash collisions using the unsampled residue group first. The final
 // acceptance is separately rechecked in the multiplicative unit group.
 auto ch=[&](int i){int x=0;for(int p=0;p<N;p++)if(p!=iq)x+=fq(P[p])*opt[p][c[p]].r[i];return mod(x);};
 int rr=0;if(!t.type)while((rr-t.param)%L==0)rr++;
 int base=ch(rr);
 for(int side=0;side<2;side++)for(int i:groups[side? t.g:1-t.g]){
  if(!t.type&&(i-t.param)%L==0)continue;
  int want=t.type?mod(-t.param*(i-rr)):mod(fq(i-t.param)-fq(rr-t.param));
  if(mod(ch(i)-base)!=want)return;
 }
 int v[K];const int q=L*L;
 for(int i=0;i<K;i++){
  int z=1;for(int p=0;p<N;p++)if(p!=iq)z=z*mpow(P[p],(L-1)*opt[p][c[p]].r[i],q)%q;
  v[i]=z;
 }
 if(t.type==1){
  int u=t.param;for(int i=0;i<K;i++)if(v[i]!=v[0]*theta(1+L*u*i)%q)return;
  offroot++;full++;results.insert("INF:"+to_string(u)+":"+key(c));return;
 }
 int j=t.param,ref=0;while((ref-j)%L==0)ref++;
 for(int i=0;i<K;i++)if((i-j)%L && v[i]*theta(ref-j)%q!=v[ref]*theta(i-j)%q)return;
 int h=0;while(h<(int)opt[iq].size()&&opt[iq][h].r!=row(L,j))h++;assert(h<(int)opt[iq].size());c[iq]=h;offroot++;
 bool ok=true;
 for(int i=0;i<K;i++)if(i!=j){
  int d=i-j,n=vp(d,L);for(int z=0;z<n;z++)d/=L;assert(opt[iq][h].r[i]==n);
  if(v[i]*theta(ref-j)%q!=v[ref]*theta(d)%q){ok=false;break;}
 }
 string rec="FIN:"+to_string(j)+":"+key(c);
 if(ok){full++;results.insert(rec);}else rejected.insert(rec);
}
int main(int argc,char**){
 for(uint64_t o:{OL,OH})for(int a=0;a<L;a++)for(int b=0;b<L;b++){
  assert(add0(a*o,b*o,o)==uint64_t((a+b)%L)*o);assert(sub0(a*o,b*o,o)==uint64_t(mod(a-b))*o);
 }
 int iq=-1;for(int i=0;i<N;i++)if(P[i]==L)iq=i;assert(iq>=0);
 // Greedy allocation keeps each residue class together but differs from
 // the parity partition. Reverse each sample to vary every hash projection.
 for(int r=L-1;r>=0;r--){
  int g=groups[0].size()<=groups[1].size()?0:1;residue_group[r]=g;
  for(int i=r;i<K;i+=L)groups[g].push_back(i);
 }
 for(int g=0;g<2;g++)sort(groups[g].rbegin(),groups[g].rend());
 assert(groups[0].size()>=NS+1&&groups[1].size()>=NS+1);
 vector<int>A{0,2,4,6,L==31?9:10},B;
 for(int p=0;p<N;p++)if(p!=iq&&find(A.begin(),A.end(),p)==A.end())B.push_back(p);
 assert(A.size()==5&&B.size()==5&&find(A.begin(),A.end(),iq)==A.end());
 for(int p=0;p<N;p++){
  vector<pair<Row,int>> all{{Row{},-1}};
  for(int j=0;j<K;j++){auto r=row(P[p],j);if(none_of(all.begin(),all.end(),[&](auto &x){return x.first==r;}))all.push_back({r,j});}
  for(auto [r,label]:all){Opt x{};x.r=r;x.label=label;
   if(p!=iq){int w=fq(P[p]);assert(w);for(int g=0;g<2;g++){
    int ref=groups[g][0];for(int t=0;t<NS;t++){
     int z=mod(w*(int(r[groups[g][t+1]])-int(r[ref])));
     if(t<NL)x.sig[g].lo|=uint64_t(z)<<(6*t);else x.sig[g].hi|=uint64_t(z)<<(6*(t-NL));
    }
   }}opt[p].push_back(x);
  }cerr<<P[p]<<":"<<opt[p].size()<<" ";
 }cerr<<"\n";
 for(int j=0;j<K;j++){auto r=row(L,j);assert(r[j]==L-1||r[j]==0);for(int i=0;i<K;i++)if(i!=j)assert(r[i]<=1);}
 for(int type=0;type<2;type++)for(int param=0;param<(type?L:K);param++){
  Target t{};t.type=type;t.param=param;t.g=type?0:1-residue_group[param%L];
  int ref=groups[t.g][0];assert(type||(ref-param)%L);
  for(int i=0;i<NS;i++){
   int index=groups[t.g][i+1];assert(type||(index-param)%L);
   int z;
   if(type)z=fq(1+L*param*index)-fq(1+L*param*ref);
   else z=fq(index-param)-fq(ref-param);
   z=mod(z);
   if(i<NL)t.sig.lo|=uint64_t(z)<<(6*i);else t.sig.hi|=uint64_t(z)<<(6*(i-NL));
  }targets.push_back(t);
 }
 auto left=gen(A),right=gen(B);cerr<<"ell="<<L<<" k="<<K<<" left="<<left.size()<<" right="<<right.size()<<"\n";
 for(int g=0;g<2;g++){
  unordered_multimap<Key,uint32_t,Hash> table;table.reserve(left.size()*2);
  for(uint32_t i=0;i<left.size();i++)table.emplace(left[i].s[g],i);
  vector<const Target*> tg;for(auto &t:targets)if(t.g==g)tg.push_back(&t);
  cerr<<"group="<<g<<" targets="<<tg.size()<<" table ready\n";
  for(size_t n=0;n<right.size();n++){
   for(auto t:tg){auto range=table.equal_range(sub(t->sig,right[n].s[g]));
    for(auto it=range.first;it!=range.second;it++)inspect(left[it->second],right[n],A,B,*t,iq);
   }
   if((n+1)%2000000==0)cerr<<"group="<<g<<" right="<<n+1<<" sampled="<<sampled<<" full="<<full<<"\n";
  }
 }
 if(argc>1){for(auto&s:results)cout<<"RESULT "<<s<<"\n";for(auto&s:rejected)cout<<"REJECT "<<s<<"\n";}
 cout<<"k="<<K<<" ell="<<L<<" left="<<left.size()<<" right="<<right.size()<<" sampled="<<sampled<<" offroot="<<offroot<<" full="<<full<<" unique="<<results.size()<<" rejected="<<rejected.size()<<"\n";
 set<string> expected;array<int,N>c{};expected.insert("INF:0:"+key(c));
 for(int j=0;j<K;j++){
  for(int p=0;p<N;p++){auto r=row(P[p],j);int h=0;while(h<(int)opt[p].size()&&opt[p][h].r!=r)h++;assert(h<(int)opt[p].size());c[p]=h;}
  expected.insert("FIN:"+to_string(j)+":"+key(c));
 }
 cerr<<"expected="<<expected.size()<<" missing=";int n=0;for(auto&s:expected)if(!results.count(s)){n++;cerr<<s<<" ";}cerr<<" ("<<n<<") extras=";
 n=0;for(auto&s:results)if(!expected.count(s)){n++;cerr<<s<<" ";}cerr<<" ("<<n<<")\n";
 assert(results==expected);
}
