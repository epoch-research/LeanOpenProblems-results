// Exhaustive local character sieve, k=35,36,37 and ell=11.
// The first prime Q=23 is smaller than k. Its repeated residue classes
// provide 12 periodicity equations, with at most one exceptional pair.
// Compile with c++ -O3 -std=c++17 -DTEST_K=35 Submission/Erdos672Periodic11.cpp -o /tmp/e672period11
// Run: /tmp/e672period11 [--list]
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>
#include <chrono>
using namespace std;
#ifndef TEST_K
#define TEST_K 35
#endif
static_assert(TEST_K>=35 && TEST_K<=37, "supported lengths are 35,36,37");
constexpr int K=TEST_K, L=11, NP=11, Q=23, Q2=67, P[NP]={2,3,5,7,11,13,17,19,23,29,31};
// In the first field all primes except Q are visible. The two products are
// 15,116,544 and 17,235,504, respectively.
constexpr int A[5]={3,4,5,6,10}; // 7,11,13,17,31
constexpr int B[5]={0,1,2,7,9};  // 2,3,5,19,29
using Row=array<uint8_t,K>;
int mod(int x){x%=L;return x<0?x+L:x;}
int vp(int x,int p){x=abs(x);assert(x>0);int e=0;while(x%p==0){x/=p;e++;}return e;}
Row row(int p,int j){Row r{};int s=0;for(int i=0;i<K;i++)if(i!=j){r[i]=vp(i-j,p)%L;s+=r[i];}r[j]=mod(-s);return r;}
vector<int> logs(int q,int g){vector<int> c(q,-1);int x=1;for(int j=0;j<q-1;j++){assert(c[x]==-1);c[x]=j%L;x=x*g%q;}assert(x==1);return c;}
// 12 independent five-bit lanes. Every operand lane is a digit in 0..10.
constexpr uint64_t ONES=[](){uint64_t x=0;for(int i=0;i<12;i++)x|=1ULL<<(5*i);return x;}();
constexpr uint64_t HIGH=ONES<<4, LOW30=(1ULL<<30)-1;
uint64_t add11(uint64_t a,uint64_t b){auto x=a+b;return x-11*(((x+5*ONES)&HIGH)>>4);}
uint64_t sub11(uint64_t a,uint64_t b){auto x=a+11*ONES-b;return x-11*(((x+5*ONES)&HIGH)>>4);}
uint64_t neg11(uint64_t a){return sub11(0,a);}
uint32_t six(uint64_t v,int shift){v>>=shift;uint32_t x=0;for(int j=0;j<6;j++){x=x*11+(v&31);v>>=5;}return x;}
int nzpos(uint64_t v){
 // Return -2 if 2 or more nonzero lanes, -1 if none, otherwise the lane.
 uint64_t mask=(v|(v>>1)|(v>>2)|(v>>3))&ONES;
 if(!mask)return -1;
 if(mask&(mask-1))return -2;
 return __builtin_ctzll(mask)/5;
}
constexpr int BUCKETS=1771561; // 11^6
struct Opt{Row r{};uint64_t mask=0, diff=0;int label=-1;};
vector<Opt> opt[NP];
struct Combo{uint64_t diff;uint32_t code;};
vector<Combo> build(const int ids[5]){
 vector<Combo> out;size_t size=1;for(int j=0;j<5;j++)size*=opt[ids[j]].size();out.reserve(size);
 auto rec=[&](auto&&self,int at,uint64_t v,uint32_t code)->void{
  if(at==5){out.push_back({v,code});return;}
  auto &o=opt[ids[at]];for(int j=0;j<(int)o.size();j++)self(self,at+1,add11(v,o[j].diff),code|(uint32_t(j)<<(6*at)));
 };rec(rec,0,0,0);assert(out.size()==size);return out;
}
void decode(array<int,NP>&ch,const int ids[5],uint32_t code){for(int j=0;j<5;j++)ch[ids[j]]=(code>>(6*j))&63;}
int countn=0;
array<vector<int>,2> lg;
// An ordinary good-field condition, no restriction on the chosen t.
bool good67(const array<int,NP>&ch){
 int v[K]={};for(int pi=0;pi<NP;pi++)for(int i=0;i<K;i++)v[i]=mod(v[i]+lg[1][P[pi]]*opt[pi][ch[pi]].r[i]);
 bool flat=true;for(int i=1;i<K;i++)if(v[i]!=v[0]){flat=false;break;}if(flat)return true;
 for(int t=0;t<Q2;t++){
  int zero=-1;for(int i=0;i<K;i++)if((t+i)%Q2==0)zero=i;
  int ref=zero==0?1:0;
  bool ok=true;for(int i=0;i<K;i++)if(i!=zero && mod(v[i]-v[ref])!=mod(lg[1][(t+i)%Q2]-lg[1][(t+ref)%Q2])){ok=false;break;}
  if(ok)return true;
 }return false;
}
uint64_t anchormask(const array<int,NP>&ch){uint64_t m=(1ULL<<K)-1;for(int pi=0;pi<NP;pi++)m&=opt[pi][ch[pi]].mask;return m;}
string key(const array<int,NP>&ch){string s;for(int p=0;p<NP;p++){if(p)s+=",";s+=to_string(P[p])+":"+to_string(opt[p][ch[p]].label);}return s;}
long long periodic=0,matched=0,extensions=0,pass=0,mixed=0,pass11=0,mixed11=0;
set<string> first, survivors, survivors11, mixed_set;
bool verbose=false;
int powmod(int a,int e,int m){int x=1;while(e){if(e&1)x=x*a%m;a=a*a%m;e>>=1;}return x;}
// If the other ten rows form a complete boundary profile at j, the 11-row
// gives v_11(T_j)>=2.  Hence for every 11-unit offset, T_i/d = i-j mod 121.
// Equality of tenth powers is the necessary 11-adic unit condition.
bool ramified11(const array<int,NP>&ch,int j){
 if(j<0)return true; // the only such extension is the zero array
 assert(opt[4][ch[4]].r[j]>=2);
 int common=-1;
 for(int i=0;i<K;i++)if((i-j)%11!=0){
  assert(opt[4][ch[4]].r[i]==0);
  int a=1;for(int p=0;p<NP;p++)if(P[p]!=11)a=a*powmod(P[p],opt[p][ch[p]].r[i],121)%121;
  int u=(i-j+121)%121;
  int val=powmod(a*powmod(u,109,121)%121,10,121);
  if(common<0)common=val;else if(val!=common)return false;
 }return true;
}
void check_pair(const Combo&a,const Combo&b,int bad){
 periodic++;
 array<int,NP> ch{};decode(ch,A,a.code);decode(ch,B,b.code);
 int v[K]={};for(int pi=0;pi<NP;pi++)if(P[pi]!=Q)for(int i=0;i<K;i++)v[i]=mod(v[i]+lg[0][P[pi]%Q]*opt[pi][ch[pi]].r[i]);
 // bad>=0 fixes the only possible branch residue. With no mismatches,
 // every z in F_23, plus infinity, is considered.
 for(int z=0;z<=Q;z++){
  if(bad>=0&&z!=bad)continue;
  int ref=0;while(z<Q && ref%Q==z)ref++;
  bool ok=true;
  for(int i=0;i<K;i++){
   if(z<Q&&i%Q==z)continue;
   int rhs=z==Q?0:mod(lg[0][(i-z+Q)%Q]-lg[0][(ref-z+Q)%Q]);
   if(mod(v[i]-v[ref])!=rhs){ok=false;break;}
  }
  if(!ok)continue;
  matched++;first.insert(to_string(z)+":"+key(ch));
  // Identify a *complete* common boundary among the ten visible rows.
  // If no such j exists then all visible rows must be zero and z=infinity.
  int center=-1,ncenter=0;
  for(int h=0;h<K;h++){
   bool same=true;for(int p=0;p<NP;p++)if(P[p]!=Q&&opt[p][ch[p]].r!=row(P[p],h)){same=false;break;}
   if(same){center=h;ncenter++;}
  }
  if(!ncenter){for(int p=0;p<NP;p++)if(P[p]!=Q)assert(opt[p][ch[p]].r==Row{});assert(z==Q);}
  else {assert(ncenter==1 && z==center%Q);assert(opt[4][ch[4]].r[center]>=2);}
  // z=infinity forces the Q-row to be zero. Otherwise all nonzero row
  // entries must occur in residue z. A zero Q-row at finite z is possible
  // only when the branch class occurs once (two terms q apart cannot both
  // have q-valuations divisible by ell>1).
  for(int j=0;j<(int)opt[8].size();j++){
   const auto&r=opt[8][j].r;bool zero=true,okrow=true;
   for(int i=0;i<K;i++)if(r[i]){zero=false;if(z==Q||i%Q!=z)okrow=false;}
   if(!okrow)continue;
   if(z<Q&&zero&&z+Q<K)continue;
   if(z==Q&&!zero)continue;
   ch[8]=j;extensions++;
   if(ramified11(ch,center)){
    pass11++;survivors11.insert(key(ch));if(!anchormask(ch))mixed11++;
   }
   if(!good67(ch))continue;
   pass++;auto s=key(ch);survivors.insert(s);
   if(!anchormask(ch)){mixed++;mixed_set.insert(s);}
  }
  ch[8]=0;
 }
}
int main(int argc,char**){
 verbose=argc>1;
 for(int a=0;a<L;a++)for(int b=0;b<L;b++){
  auto aa=uint64_t(a)*ONES,bb=uint64_t(b)*ONES;
  assert(add11(aa,bb)==uint64_t((a+b)%L)*ONES);
  assert(sub11(aa,bb)==uint64_t(mod(a-b))*ONES);
 }
 lg[0]=logs(Q,5);lg[1]=logs(Q2,2);
 const uint64_t all=(1ULL<<K)-1;
 for(int pi=0;pi<NP;pi++){
  vector<pair<Row,int>> distinct{{Row{},-1}};
  for(int j=0;j<K;j++){Row r=row(P[pi],j);if(none_of(distinct.begin(),distinct.end(),[&](auto&x){return x.first==r;}))distinct.push_back({r,j});}
  for(auto [r,j]:distinct){Opt o;o.r=r;o.label=j;o.mask=r==Row{}?all:0;
   for(int h=0;h<K;h++)if(r==row(P[pi],h))o.mask|=1ULL<<h;
   if(P[pi]!=Q)for(int h=0;h<12;h++)o.diff|=uint64_t(mod(lg[0][P[pi]%Q]*(int(r[h])-int(r[h+Q]))))<<(5*h);
   opt[pi].push_back(o);
  }
  cerr<<P[pi]<<":"<<opt[pi].size()<<" ";
 }cerr<<"\n";
 auto left=build(A),right=build(B);cerr<<"left="<<left.size()<<" right="<<right.size()<<"\n";
 // Two complete CSR hash tables indexed by exact six-digit base-11 keys.
 // One wrong position cannot occur in both halves, hence every vector with
 // at most one error occurs in at least one table.
 vector<uint32_t> start0(BUCKETS+1),start1(BUCKETS+1);
 for(auto&a:left){start0[six(a.diff,0)+1]++;start1[six(a.diff,30)+1]++;}
 for(int i=1;i<=BUCKETS;i++){start0[i]+=start0[i-1];start1[i]+=start1[i-1];}
 vector<uint32_t> order0(left.size()),order1(left.size());
 auto next0=start0,next1=start1;
 for(uint32_t i=0;i<left.size();i++){auto v=left[i].diff;order0[next0[six(v,0)]++]=i;order1[next1[six(v,30)]++]=i;}
 cerr<<"tables built\n";
 for(size_t i=0;i<right.size();i++){
  auto &b=right[i];auto neg=neg11(b.diff);
  int key0=six(neg,0),key1=six(neg,30);
  for(uint32_t h=start0[key0];h<start0[key0+1];h++){
   auto&a=left[order0[h]];int bad=nzpos(add11(a.diff,b.diff));if(bad!=-2)check_pair(a,b,bad);
  }
  for(uint32_t h=start1[key1];h<start1[key1+1];h++){
   auto&a=left[order1[h]];uint64_t d=add11(a.diff,b.diff);
   // If the first half also matches, this pair was already visited above.
   if(!(d&LOW30))continue;
   int bad=nzpos(d);if(bad!=-2)check_pair(a,b,bad);
  }
  if((i+1)%1000000==0)cerr<<"right processed="<<(i+1)<<" periodic="<<periodic<<" field23="<<matched<<" ext="<<extensions<<" both="<<pass<<"\n";
 }
 if(verbose){for(auto&s:first)cout<<"FIRST "<<s<<"\n";for(auto&s:survivors11)cout<<"FINAL11 "<<s<<"\n";for(auto&s:survivors)cout<<"FINAL67 "<<s<<"\n";}
 cout<<"k="<<K<<" ell="<<L<<" left="<<left.size()<<" right="<<right.size()<<" periodic="<<periodic<<" first23="<<matched<<" first23unique="<<first.size()<<" extensions="<<extensions<<" pass67="<<pass<<" unique="<<survivors.size()<<" mixed="<<mixed<<" mixedunique="<<mixed_set.size()<<" pass11="<<pass11<<" unique11="<<survivors11.size()<<" mixed11="<<mixed11<<"\n";
 for(auto&s:mixed_set)cout<<"MIXED "<<s<<"\n";
 set<string> expected;array<int,NP> ch{};expected.insert(key(ch));
 for(int j=0;j<K;j++){
  for(int p=0;p<NP;p++){
   Row r=row(P[p],j);int h=0;while(h<(int)opt[p].size()&&opt[p][h].r!=r)h++;
   assert(h<(int)opt[p].size());ch[p]=h;
  }expected.insert(key(ch));
 }
 assert(expected.size()==K+1 && survivors==expected && mixed==0);
 assert(survivors11==expected && mixed11==0);
 set<string> expected_first;ch.fill(0);expected_first.insert(to_string(Q)+":"+key(ch));
 for(int j=0;j<K;j++){
  for(int p=0;p<NP;p++){
   Row r=P[p]==Q?Row{}:row(P[p],j);int h=0;
   while(h<(int)opt[p].size()&&opt[p][h].r!=r)h++;
   assert(h<(int)opt[p].size());ch[p]=h;
  }expected_first.insert(to_string(j%Q)+":"+key(ch));
 }
 assert(expected_first.size()==K+1 && first==expected_first);
}
