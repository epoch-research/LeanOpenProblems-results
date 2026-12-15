// INDEPENDENT Q_43 sieve: different prime split and index samples,
// byte lanes, and a direct multiplicative unit check for each join hit.
// The prime 19 is invisible; enumerate all 10 other p-row choices.
// Branch and nonbranch projective parameters and infinity are included.
// All join hits are checked on every index, independent of the sample.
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
static_assert(TEST_K>=35 && TEST_K<=37);
constexpr int K=TEST_K,L=43,N=10,NS=15,NL=8,NH=7;
constexpr int P[N]={2,3,5,7,11,13,17,23,29,31};
int mod(int x){x%=L;return x<0?x+L:x;}
int pw(int a,int e,int q){a=(a%q+q)%q;int64_t z=1;while(e){if(e&1)z=z*a%q;a=int64_t(a)*a%q;e>>=1;}return z;}
int vp(int x,int p){x=abs(x);assert(x);int z=0;while(x%p==0){x/=p;z++;}return z;}
using Row=array<uint8_t,K>;
Row row(int p,int j){Row r{};int s=0;for(int i=0;i<K;i++)if(i!=j){r[i]=vp(i-j,p)%L;s+=r[i];}r[j]=mod(-s);return r;}
int fq(int x){int q=L*L;x=(x%q+q)%q;assert(x%L);int z=pw(x,L-1,q);assert(z%L==1);return (z-1)/L;}
constexpr uint64_t ones(int n){uint64_t r=0;for(int i=0;i<n;i++)r|=1ULL<<(8*i);return r;}
constexpr uint64_t OL=ones(NL),OH=ones(NH);
uint64_t add0(uint64_t a,uint64_t b,uint64_t o){uint64_t z=a+b;return z-L*(((z+(128-L)*o)&(o<<7))>>7);}
uint64_t sub0(uint64_t a,uint64_t b,uint64_t o){uint64_t z=a+L*o-b;return z-L*(((z+(128-L)*o)&(o<<7))>>7);}
struct Key{uint64_t lo=0,hi=0;bool operator==(const Key&b)const{return lo==b.lo&&hi==b.hi;}};
Key add(Key a,Key b){return {add0(a.lo,b.lo,OL),add0(a.hi,b.hi,OH)};}
Key sub(Key a,Key b){return {sub0(a.lo,b.lo,OL),sub0(a.hi,b.hi,OH)};}
struct Hash{size_t operator()(Key x)const{uint64_t z=x.lo^(x.hi+0x9e3779b97f4a7c15ULL+(x.lo<<6)+(x.lo>>2));z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;z*=0x94d049bb133111ebULL;return z^(z>>31);}};
struct Opt{Row r;int label;array<Key,2>sig;};vector<Opt> opt[N];
struct Combo{array<Key,2>s;uint32_t code=0;};
vector<Combo> gen(const vector<int>&ids,int nkeys){
 size_t n=1;for(int p:ids)n*=opt[p].size();vector<Combo>out;out.reserve(n);
 auto rec=[&](auto&&self,int j,Combo c)->void{if(j==5){out.push_back(c);return;}int p=ids[j];for(int v=0;v<(int)opt[p].size();v++){Combo d=c;d.code|=uint32_t(v)<<(6*j);for(int g=0;g<nkeys;g++)d.s[g]=add(c.s[g],opt[p][v].sig[g]);self(self,j+1,d);}};
 rec(rec,0,Combo{});assert(out.size()==n);return out;
}
void decode(array<int,N>&c,const vector<int>&ids,uint32_t code){for(int j=0;j<5;j++)c[ids[j]]=(code>>(6*j))&63;}
string desc(const array<int,N>&c){string z;for(int p=0;p<N;p++){if(p)z+=",";z+=to_string(P[p])+":"+to_string(opt[p][c[p]].label);}return z;}
Key makekey(const array<int,NS>&v){Key x{};for(int i=0;i<NS;i++){int u=mod(v[i]);if(i<NL)x.lo|=uint64_t(u)<<(8*i);else x.hi|=uint64_t(u)<<(8*(i-NL));}return x;}
vector<int> groups[2];
void setup_branch(){
 for(int g=0;g<2;g++){
  vector<int> a;for(int i=0;i<K;i++)if((i>=17)==g)a.push_back(i);
  groups[g].clear();for(int i=0;i<14;i++)groups[g].push_back(a[i]);groups[g].push_back(a[a.size()-2]);groups[g].push_back(a.back());assert(groups[g].size()==16);
 }
 for(int pi=0;pi<N;pi++){int w=fq(P[pi]);for(auto &x:opt[pi])for(int g=0;g<2;g++){
  array<int,NS> v{};int ref=groups[g][0];for(int t=0;t<NS;t++)v[t]=w*(int(x.r[groups[g][t+1]])-int(x.r[ref]));x.sig[g]=makekey(v);
 }}
}
struct Target{int j,g;Key sig;};
vector<Target> get_branch_targets(){vector<Target> out;for(int j=0;j<K;j++){
 int g=(j<17)?1:0,ref=groups[g][0];assert(ref!=j);array<int,NS>v{};
 for(int t=0;t<NS;t++){int i=groups[g][t+1];assert(i!=j);v[t]=fq(i-j)-fq(ref-j);}out.push_back({j,g,makekey(v)});
 }return out;}
// Finite nonbranch direction w_i=1/(i-z); infinity direction w_i=i.
// Eliminate the constant and slope using indices 18,19; sample 20,...,34.
void setup_nobranch(int z){
 array<int,K>w{};for(int i=0;i<K;i++)w[i]=z<0?i:pw(mod(i-z),L-2,L);
 int winv=pw(mod(w[19]-w[18]),L-2,L);assert(mod((w[19]-w[18])*winv)==1);
 for(int pi=0;pi<N;pi++){int c=fq(P[pi]);for(auto &x:opt[pi]){array<int,NS>v{};
  for(int t=0;t<NS;t++){int i=t+20,lambda=mod((w[i]-w[18])*winv);v[t]=c*(int(x.r[i])-int(x.r[18])-lambda*(int(x.r[19])-int(x.r[18])));}
  x.sig[0]=makekey(v);
 }}
}
Key target_nobranch(int z){
 array<int,NS>v{};if(z<0)return makekey(v);
 int w0=pw(mod(18-z),L-2,L),w1=pw(mod(19-z),L-2,L),winv=pw(mod(w1-w0),L-2,L),f0=fq(18-z),f1=fq(19-z);
 for(int t=0;t<NS;t++){int i=t+20,w=pw(mod(i-z),L-2,L),lambda=mod((w-w0)*winv);v[t]=fq(i-z)-f0-lambda*(f1-f0);}return makekey(v);
}
// Independently verify multiplicative relations modulo 43^2. First form
// the actual coefficient residue at every index, excluding invisible 19.
int verify(array<int,N> c,int z,bool branch){
 const int q=L*L; int a[K],th[K],v[K];
 for(int i=0;i<K;i++){
  int64_t prod=1;for(int p=0;p<N;p++)prod=prod*pw(P[p],opt[p][c[p]].r[i],q)%q;
  a[i]=prod;th[i]=pw(a[i],L-1,q);v[i]=(th[i]-1)/L;
 }
 if(branch){
  int j=z,ref=j==0?1:0,rr=pw(ref-j,L-1,q);
  for(int i=0;i<K;i++)if(i!=j){int ri=pw(i-j,L-1,q);if(int64_t(th[i])*rr%q!=int64_t(th[ref])*ri%q)return -1;}
  return 0;
 }
 array<int,K>w{},b{};for(int i=0;i<K;i++){w[i]=z<0?i:pw(mod(i-z),L-2,L);b[i]=z<0?0:fq(i-z);}
 int lambda=mod((v[1]-v[0]-b[1]+b[0])*pw(mod(w[1]-w[0]),L-2,L));
 int u=mod(-lambda),ref=z<0?1:-z+L*u;if(z<0)ref=1;
 int tref=pw(ref,L-1,q);
 for(int i=0;i<K;i++){
  int x=z<0?1+L*u*i:i-z+L*u;int ti=pw(x,L-1,q);
  if(int64_t(th[i])*tref%q!=int64_t(th[0])*ti%q)return -1;
 }
 return lambda;
}
int main(int argc,char**argv){
 for(uint64_t o:{OL,OH})for(int a=0;a<L;a++)for(int b=0;b<L;b++){
  assert(add0(a*o,b*o,o)==uint64_t((a+b)%L)*o);assert(sub0(a*o,b*o,o)==uint64_t(mod(a-b))*o);
 }
 assert(fq(19)==0);for(int p=0;p<N;p++){
  assert(fq(P[p]));vector<pair<Row,int>> all{{Row{},-1}};
  for(int j=0;j<K;j++){auto r=row(P[p],j);if(none_of(all.begin(),all.end(),[&](auto &x){return x.first==r;}))all.push_back({r,j});}
  for(auto [r,label]:all){Opt x{};x.r=r;x.label=label;opt[p].push_back(x);}cerr<<P[p]<<":"<<opt[p].size()<<" ";
 }cerr<<"\n";
 vector<int>A{0,1,2,3,9},B{4,5,6,7,8};set<string> expected;
 for(int j=-1;j<K;j++){array<int,N>c{};for(int p=0;p<N;p++){auto r=j<0?Row{}:row(P[p],j);int h=0;while(h<(int)opt[p].size()&&opt[p][h].r!=r)h++;assert(h<(int)opt[p].size());c[p]=h;}expected.insert(desc(c));}
 cerr<<"expected projected profiles="<<expected.size()<<"\n";
 setup_branch();auto targets=get_branch_targets();auto left=gen(A,2),right=gen(B,2);cerr<<"left="<<left.size()<<" right="<<right.size()<<"\n";
 set<string> profiles;long long sampled=0,checked=0;vector<string> records;
 for(int g=0;g<2;g++){
  unordered_multimap<Key,uint32_t,Hash> table;table.max_load_factor(.8);table.reserve(left.size());for(uint32_t i=0;i<left.size();i++)table.emplace(left[i].s[g],i);
  vector<Target> tg;for(auto t:targets)if(t.g==g)tg.push_back(t);cerr<<"branch group="<<g<<" targets="<<tg.size()<<" table="<<table.size()<<"\n";
  #pragma omp parallel for schedule(dynamic)
  for(int ti=0;ti<(int)tg.size();ti++){
   auto t=tg[ti];long long n=0,cnt=0;vector<string> rec;auto &tab=static_cast<const decltype(table)&>(table);
   for(auto &r:right){auto range=tab.equal_range(sub(t.sig,r.s[g]));for(auto it=range.first;it!=range.second;it++){
    n++;array<int,N> c{};decode(c,A,left[it->second].code);decode(c,B,r.code);if(verify(c,t.j,true)>=0){cnt++;rec.push_back("BRANCH "+to_string(t.j)+" "+desc(c));}
   }}
   #pragma omp critical
   {sampled+=n;checked+=cnt;records.insert(records.end(),rec.begin(),rec.end());cerr<<"branch j="<<t.j<<" hits="<<n<<" full="<<cnt<<"\n";}
  }
 }
 for(auto&s:records){auto pos=s.find(' ',7);profiles.insert(s.substr(pos+1));}
 cout<<"BRANCH sampled="<<sampled<<" full="<<checked<<" distinct="<<profiles.size()<<endl;
 for(auto&s:profiles)if(!expected.count(s))cout<<"EXTRA_BRANCH "<<s<<"\n";
 assert(profiles.size()>=K);
 left.clear();left.shrink_to_fit();right.clear();right.shrink_to_fit();
 for(int z=-1;z<L;z++){
  if(z>=0&&z<K)continue;
  setup_nobranch(z);Key target=target_nobranch(z);auto LL=gen(A,1),RR=gen(B,1);
  unordered_multimap<Key,uint32_t,Hash> table;table.max_load_factor(.8);table.reserve(LL.size());for(uint32_t i=0;i<LL.size();i++)table.emplace(LL[i].s[0],i);
  long long hit=0,full=0;vector<string> rec;auto &tab=static_cast<const decltype(table)&>(table);
  #pragma omp parallel
  {
   long long nh=0,nf=0;vector<string> local;
   #pragma omp for schedule(static)
   for(size_t ri=0;ri<RR.size();ri++){auto &r=RR[ri];auto range=tab.equal_range(sub(target,r.s[0]));for(auto it=range.first;it!=range.second;it++){
    nh++;array<int,N> c{};decode(c,A,LL[it->second].code);decode(c,B,r.code);int sl=verify(c,z,false);if(sl>=0){nf++;local.push_back("NONBRANCH "+to_string(z)+" slope="+to_string(sl)+" "+desc(c));}
   }}
   #pragma omp critical
   {hit+=nh;full+=nf;rec.insert(rec.end(),local.begin(),local.end());}
  }
  cout<<"NONBRANCH z="<<z<<" sampled="<<hit<<" full="<<full<<endl;
  for(auto&s:rec){records.push_back(s);auto pos=s.find(' ',s.find("slope="));profiles.insert(s.substr(pos+1));}
 }
 cout<<"ALL distinct="<<profiles.size()<<" expected="<<expected.size()<<endl;
 for(auto&s:expected)if(!profiles.count(s))cout<<"MISSING "<<s<<"\n";
 for(auto&s:profiles)if(!expected.count(s))cout<<"EXTRA "<<s<<"\n";
 sort(records.begin(),records.end());if(argc>1)for(auto&s:records)cout<<"RECORD "<<s<<"\n";
 if(profiles!=expected)return 1;
 return 0;
}
