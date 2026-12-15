// Independent exact meet-in-the-middle audit of the square character sieve.
// Compile and run, e.g.:
//   c++ -O3 -std=c++17 -DTEST_K=35 Submission/Erdos672GeometrySquareSieve.cpp -o /tmp/e672geo
//   /tmp/e672geo
// Supported lengths: 35,...,41.  See Erdos672Geometry.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
#ifndef TEST_K
#define TEST_K 35
#endif
constexpr int K=TEST_K, MAXP=15, NQ=3;
static_assert(K>=35 && K<=41,"supported k is 35 through 41");
constexpr uint64_t ALL=(1ULL<<K)-1;

bool prime(int n){
  if(n<2)return false;
  for(int d=2;d*d<=n;d++)if(n%d==0)return false;
  return true;
}
int vp(int n,int p){
  n=abs(n);assert(n);int e=0;while(n%p==0){n/=p;e++;}return e;
}
int power(int a,int e,int q){
  int z=1;while(e){if(e&1)z=z*a%q;a=a*a%q;e>>=1;}return z;
}
uint64_t normalize(uint64_t x){return x&1?x^ALL:x;}
uint64_t deep(int p,int j){
  uint64_t r=0;int parity=0;
  for(int i=0;i<K;i++)if(i!=j){int b=vp(i-j,p)&1;parity^=b;if(b)r|=1ULL<<i;}
  if(parity)r|=1ULL<<j;
  return r;
}
struct Opt{uint64_t row,anchors;};
struct Combo{uint64_t sig=0,anchors=ALL;array<uint8_t,MAXP> pick{};};
vector<int> primes, visible, hidden, leftids, rightids;
vector<Opt> opts[MAXP];
int Q[NQ],weight[NQ][MAXP];
vector<uint64_t> targets[NQ];
unordered_set<uint64_t> targetset[NQ];

void build(const vector<int>& ids,int t,Combo c,vector<Combo>& out){
  if(t==(int)ids.size()){out.push_back(c);return;}
  int pi=ids[t];
  for(int j=0;j<(int)opts[pi].size();j++){
    Combo d=c;d.pick[pi]=j;d.anchors&=opts[pi][j].anchors;
    if(weight[0][pi])d.sig^=normalize(opts[pi][j].row);
    build(ids,t+1,d,out);
  }
}
array<uint64_t,NQ> signatures(const Combo& c,const vector<int>& ids){
  array<uint64_t,NQ> out{};
  for(int qi=0;qi<NQ;qi++)for(int pi:ids)if(weight[qi][pi])
    out[qi]^=normalize(opts[pi][c.pick[pi]].row);
  return out;
}
// Independent direct Legendre-symbol test for a full selected array.
bool direct(const array<uint8_t,MAXP>& pick,int q){
  int chars[K];
  for(int i=0;i<K;i++){
    int a=1;
    for(int pi=0;pi<(int)primes.size();pi++)if(opts[pi][pick[pi]].row&(1ULL<<i))
      a=a*primes[pi]%q;
    chars[i]=power(a,(q-1)/2,q);
  }
  for(int t=0;t<=q;t++){
    int signs[K],ref=-1;
    for(int i=0;i<K;i++){
      signs[i]=(t==q?1:power((t+i)%q,(q-1)/2,q));
      if(signs[i] && ref<0)ref=i;
    }
    assert(ref>=0);bool ok=true;
    for(int i=0;i<K;i++)if(signs[i] && chars[i]*signs[ref]%q!=chars[ref]*signs[i]%q){ok=false;break;}
    if(ok)return true;
  }
  return false;
}

int main(){
  for(int p=2;p<K;p++)if(prime(p))primes.push_back(p);
  assert(primes.size()<=MAXP);
  if(K<=37){Q[0]=37;Q[1]=41;Q[2]=43;}
  else {Q[0]=41;Q[1]=43;Q[2]=47;}
  for(int qi=0;qi<NQ;qi++)assert(Q[qi]>=K && prime(Q[qi]));
  for(int pi=0;pi<(int)primes.size();pi++){
    map<uint64_t,uint64_t> rows;rows[0]=ALL;
    for(int j=0;j<K;j++){
      uint64_t r=deep(primes[pi],j);
      if(r)rows[r]|=1ULL<<j;
    }
    for(auto [r,anchors]:rows)opts[pi].push_back({r,anchors});
  }
  for(int qi=0;qi<NQ;qi++){
    int q=Q[qi];
    for(int pi=0;pi<(int)primes.size();pi++)
      weight[qi][pi]=power(primes[pi],(q-1)/2,q)==q-1;
    set<uint64_t> profiles{0};  // d=0 modulo q
    for(int t=0;t<q;t++){
      uint64_t b=0;int zero=-1;
      for(int i=0;i<K;i++){
        int x=(t+i)%q;
        if(!x){assert(zero<0);zero=i;}
        else if(power(x,(q-1)/2,q)==q-1)b|=1ULL<<i;
      }
      profiles.insert(normalize(b));
      if(zero>=0)profiles.insert(normalize(b^(1ULL<<zero)));
    }
    targets[qi].assign(profiles.begin(),profiles.end());
    targetset[qi].insert(profiles.begin(),profiles.end());
    assert((int)profiles.size()==q+K+1);
  }
  for(int pi=0;pi<(int)primes.size();pi++)
    (weight[0][pi]?visible:hidden).push_back(pi);
  // Balance the two visible sides.  The Python audit uses a different split.
  int best=-1;double delta=1e100;
  for(int mask=1;mask<(1<<(int)visible.size())-1;mask++){
    double l=0,r=0;
    for(int t=0;t<(int)visible.size();t++)
      (mask&(1<<t)?l:r)+=log(double(opts[visible[t]].size()));
    if(abs(l-r)<delta){delta=abs(l-r);best=mask;}
  }
  assert(best>=0);
  for(int t=0;t<(int)visible.size();t++)
    (best&(1<<t)?leftids:rightids).push_back(visible[t]);
  vector<Combo>L,R,H;
  build(leftids,0,Combo{},L);build(rightids,0,Combo{},R);build(hidden,0,Combo{},H);
  unordered_multimap<uint64_t,int> table;
  table.reserve(2*L.size());
  for(int i=0;i<(int)L.size();i++)table.emplace(L[i].sig,i);
  vector<Combo> matches;
  for(const auto& r:R)for(uint64_t t:targets[0]){
    auto range=table.equal_range(r.sig^t);
    for(auto it=range.first;it!=range.second;it++){
      const auto& l=L[it->second];Combo c;c.anchors=l.anchors&r.anchors;c.pick=l.pick;
      for(int pi:rightids)c.pick[pi]=r.pick[pi];
      matches.push_back(c);
    }
  }
  const int exp_visible[]={1028,1060,790,110,106,98,88};
  const int exp_hidden[]={23760,17024,17472,200448,341496,498960,950950};
  const int exp_second[]={56,60,56,384,459,540,627};
  const int exp_mixed[]={20,23,18,339,410,487,570};
  assert(matches.size()==size_t(exp_visible[K-35]));
  assert(H.size()==size_t(exp_hidden[K-35]));
  vector<array<uint64_t,NQ>> hs;hs.reserve(H.size());
  for(const auto& c:H)hs.push_back(signatures(c,hidden));
  int two=0,mixed=0,three=0;array<int,3> types{};
  for(const auto& v:matches){
    auto vs=signatures(v,visible);
    for(int hi=0;hi<(int)H.size();hi++){
      if(!targetset[1].count(vs[1]^hs[hi][1]))continue;
      two++;if(!(v.anchors&H[hi].anchors))mixed++;
      array<uint8_t,MAXP> pick=v.pick;
      for(int pi:hidden)pick[pi]=H[hi].pick[pi];
      assert(direct(pick,Q[0]) && direct(pick,Q[1]));
      bool third=targetset[2].count(vs[2]^hs[hi][2]);
      assert(third==direct(pick,Q[2]));
      if(!third)continue;
      three++;
      bool zero=true,end0=true,endlast=true;
      for(int pi=0;pi<(int)primes.size();pi++){
        uint64_t r=opts[pi][pick[pi]].row;
        zero &= r==0;end0 &= r==deep(primes[pi],0);endlast &= r==deep(primes[pi],K-1);
      }
      assert(int(zero)+int(end0)+int(endlast)==1);
      if(zero)types[0]++;if(end0)types[1]++;if(endlast)types[2]++;
    }
  }
  assert(two==exp_second[K-35] && mixed==exp_mixed[K-35]);
  assert(three==3 && types[0]==1 && types[1]==1 && types[2]==1);
  cout<<"k="<<K<<" Q="<<Q[0]<<","<<Q[1]<<","<<Q[2]
      <<" visible="<<matches.size()<<" hidden="<<H.size()
      <<" two="<<two<<" mixed="<<mixed<<" three="<<three<<"\n";
}
