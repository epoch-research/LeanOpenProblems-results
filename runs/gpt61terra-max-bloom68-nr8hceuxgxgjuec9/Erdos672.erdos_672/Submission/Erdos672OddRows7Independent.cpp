// Exact finite-character certificate for ell=7, k=35,36,37 (independent implementation).
// See Erdos672Odd35to37.md.  Compile with -DTEST_K=35, 36, or 37, e.g.:
// c++ -O3 -std=c++17 -fopenmp -DTEST_K=36 Submission/Erdos672OddRows7Independent.cpp -o /tmp/e672rows
// OMP_NUM_THREADS=8 /tmp/e672rows [--list]
// No bounded search in n,d is used.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
#ifndef TEST_K
#define TEST_K 35
#endif
static_assert(TEST_K>=35 && TEST_K<=37, "supported k is 35, 36, or 37");
constexpr int K=TEST_K,N=11,S=22;
constexpr int P[N]={2,3,5,7,11,13,17,19,23,29,31};
// p=5,17 are invisible to the seventh-power character modulo 71.
// Split differs from the other audit: 13 is on the left and 11 on right.
constexpr int L[]={0,1,3,5},R[]={4,7,8,9,10};
using Vec=array<uint8_t,K>;
using Log=array<int,72>;
int rem7(int a){a%=7;return a<0?a+7:a;}
int ord(int a,int p){a=abs(a);assert(a);int k=0;while(a%p==0){a/=p;k++;}return k;}
int modpow(int a,int e,int p){int z=1;while(e){if(e&1)z=z*a%p;a=a*a%p;e>>=1;}return z;}
Vec profile(int p,int a){Vec x{};int sum=0;for(int i=0;i<K;i++)if(i!=a){x[i]=ord(i-a,p)%7;sum+=x[i];}x[a]=rem7(-sum);return x;}
Log make_chars(int q,int g){
 assert((q-1)%7==0);int zeta=modpow(g,(q-1)/7,q),v=1;array<int,72>inv;inv.fill(-1);
 for(int e=0;e<7;e++){assert(inv[v]<0);inv[v]=e;v=v*zeta%q;}assert(v==1);
 Log out;out.fill(-1);for(int x=1;x<q;x++){out[x]=inv[modpow(x,(q-1)/7,q)];assert(out[x]>=0);}return out;
}
struct Opt{Vec row,c43,c71;uint64_t one;int label;};
struct Sum{Vec c43{},c71{};uint64_t one;array<uint8_t,5> choice{};};
void list_sum(vector<Sum>&out,const vector<Opt> opts[N],const int*ids,int len,int at,Sum s){
 if(at==len){out.push_back(s);return;}int p=ids[at];
 for(int j=0;j<(int)opts[p].size();j++){
  Sum n=s;n.choice[at]=j;n.one&=opts[p][j].one;
  for(int i=0;i<K;i++){n.c43[i]=rem7(n.c43[i]+opts[p][j].c43[i]);n.c71[i]=rem7(n.c71[i]+opts[p][j].c71[i]);}
  list_sum(out,opts,ids,len,at+1,n);
 }
}
struct Target{int tau,zero,ref;Vec digit;array<int,S> sample;};
vector<Target> all_targets(int q,const Log&ch){vector<Target> result;
 for(int t=0;t<=q;t++){
  Target x{};x.tau=t;x.zero=-1;if(t<q)for(int i=0;i<K;i++)if((i+t)%q==0)x.zero=i;
  x.ref=x.zero==0?1:0;
  for(int i=0;i<K;i++)if(i!=x.zero)x.digit[i]=(t==q?0:rem7(ch[(t+i)%q]-ch[(t+x.ref)%q]));
  int s=0;for(int i=0;i<K;i++)if(i!=x.zero&&i!=x.ref&&s<S)x.sample[s++]=i;
  assert(s==S);result.push_back(x);
 }return result;
}
uint64_t key(const Vec&v,const Target&t){uint64_t n=0;for(int i:t.sample)n=n*7+rem7(v[i]-v[t.ref]);return n;}
uint64_t need(const Vec&v,const Target&t){uint64_t n=0;for(int i:t.sample)n=n*7+rem7(t.digit[i]-v[i]+v[t.ref]);return n;}
bool q43_direct(const Vec&v){
 // An independent final local test using x^6 mod 43, not discrete logs.
 array<int,7> roots{};roots[0]=1;int zeta=modpow(3,6,43);for(int i=1;i<7;i++)roots[i]=roots[i-1]*zeta%43;
 for(int tau=0;tau<=43;tau++){
  int zero=-1;if(tau<43)for(int i=0;i<K;i++)if((tau+i)%43==0)zero=i;
  int ref=zero==0?1:0,scale=0;
  if(tau==43)scale=roots[v[ref]];
  else {int u=modpow((tau+ref)%43,6,43);scale=roots[v[ref]]*modpow(u,41,43)%43;}
  bool ok=true;
  for(int i=0;i<K;i++)if(i!=zero){
   int expected=tau==43?scale:scale*modpow((tau+i)%43,6,43)%43;
   if(roots[v[i]]!=expected){ok=false;break;}
  }
  if(ok)return true;
 }
 return false;
}
int main(int argc,char**){bool verbose=argc>1;auto ch43=make_chars(43,3),ch71=make_chars(71,7);
 assert(ch71[5]==0&&ch71[17]==0);auto T=all_targets(71,ch71);
 vector<Opt> opts[N];array<array<Vec,K>,N> rows{};const Vec zero{};uint64_t all=(1ULL<<K)-1;
 for(int p=0;p<N;p++){
  for(int a=0;a<K;a++)rows[p][a]=profile(P[p],a);
  vector<pair<Vec,int>> distinct{{zero,-1}};
  for(int a=0;a<K;a++)if(none_of(distinct.begin(),distinct.end(),[&](const auto&t){return t.first==rows[p][a];}))distinct.push_back({rows[p][a],a});
  for(auto [row,label]:distinct){Opt x{};x.row=row;x.label=label;x.one=row==zero?all:0;
   for(int a=0;a<K;a++)if(row==rows[p][a])x.one|=1ULL<<a;
   for(int i=0;i<K;i++){x.c43[i]=rem7(ch43[P[p]]*row[i]);x.c71[i]=rem7(ch71[P[p]]*row[i]);}opts[p].push_back(x);
  }
 }
 Sum initial{};initial.one=all;vector<Sum>A,B;size_t as=1,bs=1;for(int j=0;j<4;j++)as*=opts[L[j]].size();for(int j=0;j<5;j++)bs*=opts[R[j]].size();A.reserve(as);B.reserve(bs);
 list_sum(A,opts,L,4,0,initial);list_sum(B,opts,R,5,0,initial);assert(A.size()==as&&B.size()==bs);
 vector<vector<int>> tasks;
 for(int t=0;t<(int)T.size();t++){
  int j=0;for(;j<(int)tasks.size();j++)if(tasks[j].size()<4&&T[tasks[j][0]].ref==T[t].ref&&T[tasks[j][0]].sample==T[t].sample)break;
  if(j==(int)tasks.size())tasks.emplace_back();
  tasks[j].push_back(t);
 }
 long long pre=0,full=0,mixed=0,bad=0;vector<string>matches;
 #pragma omp parallel for schedule(dynamic) reduction(+:pre,full,mixed,bad)
 for(int ti=0;ti<(int)tasks.size();ti++){
  const auto &group=tasks[ti];unordered_multimap<uint64_t,int>H;H.reserve(A.size()*2);
  for(int i=0;i<(int)A.size();i++)H.emplace(key(A[i].c71,T[group[0]]),i);
  for(const Sum&b:B)for(int t:group){const auto &target=T[t];auto range=H.equal_range(need(b.c71,target));
   for(auto it=range.first;it!=range.second;it++){
    pre++;const Sum&a=A[it->second];bool good=true;
    for(int i=0;i<K;i++)if(i!=target.zero&&rem7(a.c71[i]+b.c71[i]-a.c71[target.ref]-b.c71[target.ref])!=target.digit[i]){good=false;break;}
    if(!good)continue;
    ++full;
    // Verify the full match independently in the multiplicative group mu_7.
    int q=71,ref=target.ref,tau=target.tau,scale=0;array<int,K>u{};
    for(int i=0;i<K;i++){
     u[i]=1;for(int j=0;j<4;j++){auto &o=opts[L[j]][a.choice[j]];u[i]=u[i]*modpow(P[L[j]],10*o.row[i],q)%q;}
     for(int j=0;j<5;j++){auto &o=opts[R[j]][b.choice[j]];u[i]=u[i]*modpow(P[R[j]],10*o.row[i],q)%q;}
    }
    if(tau==q)scale=u[ref];else scale=u[ref]*modpow(modpow((tau+ref)%q,10,q),q-2,q)%q;
    for(int i=0;i<K;i++)if(i!=target.zero)assert(u[i]==(tau==q?scale:scale*modpow((tau+i)%q,10,q)%q));
    string row="ROW tau="+to_string(tau);
    for(int p=0;p<N;p++)if(p!=2&&p!=6){
     int label=-2;for(int j=0;j<4;j++)if(L[j]==p)label=opts[p][a.choice[j]].label;
     for(int j=0;j<5;j++)if(R[j]==p)label=opts[p][b.choice[j]].label;
     assert(label!=-2);row+=" "+to_string(P[p])+":"+to_string(label);
    }
    #pragma omp critical
    matches.push_back(row);
    for(const Opt&x:opts[2])for(const Opt&y:opts[6]){
     if(a.one&b.one&x.one&y.one)continue;
     ++mixed;
     Vec v{};for(int i=0;i<K;i++)v[i]=rem7(a.c43[i]+b.c43[i]+x.c43[i]+y.c43[i]);
     if(q43_direct(v))bad++;
    }
   }
  }
 }
 sort(matches.begin(),matches.end());if(verbose)for(auto&r:matches)cout<<r<<'\n';
 cout<<"71 sample="<<pre<<", full71="<<full<<", mixed43="<<mixed<<", mixed both="<<bad<<'\n';
 const long long want_full[]={50,49,54};const long long want_mixed[]={46564,52332,65410};
 if(full!=want_full[K-35]||mixed!=want_mixed[K-35]||bad!=0){cerr<<"independent certificate failed\n";return 1;}return 0;
}
