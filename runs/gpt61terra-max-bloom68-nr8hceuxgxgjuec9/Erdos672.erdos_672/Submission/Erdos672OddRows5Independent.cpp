// Exact finite-character certificate for ell=5, k=35,36,37 (independent implementation).
// See Erdos672Odd35to37.md.  Compile with -DTEST_K=35, 36, or 37, e.g.:
// c++ -O3 -std=c++17 -fopenmp -DTEST_K=36 Submission/Erdos672OddRows5Independent.cpp -o /tmp/e672rows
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
constexpr int K=TEST_K,N=11,S=26;
constexpr int P[N]={2,3,5,7,11,13,17,19,23,29,31};
// p=3 is invisible to the fifth-power character modulo 41.
// The split swaps 13 and 17 compared with the other audit.
constexpr int L[]={0,2,4,6},R[]={3,5,7,8,9,10};
using Vec=array<uint8_t,K>;
using Log=array<int,72>;
int rem5(int a){a%=5;return a<0?a+5:a;}
int ord(int a,int p){a=abs(a);assert(a);int k=0;while(a%p==0){a/=p;k++;}return k;}
int modpow(int a,int e,int p){int z=1;while(e){if(e&1)z=z*a%p;a=a*a%p;e>>=1;}return z;}
Vec profile(int p,int a){Vec x{};int sum=0;for(int i=0;i<K;i++)if(i!=a){x[i]=ord(i-a,p)%5;sum+=x[i];}x[a]=rem5(-sum);return x;}
Log make_chars(int q,int g){
 assert((q-1)%5==0);int zeta=modpow(g,(q-1)/5,q),v=1;array<int,72>inv;inv.fill(-1);
 for(int e=0;e<5;e++){assert(inv[v]<0);inv[v]=e;v=v*zeta%q;}assert(v==1);
 Log out;out.fill(-1);for(int x=1;x<q;x++){out[x]=inv[modpow(x,(q-1)/5,q)];assert(out[x]>=0);}return out;
}
struct Opt{Vec row,c61,c41;uint64_t one;int label;};
struct Sum{Vec c41{};uint64_t one;array<uint8_t,6> choice{};};
void list_sum(vector<Sum>&out,const vector<Opt> opts[N],const int*ids,int len,int at,Sum s){
 if(at==len){out.push_back(s);return;}int p=ids[at];
 for(int j=0;j<(int)opts[p].size();j++){
  Sum n=s;n.choice[at]=j;n.one&=opts[p][j].one;
  for(int i=0;i<K;i++){n.c41[i]=rem5(n.c41[i]+opts[p][j].c41[i]);}
  list_sum(out,opts,ids,len,at+1,n);
 }
}
struct Target{int tau,zero,ref;Vec digit;array<int,S> sample;};
vector<Target> all_targets(int q,const Log&ch){vector<Target> result;
 for(int t=0;t<=q;t++){
  Target x{};x.tau=t;x.zero=-1;if(t<q)for(int i=0;i<K;i++)if((i+t)%q==0)x.zero=i;
  x.ref=x.zero==0?1:0;
  for(int i=0;i<K;i++)if(i!=x.zero)x.digit[i]=(t==q?0:rem5(ch[(t+i)%q]-ch[(t+x.ref)%q]));
  int s=0;for(int i=0;i<K;i++)if(i!=x.zero&&i!=x.ref&&s<S)x.sample[s++]=i;
  assert(s==S);result.push_back(x);
 }return result;
}
uint64_t key(const Vec&v,const Target&t){uint64_t n=0;for(int i:t.sample)n=n*5+rem5(v[i]-v[t.ref]);return n;}
uint64_t need(const Vec&v,const Target&t){uint64_t n=0;for(int i:t.sample)n=n*5+rem5(t.digit[i]-v[i]+v[t.ref]);return n;}
bool q61_direct(const Vec&v){
 // Independent final local test using x^12 mod 61, not discrete logs.
 array<int,5> roots{};roots[0]=1;int zeta=modpow(2,12,61);for(int i=1;i<5;i++)roots[i]=roots[i-1]*zeta%61;
 for(int tau=0;tau<=61;tau++){
  int zero=-1;if(tau<61)for(int i=0;i<K;i++)if((tau+i)%61==0)zero=i;
  int ref=zero==0?1:0,scale=0;
  if(tau==61)scale=roots[v[ref]];
  else {int u=modpow((tau+ref)%61,12,61);scale=roots[v[ref]]*modpow(u,59,61)%61;}
  bool ok=true;
  for(int i=0;i<K;i++)if(i!=zero){
   int expected=tau==61?scale:scale*modpow((tau+i)%61,12,61)%61;
   if(roots[v[i]]!=expected){ok=false;break;}
  }
  if(ok)return true;
 }
 return false;
}
int main(int argc,char**){bool verbose=argc>1;auto ch61=make_chars(61,2),ch41=make_chars(41,6);
 assert(ch41[3]==0);auto T=all_targets(41,ch41);
 vector<Opt> opts[N];array<array<Vec,K>,N> rows{};const Vec zero{};uint64_t all=(1ULL<<K)-1;
 for(int p=0;p<N;p++){
  for(int a=0;a<K;a++)rows[p][a]=profile(P[p],a);
  vector<pair<Vec,int>> distinct{{zero,-1}};
  for(int a=0;a<K;a++)if(none_of(distinct.begin(),distinct.end(),[&](const auto&t){return t.first==rows[p][a];}))distinct.push_back({rows[p][a],a});
  for(auto [row,label]:distinct){Opt x{};x.row=row;x.label=label;x.one=row==zero?all:0;
   for(int a=0;a<K;a++)if(row==rows[p][a])x.one|=1ULL<<a;
   for(int i=0;i<K;i++){x.c61[i]=rem5(ch61[P[p]]*row[i]);x.c41[i]=rem5(ch41[P[p]]*row[i]);}opts[p].push_back(x);
  }
 }
 Sum initial{};initial.one=all;vector<Sum>A,B;size_t as=1,bs=1;for(int j=0;j<4;j++)as*=opts[L[j]].size();for(int j=0;j<6;j++)bs*=opts[R[j]].size();A.reserve(as);B.reserve(bs);
 list_sum(A,opts,L,4,0,initial);list_sum(B,opts,R,6,0,initial);assert(A.size()==as&&B.size()==bs);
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
  for(int i=0;i<(int)A.size();i++)H.emplace(key(A[i].c41,T[group[0]]),i);
  for(const Sum&b:B)for(int t:group){const auto &target=T[t];auto range=H.equal_range(need(b.c41,target));
   for(auto it=range.first;it!=range.second;it++){
    pre++;const Sum&a=A[it->second];bool good=true;
    for(int i=0;i<K;i++)if(i!=target.zero&&rem5(a.c41[i]+b.c41[i]-a.c41[target.ref]-b.c41[target.ref])!=target.digit[i]){good=false;break;}
    if(!good)continue;
    ++full;
    // Verify the full match independently in the multiplicative group mu_5.
    int q=41,ref=target.ref,tau=target.tau,scale=0;array<int,K>u{};
    for(int i=0;i<K;i++){
     u[i]=1;for(int j=0;j<4;j++){auto &o=opts[L[j]][a.choice[j]];u[i]=u[i]*modpow(P[L[j]],8*o.row[i],q)%q;}
     for(int j=0;j<6;j++){auto &o=opts[R[j]][b.choice[j]];u[i]=u[i]*modpow(P[R[j]],8*o.row[i],q)%q;}
    }
    if(tau==q)scale=u[ref];else scale=u[ref]*modpow(modpow((tau+ref)%q,8,q),q-2,q)%q;
    for(int i=0;i<K;i++)if(i!=target.zero)assert(u[i]==(tau==q?scale:scale*modpow((tau+i)%q,8,q)%q));
    string row="ROW tau="+to_string(tau);
    for(int p=0;p<N;p++)if(p!=1){
     int label=-2;for(int j=0;j<4;j++)if(L[j]==p)label=opts[p][a.choice[j]].label;
     for(int j=0;j<6;j++)if(R[j]==p)label=opts[p][b.choice[j]].label;
     assert(label!=-2);row+=" "+to_string(P[p])+":"+to_string(label);
    }
    #pragma omp critical
    matches.push_back(row);
    for(const Opt&x:opts[1]){
     if(a.one&b.one&x.one)continue;
     ++mixed;
     Vec v{};for(int i=0;i<K;i++){
      int z=x.c61[i];for(int j=0;j<4;j++)z+=opts[L[j]][a.choice[j]].c61[i];for(int j=0;j<6;j++)z+=opts[R[j]][b.choice[j]].c61[i];v[i]=rem5(z);
     }
     if(q61_direct(v))bad++;
    }
   }
  }
 }
 sort(matches.begin(),matches.end());if(verbose)for(auto&r:matches)cout<<r<<'\n';
 cout<<"41 sample="<<pre<<", full41="<<full<<", mixed61="<<mixed<<", mixed both="<<bad<<'\n';
 const long long want_full[]={54,57,54};const long long want_mixed[]={1732,2000,1834};
 if(full!=want_full[K-35]||mixed!=want_mixed[K-35]||bad!=0){cerr<<"independent certificate failed\n";return 1;}return 0;
}
