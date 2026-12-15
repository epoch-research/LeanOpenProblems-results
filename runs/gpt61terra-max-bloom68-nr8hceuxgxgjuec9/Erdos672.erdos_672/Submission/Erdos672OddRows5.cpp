// Exact finite-character certificate for ell=5, k=35,36,37 (primary implementation).
// See Erdos672Odd35to37.md.  Compile with -DTEST_K=35, 36, or 37, e.g.:
// c++ -O3 -std=c++17 -fopenmp -DTEST_K=36 Submission/Erdos672OddRows5.cpp -o /tmp/e672rows
// OMP_NUM_THREADS=8 /tmp/e672rows [--list]
// No bounded search in n,d is used.
#include <algorithm>
#include <array>
#include <string>
#include <cassert>
#include <cstdint>
#include <iostream>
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
constexpr int K=TEST_K,NP=11,NS=28;
const int P[NP]={2,3,5,7,11,13,17,19,23,29,31};
const int LEFT[]={0,2,4,5}; // 2,5,11,13
const int RIGHT[]={3,6,7,8,9,10}; // 7,17,19,23,29,31; omit 3
using Row=array<uint8_t,K>;
int m(int x){x%=5;return x<0?x+5:x;}
int vp(int x,int p){x=abs(x);assert(x);int e=0;while(x%p==0){e++;x/=p;}return e;}
Row deep(int p,int j){Row a{};int t=0;for(int i=0;i<K;i++)if(i!=j){a[i]=vp(i-j,p)%5;t+=a[i];}a[j]=m(-t);return a;}
vector<int> chars(int q,int g){vector<int> x(q,-1);int a=1;for(int e=0;e<q-1;e++){assert(x[a]<0);x[a]=e%5;a=a*g%q;}assert(a==1);return x;}
struct Target{int tau,zero,ref;Row vals;array<int,NS> sample;};
vector<Target> targets(int q,const vector<int>&log){vector<Target>out;for(int tau=0;tau<=q;tau++){
 Target t{};t.tau=tau;t.zero=-1;if(tau<q)for(int i=0;i<K;i++)if((i+tau)%q==0)t.zero=i;t.ref=t.zero==0?1:0;
 for(int i=0;i<K;i++)if(i!=t.zero)t.vals[i]=tau==q?0:m(log[(tau+i)%q]-log[(tau+t.ref)%q]);
 int ct=0;for(int i=K-1;i>=0;i--)if(i!=t.ref&&i!=t.zero&&ct<NS)t.sample[ct++]=i;assert(ct==NS);out.push_back(t);
}return out;}
int local(const Row&v,const vector<Target>&T){for(auto &t:T){bool ok=true;for(int i=0;i<K;i++)if(i!=t.zero&&m(v[i]-v[t.ref])!=t.vals[i]){ok=false;break;}if(ok)return t.tau;}return -1;}
struct Choice{Row e,c61,c41;uint64_t mask;int label;};
struct Combo{Row c41{};uint64_t mask;array<uint8_t,6> sel{};};
void gen(const vector<Choice>o[],const int ids[],int n,int r,const Combo &x,vector<Combo>&out){
 if(r==n){out.push_back(x);return;}int p=ids[r];for(int j=0;j<(int)o[p].size();j++){
  Combo y=x;y.sel[r]=j;y.mask &= o[p][j].mask;
  for(int i=0;i<K;i++){y.c41[i]=m(y.c41[i]+o[p][j].c41[i]);}
  gen(o,ids,n,r+1,y,out);
 }
}
struct Key{uint64_t a,b;bool operator==(const Key&o)const{return a==o.a&&b==o.b;}};
struct Hash{size_t operator()(Key a)const {uint64_t x=a.a^(a.b+0x9e3779b97f4a7c15ULL+(a.a<<6)+(a.a>>2));x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}};
Key sign(const Row&v,const Target&t){Key x{};for(int j=0;j<NS;j++){int i=t.sample[j];if(j<16)x.a|=uint64_t(m(v[i]-v[t.ref]))<<(4*j);else x.b|=uint64_t(m(v[i]-v[t.ref]))<<(4*(j-16));}return x;}
Key targetsign(const Target&t){Key x{};for(int j=0;j<NS;j++){if(j<16)x.a|=uint64_t(t.vals[t.sample[j]])<<(4*j);else x.b|=uint64_t(t.vals[t.sample[j]])<<(4*(j-16));}return x;}
uint64_t sub(uint64_t a,uint64_t b){uint64_t x=a+(0x5555555555555555ULL-b);return x-5*(((x+0x3333333333333333ULL)&0x8888888888888888ULL)>>3);}
Key sub(Key a,Key b){return {sub(a.a,b.a),sub(a.b,b.b)};}
void check_shallow(){
 for(int p:P){int Q=p;while(Q<K)Q*=p;
  for(int z=K;z<Q;z++){
   Row v{};int sum=0;for(int i=0;i<K;i++){int e=vp(z-i,p);v[i]=e%5;sum+=e;}
   if(sum%5==0){bool found=v==Row{};for(int j=0;j<K;j++)if(v==deep(p,j))found=true;assert(found);}
  }
 }
}
void check_lanes(){
 constexpr uint64_t ones=0x1111111111111111ULL;
 for(int a=0;a<5;a++)for(int b=0;b<5;b++)assert(sub(a*ones,b*ones)==uint64_t(m(a-b))*ones);
}
int main(int argc,char**){bool verbose=argc>1;check_shallow();check_lanes();auto c61=chars(61,2),c41=chars(41,6);auto t61=targets(61,c61),t41=targets(41,c41);assert(c41[3]==0);
 Row zero{};vector<Choice>o[NP];array<array<Row,K>,NP> R{};uint64_t all=(1ULL<<K)-1;
 for(int p=0;p<NP;p++){
  for(int j=0;j<K;j++)R[p][j]=deep(P[p],j);
  vector<pair<Row,int>> u{{zero,-1}};for(int j=0;j<K;j++)if(none_of(u.begin(),u.end(),[&](auto &x){return x.first==R[p][j];}))u.push_back({R[p][j],j});
  for(auto [r,label]:u){Choice z{};z.e=r;z.label=label;z.mask=r==zero?all:0;for(int j=0;j<K;j++)if(r==R[p][j])z.mask|=1ULL<<j;for(int i=0;i<K;i++){z.c61[i]=m(c61[P[p]]*r[i]);z.c41[i]=m(c41[P[p]]*r[i]);}o[p].push_back(z);}
 }
 Combo emp{};emp.mask=all;vector<Combo>L,Rt;size_t lsize=1,rsize=1;for(int j=0;j<4;j++)lsize*=o[LEFT[j]].size();for(int j=0;j<6;j++)rsize*=o[RIGHT[j]].size();
 L.reserve(lsize);Rt.reserve(rsize);gen(o,LEFT,4,0,emp,L);gen(o,RIGHT,6,0,emp,Rt);assert(L.size()==lsize&&Rt.size()==rsize);
 vector<vector<int>>groups;for(int i=0;i<(int)t41.size();i++){int j=0;for(;j<(int)groups.size();j++)if(t41[groups[j][0]].ref==t41[i].ref&&t41[groups[j][0]].sample==t41[i].sample&&groups[j].size()<4)break;if(j==(int)groups.size())groups.emplace_back();groups[j].push_back(i);}
 vector<Key>wanted;for(auto&t:t41)wanted.push_back(targetsign(t));
 long long pre=0,full=0,checks=0,bad=0;vector<string> matches;
 #pragma omp parallel for schedule(dynamic) reduction(+:pre,full,checks,bad)
 for(int gi=0;gi<(int)groups.size();gi++){
  const auto&grp=groups[gi];auto&t0=t41[grp[0]];unordered_multimap<Key,int,Hash>tab;tab.reserve(L.size()*2);for(int i=0;i<(int)L.size();i++)tab.emplace(sign(L[i].c41,t0),i);
  for(const auto&b:Rt){auto sb=sign(b.c41,t0);for(int ti:grp){const auto&t=t41[ti];auto rr=tab.equal_range(sub(wanted[ti],sb));for(auto h=rr.first;h!=rr.second;h++){
   pre++;const auto&a=L[h->second];bool ok=true;for(int i=0;i<K;i++)if(i!=t.zero&&m(a.c41[i]+b.c41[i]-a.c41[t.ref]-b.c41[t.ref])!=t.vals[i]){ok=false;break;}
   if(!ok)continue;
   ++full;
   string record="ROW tau="+to_string(t.tau);
   for(int p=0;p<NP;p++)if(p!=1){
     int label=-2;for(int j=0;j<4;j++)if(LEFT[j]==p)label=o[p][a.sel[j]].label;
     for(int j=0;j<6;j++)if(RIGHT[j]==p)label=o[p][b.sel[j]].label;
     assert(label!=-2);record+=" "+to_string(P[p])+":"+to_string(label);
   }
   #pragma omp critical
   matches.push_back(record);
   for(int i3=0;i3<(int)o[1].size();i3++){
    const auto &x=o[1][i3];if(a.mask&b.mask&x.mask)continue;
    checks++;Row v{};for(int i=0;i<K;i++){
     int z=x.c61[i];for(int j=0;j<4;j++)z+=o[LEFT[j]][a.sel[j]].c61[i];for(int j=0;j<6;j++)z+=o[RIGHT[j]][b.sel[j]].c61[i];v[i]=m(z);
    }int tau61=local(v,t61);if(tau61<0)continue;
    bad++;
    #pragma omp critical
    {if(bad<3){cout<<"MIXED tau61="<<tau61<<" tau41="<<t.tau<<" choices: ";for(int j=0;j<4;j++)cout<<P[LEFT[j]]<<":"<<o[LEFT[j]][a.sel[j]].label<<",";cout<<"3:"<<x.label<<",";for(int j=0;j<6;j++)cout<<P[RIGHT[j]]<<":"<<o[RIGHT[j]][b.sel[j]].label<<",";cout<<endl;}}
   }
  }}}
 }
 sort(matches.begin(),matches.end());if(verbose)for(const auto&row:matches)cout<<row<<'\n';
 cout<<"41-sample="<<pre<<", full41="<<full<<", mixed61="<<checks<<", mixed both="<<bad<<"\n";
 const long long want_full[]={54,57,54};const long long want_mixed[]={1732,2000,1834};
 if(full!=want_full[K-35]||checks!=want_mixed[K-35]||bad!=0){cerr<<"certificate failed\n";return 1;}
 cout<<"Every surviving profile is equivalent to a one-anchor profile.\n";
 return 0;
}
