// Independent check for k=35..37, ell=13. Uses multiplicative 12th-power
// classes mod 169, a different row split, 16 base-13 digits, direct mod 131
// character arithmetic, and a factorial formula for the central row.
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
constexpr int K=TEST_K,N=11,L=13,Q=131,S=16;
constexpr int P[N]={2,3,5,7,11,13,17,19,23,29,31};
constexpr int A[4]={0,1,3,10}; // 2,3,7,31
constexpr int B[4]={2,4,6,9};  // 5,11,17,29
using Row=array<uint8_t,K>;
int mpow(int a,int e,int q){int b=1;while(e){if(e&1)b=b*a%q;a=a*a%q;e>>=1;}return b;}
int ord(int x,int p){x=abs(x);assert(x);int e=0;while(x%p==0){x/=p;e++;}return e;}
Row row(int p,int j){Row r{};int s=0;for(int64_t u=p;u<K;u*=p)s+=j/u+(K-1-j)/u;r[j]=(L-s%L)%L;for(int i=0;i<K;i++)if(i!=j)r[i]=ord(i-j,p)%L;return r;}
int norm169(int a){return (a%169+169)%169;}
struct Opt{Row r;uint64_t mask;int label;array<uint16_t,K>v169;array<uint8_t,K>v131;};
vector<Opt> opts[N];int inv169[169],chi131[131];
struct Combo{array<uint16_t,K>v;uint32_t code;};
vector<Combo>gen(const int ids[4]){
 size_t count=1;for(int j=0;j<4;j++)count*=opts[ids[j]].size();vector<Combo>out;out.reserve(count);
 Combo initial{};initial.v.fill(1);
 auto rec=[&](auto&&self,int at,Combo v)->void{
  if(at==4){out.push_back(v);return;}
  for(int a=0;a<(int)opts[ids[at]].size();a++){
   auto z=v;z.code|=uint32_t(a)<<(6*at);for(int i=0;i<K;i++)z.v[i]=z.v[i]*opts[ids[at]][a].v169[i]%169;self(self,at+1,z);
  }
 };rec(rec,0,initial);assert(out.size()==count);return out;
}
void decode(array<int,N>&c,const int*ids,uint32_t code){for(int j=0;j<4;j++)c[ids[j]]=(code>>(6*j))&63;}
string key(const array<int,N>&c){string s;for(int i=0;i<N;i++){if(i)s+=",";s+=to_string(P[i])+":"+to_string(opts[i][c[i]].label);}return s;}
uint64_t mask(const array<int,N>&c){uint64_t z=(1ULL<<K)-1;for(int p=0;p<N;p++)z&=opts[p][c[p]].mask;return z;}
struct Target{int kind,param,ref;array<int,S>sample;array<uint16_t,K>v;};
vector<Target> targets(){
 vector<Target> out;
 for(int type=0;type<2;type++)for(int x=0;x<(type?13:K);x++){
  Target t{};t.kind=type;t.param=x;t.ref=0;
  while(!type&&(t.ref-x)%13==0)t.ref++;
  for(int i=0;i<K;i++){
   if(!type&&(i-x)%13==0)continue;
   if(type)t.v[i]=mpow(norm169(1+13*x*(i-t.ref)),12,169);
   else t.v[i]=mpow(norm169(i-x),12,169)*inv169[mpow(norm169(t.ref-x),12,169)]%169;
  }
  int s=0;for(int i=K-1;i>=0&&s<S;i--)if(i!=t.ref&&(type||(i-x)%13))t.sample[s++]=i;
  assert(s==S);out.push_back(t);
 }return out;
}
uint64_t digits(const Combo&c,const Target&t,bool need){
 uint64_t key=0;
 for(int i:t.sample){
  int value=need?t.v[i]*c.v[t.ref]%169*inv169[c.v[i]]%169:c.v[i]*inv169[c.v[t.ref]]%169;
  assert(value%13==1);key=key*13+(value-1)/13;
 }return key;
}
bool full(const Combo&a,const Combo&b,const Target&t){
 int ref=a.v[t.ref]*b.v[t.ref]%169;
 for(int i=0;i<K;i++)if(t.kind||(i-t.param)%13){
  if(a.v[i]*b.v[i]%169*inv169[ref]%169!=t.v[i])return false;
 }return true;
}
bool field131(const array<int,N>&c){
 int v[K];for(int i=0;i<K;i++){int a=1;for(int p=0;p<N;p++)a=a*opts[p][c[p]].v131[i]%Q;v[i]=a;}
 bool same=true;for(int i=1;i<K;i++)if(v[i]!=v[0]){same=false;break;}if(same)return true;
 for(int t=0;t<Q;t++){
  int zero=-1;for(int i=0;i<K;i++)if((t+i)%Q==0)zero=i;
  int ref=zero==0?1:0;bool good=true;
  for(int i=0;i<K;i++)if(i!=zero&&v[i]*chi131[(t+ref)%Q]%Q!=v[ref]*chi131[(t+i)%Q]%Q){good=false;break;}
  if(good)return true;
 }return false;
}
long long sampled=0,first=0,ext=0,passed=0,mixed=0;set<string>firsts,finals;
int main(int argc,char**){
 for(int a=1;a<169;a++)if(a%13)inv169[a]=mpow(a,155,169);
 for(int a=1;a<Q;a++)chi131[a]=mpow(a,10,Q);
 assert(mpow(19,12,169)==1&&mpow(23,12,169)==1);
 uint64_t all=(1ULL<<K)-1;
 for(int p=0;p<N;p++){
  vector<pair<Row,int>>R{{Row{},-1}};
  for(int j=0;j<K;j++){auto r=row(P[p],j);if(none_of(R.begin(),R.end(),[&](auto&x){return x.first==r;}))R.push_back({r,j});}
  for(auto [r,label]:R){Opt o{};o.r=r;o.label=label;o.mask=r==Row{}?all:0;
   for(int j=0;j<K;j++)if(r==row(P[p],j))o.mask|=1ULL<<j;
   for(int i=0;i<K;i++){
    o.v169[i]=P[p]==13?1:mpow(P[p],12*r[i],169);
    o.v131[i]=mpow(P[p],10*r[i],Q);
   }
   opts[p].push_back(o);
  }
  cerr<<P[p]<<":"<<opts[p].size()<<" ";
 }cerr<<"\n";
 assert(opts[5].size()==K+1);
 auto left=gen(A),right=gen(B);cerr<<"left="<<left.size()<<" right="<<right.size()<<"\n";
 auto T=targets();vector<vector<int>>groups;
 for(int i=0;i<(int)T.size();i++){
  int j=0;for(;j<(int)groups.size();j++)if(T[groups[j][0]].ref==T[i].ref&&T[groups[j][0]].sample==T[i].sample)break;
  if(j==(int)groups.size())groups.emplace_back();
  groups[j].push_back(i);
 }
 for(int g=0;g<(int)groups.size();g++){
  auto &group=groups[g];auto &base=T[group[0]];unordered_multimap<uint64_t,int>H;H.reserve(left.size()*2);
  for(int i=0;i<(int)left.size();i++)H.emplace(digits(left[i],base,false),i);
  for(auto &b:right)for(int ti:group){const auto&t=T[ti];auto range=H.equal_range(digits(b,t,true));
   for(auto it=range.first;it!=range.second;it++){
    sampled++;const auto&a=left[it->second];if(!full(a,b,t))continue;
    first++;array<int,N>c{};decode(c,A,a.code);decode(c,B,b.code);
    if(!t.kind){int h=0;while(h<(int)opts[5].size()&&opts[5][h].r!=row(13,t.param))h++;assert(h<(int)opts[5].size());c[5]=h;}
    firsts.insert(to_string(t.kind)+":"+to_string(t.param)+":"+key(c));
    for(int h=0;h<(int)opts[7].size();h++)for(int v=0;v<(int)opts[8].size();v++){
     c[7]=h;c[8]=v;ext++;if(!field131(c))continue;
     passed++;if(!mask(c))mixed++;finals.insert(key(c));
    }
   }
  }
  cerr<<"group="<<g+1<<"/"<<groups.size()<<" sampled="<<sampled<<" first="<<first<<" ext="<<ext<<" passed="<<passed<<"\n";
 }
 if(argc>1){for(auto &s:firsts)cout<<"FIRST "<<s<<"\n";for(auto&s:finals)cout<<"FINAL "<<s<<"\n";}
 cout<<"k="<<K<<" ell=13 independent left="<<left.size()<<" right="<<right.size()<<" sampled="<<sampled<<" first="<<first<<" unique_first="<<firsts.size()<<" extensions="<<ext<<" pass131="<<passed<<" unique="<<finals.size()<<" mixed="<<mixed<<"\n";
 set<string> expFirst,expFinal;array<int,N>c{};expFirst.insert("1:0:"+key(c));expFinal.insert(key(c));
 for(int j=0;j<K;j++){
  for(int p=0;p<N;p++){auto r=row(P[p],j);int v=0;while(v<(int)opts[p].size()&&opts[p][v].r!=r)v++;assert(v<(int)opts[p].size());c[p]=v;}
  expFinal.insert(key(c));c[7]=c[8]=0;expFirst.insert("0:"+to_string(j)+":"+key(c));
 }
 assert(expFirst.size()==K+1 && firsts==expFirst);
 assert(expFinal.size()==K+1 && finals==expFinal && mixed==0);
}
