#include <bits/stdc++.h>
using namespace std;
// Search old block B plus provisional early next-block bits. Minimize old prefix
// errors, future old-old overfill, and actual errors in the first W new rows.
int main(int argc,char**argv){
 if(argc<10){cerr<<"usage n0 M seed steps T0 W boundfile initfile freeze\n";return 2;}
 int n0=atoi(argv[1]),M=atoi(argv[2]),N=2*M-1,seed=atoi(argv[3]);long long steps=atoll(argv[4]);double T0=atof(argv[5]);int W=atoi(argv[6]),fix=atoi(argv[9]);
 if(W<1||W>M||fix>=M){cerr<<"bad parameters";return 2;}int maxbit=M+W-1;
 vector<int>L(N+1),U(N+1);ifstream fin(argv[7]);for(int i=n0;i<=N;i++){int n;fin>>n>>L[i]>>U[i];if(n!=i){cerr<<"bad bounds row="<<i;return 3;}}
 mt19937_64 gen(seed);uniform_real_distribution<double>unif(0,1);vector<int>x(N+1),rt(N+1),ro(N+1),sel,pos(N+1,-1);x[0]=1;ifstream fi(argv[8]);int v;while(fi>>v)if(v>=0&&v<=maxbit)x[v]=1;
 for(int i=0;i<=maxbit;i++)if(x[i]){pos[i]=sel.size();sel.push_back(i);}
 for(int i:sel)for(int j:sel)if(i+j<=N){rt[i+j]++;if(i<M&&j<M)ro[i+j]++;}
 auto oldcost=[&](int n,int r){if(n<n0)return 0;int lo=(n<M?L[n]:0);int z=max(0,max(lo-r,r-U[n]));return z*z;};
 auto newcost=[&](int n,int r){if(n<M||n>=M+W)return 0;int z=max(0,max(L[n]-r,r-U[n]));return z*z;};
 auto energyfun=[&](){int e=0;for(int n=n0;n<=N;n++)e+=oldcost(n,ro[n])+newcost(n,rt[n]);return e;};
 auto energychange=[&](int i){
  int d=x[i]?-2:2,e=0;
  for(int j:sel){int n=i+j;if(j==i||n>N)continue; e+=newcost(n,rt[n]+d)-newcost(n,rt[n]);if(i<M&&j<M)e+=oldcost(n,ro[n]+d)-oldcost(n,ro[n]);}
  int n=2*i;if(n<=N){int dd=x[i]?-1:1;e+=newcost(n,rt[n]+dd)-newcost(n,rt[n]);if(i<M)e+=oldcost(n,ro[n]+dd)-oldcost(n,ro[n]);}return e;
 };
 auto flip=[&](int i){int d=x[i]?-2:2;for(int j:sel){int n=i+j;if(i==j||n>N)continue;rt[n]+=d;if(i<M&&j<M)ro[n]+=d;}int n=2*i;if(n<=N){int dd=x[i]?-1:1;rt[n]+=dd;if(i<M)ro[n]+=dd;}
 if(x[i]){int at=pos[i],last=sel.back();sel[at]=last;pos[last]=at;sel.pop_back();pos[i]=-1;x[i]=0;}else{pos[i]=sel.size();sel.push_back(i);x[i]=1;}};
 vector<pair<int,int>>bad;auto getbad=[&](){vector<pair<int,int>>v;for(int n=n0;n<=N;n++){if(oldcost(n,ro[n])>0)v.emplace_back(n,0);if(newcost(n,rt[n])>0)v.emplace_back(n,1);}return v;};
 int energy=energyfun(),bestE=energy,bestBad=INT_MAX;vector<int>best=x;long long cycle=300000;
 cerr<<"M="<<M<<" W="<<W<<" seed="<<seed<<" initial_E="<<energy<<" oldsize="<<count_if(sel.begin(),sel.end(),[&](int i){return i<M;})<<"\n";
 for(long long step=0;step<steps;step++){
  if(step%50==0){bad=getbad();if((int)bad.size()<bestBad){bestBad=bad.size();bestE=energy;best=x;cerr<<"step="<<step<<" bad="<<bestBad<<" E="<<energy<<" size="<<sel.size()<<"\n";}if(bad.empty()){cerr<<"FOUND step="<<step<<"\n";for(int i=0;i<=maxbit;i++)if(x[i])cout<<i<<' ';cout<<'\n';return 0;}}
  double f=(step%cycle)/(double)cycle,temp=max(0.025,T0*pow(0.025/T0,f));int i=-1;
  if(gen()%100<75&&!bad.empty()){
   auto [n,mode]=bad[gen()%bad.size()];int r=mode?rt[n]:ro[n];int lo=(!mode&&n>=M)?0:L[n];bool deficit=r<lo;
   for(int tries=0;tries<80;tries++){
    int a=sel[gen()%sel.size()];if(a>n||(!mode&&a>=M))continue;int b=n-a;if(b>maxbit||(!mode&&b>=M))continue;
    if(deficit&&!x[b]&&b>fix){i=b;break;}
    if(!deficit&&x[b]){if((gen()&1)&&a>fix)i=a;else if(b>fix)i=b;else if(a>fix)i=a;if(i>=0)break;}
   }
  }
  if(i<0){if(gen()&1){for(int z=0;z<20;z++){int a=sel[gen()%sel.size()];if(a>fix){i=a;break;}}}if(i<0)i=fix+1+gen()%(maxbit-fix);}
  int de=energychange(i);if(de<=0||unif(gen)<exp(-de/temp)){flip(i);energy+=de;}
  if(step%cycle==cycle-1&&gen()%3==0){x=best;sel.clear();fill(pos.begin(),pos.end(),-1);fill(rt.begin(),rt.end(),0);fill(ro.begin(),ro.end(),0);for(int j=0;j<=maxbit;j++)if(x[j]){pos[j]=sel.size();sel.push_back(j);}for(int j:sel)for(int k:sel)if(j+k<=N){rt[j+k]++;if(j<M&&k<M)ro[j+k]++;}energy=energyfun();}
 }
 cerr<<"FAIL bestbad="<<bestBad<<" E="<<bestE<<"\n";for(int i=0;i<=maxbit;i++)if(best[i])cout<<i<<' ';cout<<'\n';return 1;
}
