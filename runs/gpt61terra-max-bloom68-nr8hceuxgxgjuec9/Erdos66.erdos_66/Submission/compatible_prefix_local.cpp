#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 if(argc<8){cerr<<"usage: n0 N K seed steps T_start bounds [init] [freeze_through] [beta]\n"; return 1;}
 int n0=atoi(argv[1]),N=atoi(argv[2]);double K=atof(argv[3]); long long seed=atoll(argv[4]),steps=atoll(argv[5]);double T0=atof(argv[6]);
 ifstream fb(argv[7]); vector<int>L(N+1),U(N+1); for(int i=n0;i<=N;i++){int n;fb>>n>>L[i]>>U[i]; if(n!=i){cerr<<"bounds mismatch "<<i<<" "<<n<<"\n";return 2;}}
 int fix=(argc>9?atoi(argv[9]):0);double beta=(argc>10?atof(argv[10]):0.01);
 mt19937_64 gen(seed);uniform_real_distribution<double>unif(0,1);
 vector<int>x(N+1),r(N+1),selected,pos(N+1,-1);x[0]=1;
 if(argc>8&&string(argv[8])!="-"){ifstream fi(argv[8]);int v;while(fi>>v) if(v>=0&&v<=N)x[v]=1;}else{
  for(int i=1;i<=N;i++) if(unif(gen)< min(0.75, sqrt(log(double(i+2))/M_PI/double(i+1))))x[i]=1;
 }
 for(int i=0;i<=N;i++) if(x[i]){pos[i]=selected.size();selected.push_back(i);}
 for(int i:selected)for(int j:selected)if(i+j<=N)r[i+j]++;
 const int R=600;vector<vector<double>>cost(N+1, vector<double>(R));
 for(int n=n0;n<=N;n++)for(int a=0;a<R;a++){
  int v=max(0,max(L[n]-a,a-U[n]));double diff=a-log((double)n);
  cost[n][a]=v*v+beta*diff*diff;
 }
 auto sum_energy=[&](){double e=0;for(int n=n0;n<=N;n++){if(r[n]>=R){cerr<<"R overflow";exit(3);}e+=cost[n][r[n]];}return e;};
 double energy=sum_energy();int bad=0;for(int n=n0;n<=N;n++)bad+=(r[n]<L[n]||r[n]>U[n]);
 auto violations=[&](){vector<int>v;for(int n=n0;n<=N;n++)if(r[n]<L[n]||r[n]>U[n])v.push_back(n);return v;};
 auto energy_change=[&](int i){
  int d=x[i]?-2:2;double de=0;
  for(int j:selected)if(j!=i && i+j>=n0 && i+j<=N){int n=i+j;if(r[n]+d<0||r[n]+d>=R){cerr<<"out of range";exit(4);}de+=cost[n][r[n]+d]-cost[n][r[n]];}
  int n=2*i;if(n>=n0&&n<=N){int dd=x[i]?-1:1;de+=cost[n][r[n]+dd]-cost[n][r[n]];}
  return de;
 };
 auto flip=[&](int i){
  int d=x[i]?-2:2;
  for(int j:selected)if(j!=i&&i+j<=N)r[i+j]+=d;
  if(2*i<=N)r[2*i]+=x[i]?-1:1;
  if(x[i]){int at=pos[i],v=selected.back();selected[at]=v;pos[v]=at;selected.pop_back();pos[i]=-1;x[i]=0;}
  else{pos[i]=selected.size();selected.push_back(i);x[i]=1;}
 };
 long long cycle=300000; double bestE=energy;int bestBad=bad;vector<int>bestX=x;vector<int>v;
 cerr<<"N="<<N<<" K="<<K<<" seed="<<seed<<" steps="<<steps<<" initial bad="<<bad<<" E="<<energy<<" selected="<<selected.size()<<" freeze="<<fix<<"\n";
 for(long long step=0;step<steps;step++){
  if(step%50==0){v=violations();if((int)v.size()<bestBad){bestBad=v.size();bestX=x;bestE=energy;cerr<<"step="<<step<<" bad="<<bestBad<<" E="<<energy<<" size="<<selected.size()<<"\n";} if(v.empty()){cerr<<"FOUND step="<<step<<" E="<<energy<<" size="<<selected.size()<<"\n"; for(int i=0;i<=N;i++)if(x[i])cout<<i<<" ";cout<<"\n";return 0;}}
  double f=(step%cycle)/(double)cycle;double temp=max(0.04,T0*pow(0.025/T0,f));
  int i=-1;int choice=gen()%100;
  if(choice<70&&!v.empty()){
   int n=v[gen()%v.size()];bool deficit=r[n]<L[n];
   for(int tries=0;tries<40;tries++){
    if(selected.empty())break;
    int a=selected[gen()%selected.size()]; if(a>n)continue;int b=n-a;
    if(deficit&&!x[b]&&b>fix){i=b;break;}
    if(!deficit&&x[b]){
      if((gen()&1)&&a>fix)i=a;else if(b>fix)i=b;else if(a>fix)i=a;
      if(i>=0)break;
    }
   }
  }
  if(i<0){
   if((gen()&1)&&!selected.empty()){
    for(int tries=0;tries<15;tries++){int a=selected[gen()%selected.size()];if(a>fix){i=a;break;}}
   }
   if(i<0)i=fix+1+gen()%(N-fix);
  }
  double de=energy_change(i);if(de<=0||unif(gen)<exp(-de/temp)){flip(i);energy+=de;}
  if(step%cycle==cycle-1 && (gen()%3==0)){
   x=bestX;selected.clear();fill(pos.begin(),pos.end(),-1);fill(r.begin(),r.end(),0);
   for(int j=0;j<=N;j++)if(x[j]){pos[j]=selected.size();selected.push_back(j);}
   for(int j:selected)for(int k:selected)if(j+k<=N)r[j+k]++;
   energy=sum_energy();
  }
 }
 cerr<<"FAIL bestbad="<<bestBad<<" E="<<bestE<<"\n";for(int i=0;i<=N;i++)if(bestX[i])cout<<i<<" ";cout<<"\n";return 1;
}
