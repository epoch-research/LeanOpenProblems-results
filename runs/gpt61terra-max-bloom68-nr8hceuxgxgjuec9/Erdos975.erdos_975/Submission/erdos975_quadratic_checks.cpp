// Exact finite root and divisor enumeration; real constants are numerical sanity checks only.
// Run with a=1 or a=2: the polynomial is a*n^2+1.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):20000; int a=argc>2?atoi(argv[2]):2;
 long double lam=sqrtl(a); const long double pi=acosl(-1.0L);
 long double C = a==1 ? 3/(2*pi) : sqrtl(2.0L)/pi;
 int Q=ceill(lam*N)+3;
 auto f=[&](ll n){return a*n*n+1;};
 vector<vector<int>> roots(Q+1);
 for(int q=1;q<=Q;q++)for(int r=1;r<=q;r++)if(f(r)%q==0)roots[q].push_back(r);
 auto count=[&](int q,int y)->ll {if(y<=0)return 0;const auto &v=roots[q]; return (ll)(y/q)*v.size()+(upper_bound(v.begin(),v.end(),y%q)-v.begin());};
 cout<<setprecision(7)<<fixed;
 for(int x : {100,250,500,1000,2500,5000,10000,20000,50000}){
  if(x>N)continue;
  auto isq = [&](ll z){ ll t=sqrtl((long double)z); while((t+1)*(t+1)<=z)t++; while(t*t>z)t--; return t; };
  int b=(int)isq((ll)a*x*x), maxq=(int)isq(f(x));
  ll sumtau=0,squares=0,As=0,Aline=0; long double h=0, lowExpected=0, rho=0;
  for(int n=1;n<=x;n++){ll y=sqrtl((long double)f(n));while(y*y<f(n))y++;if(y*y==f(n))squares++;}
  for(int q=1;q<=maxq;q++){
   int l=0,r=x+1;while(l+1<r){int n=(l+r)/2;if(f(n)<(ll)q*q)l=n;else r=n;}
   As+=count(q,x)-count(q,l);
  }
  sumtau=2*As-squares;
  for(int q=1;q<=b;q++){
   ll before=isq((ll)q*q/a);
   while((ll)a*before*before >= (ll)q*q) --before;
   while((ll)a*(before+1)*(before+1) < (ll)q*q) ++before;
   Aline+=count(q,x)-count(q,before);
   h+=(long double)roots[q].size()/q;
   lowExpected+=(long double)roots[q].size()*before/q;
   rho+=roots[q].size();
  }
  long double Bf=h-C*logl(b);
  long double predictedSecond=2*(Bf+C*logl(lam)-C);
  long double observedSecond=(long double)sumtau/x-2*C*logl(x);
  cout<<"a="<<a<<" x="<<x<<" C="<<(double)C<<" rho/Q="<<(double)(rho/b)
      <<" boundary/x="<<(double)((long double)(sumtau-2*Aline)/x)
      <<" discrepancy/x="<<(double)((Aline-x*h+lowExpected)/x)
      <<" second_constant_residual="<<(double)(observedSecond-predictedSecond)<<"\n";
 }
}
