// Exact finite root enumeration for the cubic; output is only a numerical sanity check.
// Build: g++ -O3 -std=c++17 erdos975_moving_checks.cpp -o /tmp/moving-check
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
using i128=__int128_t;
static inline ll f(ll n){return n*n*n-n-1;}
int main(int argc, char** argv){
 int N=argc>1?atoi(argv[1]):10000;
 vector<ll> val(N+1); for(int n=1;n<=N;n++) val[n]=f(n);
 vector<vector<int>> roots(N+1);
 for(int q=1;q<=N;q++) for(int r=1;r<=q;r++) if(val[r]%q==0) roots[q].push_back(r);
 auto count=[&](int q,int y)->ll {if(y<=0)return 0;const auto &v=roots[q]; return (ll)(y/q)*v.size()+(upper_bound(v.begin(),v.end(),y%q)-v.begin());};
 auto hi=[&](int x,int B,int q)->int{int l=0,r=x+1;while(l+1<r){int m=(l+r)/2;if((i128)B*f(m)<=(i128)f(x)*q)l=m;else r=m;}return l;};
 auto lo=[&](int x,int B,int q)->int{int l=0,r=x+1;while(l+1<r){int m=(l+r)/2;if((i128)f(m)<=(i128)B*q)l=m;else r=m;}return l;};
 cout<<setprecision(6)<<fixed;
 for(int x: {200,500,1000,2500,5000,10000,20000,50000,100000}){
  if(x>N)continue;
  cout<<"x="<<x<<"\n";
  for(int B:{(int)sqrt(x),x/2,x}){
   long long sw=0, low=0, cross=0; long double disc=0,rsum=0,wp=0;
   for(int q=1;q<=B;q++){
    int h=hi(x,B,q),l=lo(x,B,q); if(h<l){cerr<<"bad";return 1;}
    sw += count(q,h)-count(q,l); low+= count(q,l)-(q==1?1:0);
    cross += (ll)roots[q].size()-(q==1?1:0);
    disc += count(q,x)-(q==1?1:0) -(long double)x*roots[q].size()/q;
    rsum += (long double)roots[q].size()/q;
    wp += roots[q].size()*powl((long double)q,1.L/3-1);
   }
   cout<<" B="<<B<<" switch/x="<<(double)sw/x<<"; leading expected="<<(double)(powl((long double)B,-1.L/3)*wp)<<"; small error/x="<<(double)(disc/x)<<"; overlap/x="<<(double)low/x<<"; rootmean="<<(double)(cross+1)/B
      <<(B==x ? "; (fixed-diagonal)/x="+to_string((double)(sw+low-2*cross)/x) : "")<<"\n";
  }
 }
}
