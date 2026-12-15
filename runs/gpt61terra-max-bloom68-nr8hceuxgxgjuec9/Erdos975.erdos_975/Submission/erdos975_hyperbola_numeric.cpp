// Finite sanity check for the cubic square-root hyperbola, not an asymptotic proof.
// Build: g++ -std=c++17 -O3 Submission/erdos975_hyperbola_numeric.cpp -o /tmp/hyperbola975
// Run:   /tmp/hyperbola975 500
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>
using namespace std;
using i64 = long long;
using i128 = __int128_t;
static i64 f(i64 n) { return n*n*n-n-1; }
static i64 root(i64 n) {
    i64 r = (i64)sqrtl((long double)n);
    while ((i128)(r+1)*(r+1) <= n) ++r;
    while ((i128)r*r > n) --r;
    return r;
}
int main(int argc, char** argv) {
    int xmax = argc > 1 ? atoi(argv[1]) : 500;
    if (xmax < 5 || xmax > 1000) return 2;
    int Ymax = (int)root(f(xmax));
    vector<i64> val(Ymax + 1);
    for (int r=0; r<=Ymax; ++r) val[r]=f(r);
    vector<int> rho(Ymax + 1);
    for (int q=1; q<=Ymax; ++q)
        for (int r=0; r<q; ++r)
            if (val[r] % q == 0) ++rho[q];
    vector<int> xs{50,100,200,300,500,750,1000,xmax};
    sort(xs.begin(),xs.end()); xs.erase(unique(xs.begin(),xs.end()),xs.end());
    const long double C = 0.28495156L; // numerical only, not used in an identity
    cout << fixed << setprecision(6);
    for (int x: xs) {
        if (x > xmax) continue;
        i64 S=0,A=0,R=0,T=0,sw=0,sq=0,sqhi=0,over=0;
        i64 L=f(x)/x, Y=root(f(x));
        for (i64 n=2; n<=x; ++n) {
            i64 m=f(n), sr=root(m);
            sq += sr*sr==m;
            sqhi += sr>x && sr*sr==m;
            auto observe = [&](i64 d) {
                ++S;
                A += d<=x;
                R += d>x && (i128)d*d<=m;
                over += d<=x && (i128)d*d>m;
                T += d>x && d<=L;
                sw += d<=x && x<m/d && m/d<=L;
            };
            for (i64 d=1; d<=sr; ++d) if (m%d==0) {
                observe(d);
                if (d*d!=m) observe(m/d);
            }
        }
        if (S+sq+2*over!=2*A+2*R || T+sqhi!=2*R+sw) return 3;
        long double M=0;
        for (int q=x+1; q<=Y; ++q) {
            int lo=0, hi=x+1;
            while (lo+1<hi) {
                int mid=(lo+hi)/2;
                if (f(mid)<(i64)q*q) lo=mid; else hi=mid;
            }
            M += ((long double)rho[q]/q)*(x-lo);
        }
        cout << "x=" << x << " R=" << R << " T=" << T
             << " switch/x=" << (long double)sw/x
             << " M/x=" << M/x
             << " asymptotic-M/x=" << C*(logl(x)-3)/2
             << " (R-M)/x=" << (R-M)/x << '\n';
    }
}
