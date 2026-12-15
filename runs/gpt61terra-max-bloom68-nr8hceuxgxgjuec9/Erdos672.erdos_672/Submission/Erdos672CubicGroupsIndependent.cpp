// Independent endpoint/midpoint enumeration of genuinely cubic four-groups.
// Unlike Erdos672CubicGroups.cpp this chooses the two ENDPOINT polynomials,
// checks divisibility of their coefficient differences by 3, and reconstructs
// both middle polynomials.  It uses no squareclass data and permits mixed
// signs in the difference polynomial.
//
// c++ -O3 -std=c++17 -fopenmp Submission/Erdos672CubicGroupsIndependent.cpp -o /tmp/cubic672b
// OMP_NUM_THREADS=16 /tmp/cubic672b

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int K=110;
struct Poly { int s,t,u,a,b,c; };
using Pattern=array<int,12>;
uint64_t key(int s,int t,int u) {
    return uint64_t(s) | (uint64_t(t)<<9) | (uint64_t(u)<<25);
}
bool common_root(Poly x,Poly y) {
    return x.a==y.a || x.a==y.b || x.a==y.c ||
           x.b==y.a || x.b==y.b || x.b==y.c ||
           x.c==y.a || x.c==y.b || x.c==y.c;
}
Pattern flat(Poly a,Poly b,Poly c,Poly d) {
    return {a.a,a.b,a.c,b.a,b.b,b.c,c.a,c.b,c.c,d.a,d.b,d.c};
}
int main() {
    vector<Poly> polys;
    for (int a=0;a<K;a++) for (int b=a;b<K;b++) for (int c=b;c<K;c++)
        polys.push_back({a+b+c,a*b+a*c+b*c,a*b*c,a,b,c});
    sort(polys.begin(),polys.end(),[](Poly x,Poly y) {
        return array{x.s,x.t,x.u}<array{y.s,y.t,y.u};
    });
    unordered_map<uint64_t,int> pos;
    pos.reserve(polys.size()*2);
    for (int i=0;i<(int)polys.size();i++) pos.emplace(key(polys[i].s,polys[i].t,polys[i].u),i);
    assert(pos.size()==polys.size());
    const array<Pattern,4> seeds = {{
        {0,49,62, 7,44,70, 14,40,77, 22,35,84},
        {0,34,53, 18,40,55, 25,48,66, 27,50,88},
        {0,38,61, 22,40,63, 33,48,70, 35,54,88},
        {0,41,88, 8,48,91, 13,56,96, 16,63,104}
    }};
    set<Pattern> expected;
    for (auto g:seeds) {
        int m=*max_element(g.begin(),g.end());
        for (int a=0;a+m<K;a++) {
            auto h=g; for (int& i:h) i+=a; expected.insert(h);
        }
    }
    long long found=0, unexpected=0;
    #pragma omp parallel for schedule(dynamic,64) reduction(+:found,unexpected)
    for (int i=0;i<(int)polys.size();i++) {
        auto a=polys[i];
        for (int j=i+1;j<(int)polys.size();j++) {
            auto d=polys[j];
            int ds=d.s-a.s,dt=d.t-a.t,du=d.u-a.u;
            if (ds%3 || dt%3 || du%3) continue;
            if (common_root(a,d)) continue;
            ds/=3; dt/=3; du/=3;
            int sb=a.s+ds,tb=a.t+dt,ub=a.u+du;
            int sc=sb+ds,tc=tb+dt,uc=ub+du;
            if (tb<0 || ub<0 || tc<0 || uc<0) continue;
            auto b=pos.find(key(sb,tb,ub)); if (b==pos.end()) continue;
            auto c=pos.find(key(sc,tc,uc)); if (c==pos.end()) continue;
            ++found;
            if (!expected.count(flat(a,polys[b->second],polys[c->second],d))) ++unexpected;
        }
    }
    assert(expected.size()==76 && found==76 && unexpected==0);
    cout << "Independent endpoint enumeration: 76 genuinely cubic groupings; all four seeds confirmed.\n";
}
