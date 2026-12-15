// Exhaustive k=110 cubic polynomial grouping certificate.
//
// The squareclass data below are VALUATION MODELS, not square-product APs.
// The original model fails the fixed-unit equations at 3; the --p3 model
// satisfies those at 3 but fails them at 2.  See the accompanying note.
//   c++ -O3 -std=c++17 -fopenmp Submission/Erdos672CubicGroups.cpp -o /tmp/cubic672
//   OMP_NUM_THREADS=16 /tmp/cubic672
//   OMP_NUM_THREADS=16 /tmp/cubic672 --p3
//
// Every monic cubic product of x+i, 0<=i<110, with repetitions allowed,
// is represented by its three elementary symmetric coefficients.  Two
// consecutive members determine the remaining two.  Both signs of the
// coefficients of the common difference are admitted.  The test does NOT
// assert that every common difference is nonzero at every positive x.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

constexpr int K=110;
constexpr array<int,29> primes = {2,3,5,7,11,13,17,19,23,29,31,37,41,
    43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109};
constexpr array<int,29> anchors = {84,99,105,74,36,102,8,42,61,74,43,
    33,42,29,6,94,66,30,56,66,90,2,86,104,48,40,5,67,25};
// A second valuation model whose coupled fixed-core equations do have a
// primitive 3-adic solution; it nevertheless fails locally at 2.
constexpr array<int,29> anchors_p3 = {0,0,0,0,0,0,0,95,0,0,93,0,0,0,0,
    0,0,61,67,0,73,107,0,0,107,0,103,0,109};

int vp(int n,int p) {
    assert(n>0);
    int v=0; while(n%p==0) { ++v; n/=p; } return v;
}
struct G { int s,p,q,a,b,c; uint32_t cls; };
uint64_t key(int s,int p,int q) {
    // s<2^9, p<2^16, q<2^21, so this is injective.
    return uint64_t(s) | (uint64_t(p)<<9) | (uint64_t(q)<<25);
}
bool share(const G& a,const G& b) {
    for (int x : {a.a,a.b,a.c}) for (int y : {b.a,b.b,b.c})
        if (x==y) return true;
    return false;
}
using Pattern = array<int,12>;
Pattern flatten(const G&a,const G&b,const G&c,const G&d) {
    return {a.a,a.b,a.c,b.a,b.b,b.c,c.a,c.b,c.c,d.a,d.b,d.c};
}

int main(int argc, char** argv) {
    assert(argc==1 || (argc==2 && string(argv[1])=="--p3"));
    bool p3_model = argc==2;
    const auto& selected_anchors = p3_model ? anchors_p3 : anchors;
    array<uint32_t,K> cls{};
    // The p-row at i != j is v_p(|i-j|) mod 2; the anchor entry is
    // forced so the total p-row parity is even.
    for (int h=0;h<29;h++) {
        int p=primes[h], j=selected_anchors[h], parity=0;
        for (int i=0;i<K;i++) if (i!=j) {
            int v=vp(abs(i-j),p)&1; parity^=v;
            cls[i] |= uint32_t(v)<<h;
        }
        cls[j] |= uint32_t(parity)<<h;
    }
    uint32_t all=0;
    map<uint32_t,int> freqs;
    for (auto c:cls) { all^=c; freqs[c]++; }
    assert(all==0 && freqs.size()==(p3_model ? 69 : 59));
    int pairs=0, collisions=0;
    for (auto [c,m]:freqs) { pairs+=m/2; collisions+=m*(m-1)/2; }
    assert(pairs==(p3_model ? 28 : 31));
    assert(collisions==(p3_model ? 128 : 241));
    for (int h=0;h<29;h++) {
        int p=primes[h], count=0;
        for (auto c:cls) count += (c>>h)&1;
        int cap=2*((((K+p-1)/p))/2);
        assert(count%2==0 && count<=cap);
    }
    // Squarefree gcd(core_i,core_j) divides j-i.
    for (int i=0;i<K;i++) for (int j=i+1;j<K;j++) {
        uint32_t common=cls[i]&cls[j]; int gap=j-i;
        for (int h=0;h<29;h++) if ((common>>h)&1) {
            assert(gap%primes[h]==0); gap/=primes[h];
        }
    }
    long long ap_count=0;
    for (int h=1;3*h<K;h++) for (int a=0;a+3*h<K;a++) {
        uint32_t z=0;
        for (int i=a;i<K;i+=h) {
            z^=cls[i]; int length=(i-a)/h+1;
            if (length>=4 && length<K) { ++ap_count; assert(z!=0); }
        }
    }
    assert(ap_count==17407);

    vector<G> v;
    for (int a=0;a<K;a++) for (int b=a;b<K;b++) for (int c=b;c<K;c++)
        v.push_back({a+b+c,a*b+a*c+b*c,a*b*c,a,b,c,cls[a]^cls[b]^cls[c]});
    sort(v.begin(),v.end(),[](const G&x,const G&y) {
        return array{x.s,x.p,x.q}<array{y.s,y.p,y.q};
    });
    assert(v.size()==227920);
    unordered_map<uint64_t,int> lookup;
    lookup.reserve(v.size()*2);
    for (int i=0;i<(int)v.size();i++) {
        assert(v[i].s<(1<<9) && v[i].p<(1<<16) && v[i].q<(1<<21));
        lookup.emplace(key(v[i].s,v[i].p,v[i].q),i);
    }
    // Viete's formulas make the coefficient map injective.
    assert(lookup.size()==v.size());
    array<int,3*(K-1)+1> endpos{};
    for (int s=0;s<=3*(K-1);s++)
        endpos[s]=upper_bound(v.begin(),v.end(),s,
            [](int x,const G&y){return x<y.s;})-v.begin();

    // Expected genuinely cubic patterns (four primitives and their
    // translations); every index is distinct within each such grouping.
    const array<Pattern,4> seeds = {{
        {0,49,62, 7,44,70, 14,40,77, 22,35,84},
        {0,34,53, 18,40,55, 25,48,66, 27,50,88},
        {0,38,61, 22,40,63, 33,48,70, 35,54,88},
        {0,41,88, 8,48,91, 13,56,96, 16,63,104}
    }};
    set<Pattern> expected;
    for (auto pattern:seeds) {
        int mx=*max_element(pattern.begin(),pattern.end());
        for (int a=0;a+mx<K;a++) {
            auto q=pattern; for (int& x:q) x+=a; expected.insert(q);
        }
    }
    assert(expected.size()==76);

    long long tested=0, groups=0, bad=0, primitive=0, unexpected=0;
    #pragma omp parallel for schedule(dynamic,64) reduction(+:tested,groups,bad,primitive,unexpected)
    for (int i=0;i<(int)v.size();i++) {
        G a=v[i];
        int end=endpos[(3*(K-1)+2*a.s)/3];
        for (int j=i+1;j<end;j++) {
            G b=v[j]; ++tested;
            int ds=b.s-a.s, dp=b.p-a.p, dq=b.q-a.q;
            // Four polynomials must have actual nonnegative coefficients.
            int s=a.s+2*ds, p=a.p+2*dp, q=a.q+2*dq;
            if (p<0 || q<0 || p>3*(K-1)*(K-1) || q>(K-1)*(K-1)*(K-1)) continue;
            auto it=lookup.find(key(s,p,q)); if (it==lookup.end()) continue;
            s+=ds; p+=dp; q+=dq;
            if (p<0 || q<0 || p>3*(K-1)*(K-1) || q>(K-1)*(K-1)*(K-1)) continue;
            auto jt=lookup.find(key(s,p,q)); if (jt==lookup.end()) continue;
            G c=v[it->second], d=v[jt->second]; ++groups;
            if ((a.cls^b.cls^c.cls^d.cls)==0) ++bad;
            // A common root of the first two belongs to all four, and
            // dividing it out leaves a quadratic four-grouping.
            if (share(a,b)) continue;
            ++primitive;
            if (!expected.count(flatten(a,b,c,d))) ++unexpected;
        }
    }
    assert(tested==14973936052LL);
    assert(groups==12485076 && bad==0 && primitive==76 && unexpected==0);
    cout << "k=110: " << freqs.size() << " squareclasses, " << pairs
         << " disjoint same-class pairs, " << collisions << " collision pairs\n";
    cout << "Product parity, incidence/gcd, and " << ap_count << " proper APs: PASS\n";
    cout << groups << " cubic four-groupings (all signs), zero-class masks: " << bad << "\n";
    cout << primitive << " primitive cubics: exactly the 76 translated seed patterns\n";
    cout << "These finite-support data are not an actual square-product AP.\n";
}
