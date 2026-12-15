// Finite sanity check for MicroscopicTransferLast478.md.
// This is NOT a proof of any infinite family or asymptotic statement.
// Build: g++ -O3 -std=c++17 Submission/check_microscopic_transfer_last478.cpp -o /tmp/micro478
// Run:   /tmp/micro478
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>

using i64 = int64_t;
int main() {
    const i64 p = 23824681, q = p - 1, L = 3, Q = q - L, b = q / 2;
    // Deterministically check primality; distinct roots plus the degrees
    // then certify that the displayed lists contain all F_2/F_3 roots.
    for (i64 d=2;d*d<=p;++d) assert(p%d!=0);
    const std::array<i64,2> r2{3192726, 20631952};
    const std::array<i64,3> r3{20317570, 17696349, 9635437};
    assert(r2[0]!=r2[1]);
    assert(r3[0]!=r3[1] && r3[0]!=r3[2] && r3[1]!=r3[2]);
    std::vector<uint8_t> square(p, 0);
    for (i64 x=1; x<p; ++x) square[(x*x)%p] = 1;
    assert(square[1] && square[2] && square[3]);
    auto F = [&](i64 x, int r) {
        i64 t=1;
        for (int j=1;j<=r;++j) t=t*((x+j)%p)%p;
        return (t+p-1)%p;
    };
    std::vector<i64> marked;
    for (i64 x:r2) {
        assert(x>=L+1 && x<=q-L && F(x,2)==0);
        for (int h=-3;h<=3;++h) {
            assert(square[(x+h+p)%p]); marked.push_back((x+h+p)%p);
        }
    }
    for (i64 x:r3) {
        assert(x>=L+1 && x<=q-L && F(x,3)==0);
        for (int h=-3;h<=3;++h) {
            assert(square[(x+h+p)%p]); marked.push_back((x+h+p)%p);
        }
    }
    std::sort(marked.begin(), marked.end());
    assert(marked.size()==35 && std::adjacent_find(marked.begin(),marked.end())==marked.end());
    // bit 0 means square, bit 1 means nonsquare.
    std::array<i64,16> absolute_patterns{};
    std::array<i64,8> relative_patterns{};
    std::vector<uint16_t> multiplicity(p, 0);
    std::array<i64,2> Nrel{}, Drel{}, Nabs{}, Dabs{};
    std::array<i64,3> pair_counts{};  // Locations (1,2), (1,3), (2,3).
    i64 Nsame=0, D=0, Nall=0, W1=0, Wge2=0, Nabs3=0;
    i64 factorial=1;
    std::array<i64,2> labels{};
    for (i64 n=1;n<=Q;++n) {
        factorial=factorial*n%p;  // n!
        assert(multiplicity[factorial] != UINT16_MAX);
        ++multiplicity[factorial];
        int fbit = !square[factorial];
        int t1 = !square[n+1], t2 = !square[n+2], t3 = !square[n+3];
        int v0=fbit, v1=v0^t1, v2=v1^t2, v3=v2^t3;
        int u1=t1, u2=t1^t2, u3=t1^t2^t3;
        ++absolute_patterns[v0 | v1<<1 | v2<<2 | v3<<3];
        ++relative_patterns[u1 | u2<<1 | u3<<2];
        if (v1==v2 && v2==v3) ++Nabs3;
        bool coarse=(u1==u3);
        if (coarse) { ++Nsame; ++Nrel[u1]; ++Nabs[v1]; }
        i64 pd1=n+1;
        i64 pd2=pd1*(n+2)%p;
        i64 pd3=pd2*(n+3)%p;
        i64 f1=factorial*(n+1)%p, f2=f1*(n+2)%p, f3=f2*(n+3)%p;
        pair_counts[0]+=(f1==f2);
        pair_counts[1]+=(f1==f3);
        pair_counts[2]+=(f2==f3);
        bool equal=((n+2)*(n+3))%p==1;
        assert(equal==(f1==f3));
        if (equal) {
            ++D; ++Drel[u1]; ++Dabs[v1];
            assert(coarse && v1==v2 && v2==v3);
            assert(n+1==r2[0] || n+1==r2[1]);
            assert(u1==0 && u2==0 && u3==0);
            if (n+1==r2[0]) labels[0]=f1; else labels[1]=f1;
        }
        if (u1==0 && u2==0 && u3==0) {
            ++Nall;
            int w=(pd1==1)+(pd2==1)+(pd3==1);
            if (w==1) ++W1;
            if (w>=2) ++Wge2;
        }
    }
    for (i64 n=Q+1;n<=q;++n) {
        factorial=factorial*n%p;
        assert(multiplicity[factorial] != UINT16_MAX);
        ++multiplicity[factorial];
    }
    std::array<i64,2> occ{}, support{}, singleton{};
    for (i64 a=1;a<p;++a) {
        int bit=!square[a];
        occ[bit]+=multiplicity[a];
        support[bit]+=(multiplicity[a]!=0);
        singleton[bit]+=(multiplicity[a]==1);
    }
    assert(occ[0]+occ[1]==q);
    std::array<double,2> tv{};
    for (int t=0;t<2;++t) {
        assert(occ[t]>0 && occ[t]<2*b);
        if (occ[t]<=b) tv[t]=1.0-double(support[t])/b;
        else tv[t]=1.0-double(support[t]-singleton[t])/b-double(singleton[t])/occ[t];
        double empty=1.0-double(support[t])/b;
        assert(tv[t]+1e-12>=empty && tv[t]-empty<=(std::max<i64>(0,occ[t]-b)/double(occ[t]))+1e-12);
    }
    assert(D==2 && Drel[0]==2 && Drel[1]==0);
    assert(pair_counts[0]==0 && pair_counts[1]==2 && pair_counts[2]==0);
    double hit_pair_tv=0;
    for (i64 count:pair_counts) hit_pair_tv+=std::abs(double(count)/D-1.0/3);
    hit_pair_tv/=2;
    assert(std::abs(hit_pair_tv-2.0/3)<1e-12);
    assert(W1==5 && Wge2==0);
    assert(Nsame==Nrel[0]+Nrel[1] && Nsame==Nabs[0]+Nabs[1]);
    assert(Dabs[0]+Dabs[1]==2 && Nall==relative_patterns[0]);
    std::cout << "p=" << p << " q=" << q << " Q=" << Q << " b=" << b << '\n';
    std::cout << "relative patterns: "; for (auto v:relative_patterns) std::cout << v << ' '; std::cout << '\n';
    std::cout << "absolute patterns: "; for (auto v:absolute_patterns) std::cout << v << ' '; std::cout << '\n';
    std::cout << "N_rel=" << Nrel[0] << ',' << Nrel[1] << " D_rel=" << Drel[0] << ',' << Drel[1] << '\n';
    std::cout << "N_abs=" << Nabs[0] << ',' << Nabs[1] << " D_abs=" << Dabs[0] << ',' << Dabs[1] << '\n';
    std::cout << "N_same=" << Nsame << " D=" << D << " N_all=" << Nall << " W1=" << W1 << " W>=2=" << Wge2 << " N_abs3=" << Nabs3 << '\n';
    std::cout << "absolute double-hit labels=" << labels[0] << ',' << labels[1] << '\n';
    std::cout << "full-word coset counts=" << occ[0] << ',' << occ[1]
              << " supports=" << support[0] << ',' << support[1]
              << " singletons=" << singleton[0] << ',' << singleton[1] << '\n';
    std::cout << std::setprecision(12)
              << "full-word support/q=" << double(support[0]+support[1])/q
              << " mean conditional TV=" << (tv[0]+tv[1])/2 << '\n';
    std::cout << std::setprecision(12)
              << "relative square-coset joint-to-iid ratio=" << double(b)*Drel[0]/Nrel[0] << '\n'
              << "independent absolute target joint-to-iid ratio=" << double(b)*D/Nsame << '\n'
              << "absolute target pair ratio after three quotient hits=" << double(b)*D/Nabs3 << '\n'
              << "conditional double-hit location TV vs iid=" << hit_pair_tv << '\n'
              << "TV(relative first label | both square, uniform square)=" << 1.0-double(Nrel[0])/b << '\n';
}
