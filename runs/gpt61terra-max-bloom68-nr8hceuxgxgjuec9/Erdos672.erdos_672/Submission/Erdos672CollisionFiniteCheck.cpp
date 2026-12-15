// Exact length-110 finite two-, three-, and four-prime certificate. See Erdos672CollisionSplits.md.
// C++17 standard library; no floating point and no probabilistic tests.
// Build: c++ -O3 -std=c++17 -pthread Submission/Erdos672CollisionFiniteCheck.cpp -o /tmp/e672twoprime
// Usage: binary [threads] (two primes); --three [threads]; --four stepfile [threads]; --dump d
// All generated root terms fit uint64_t by the explicit bounds checked in main.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <climits>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

constexpr int K = 109;
constexpr int THREE_BOUND = 83978;
constexpr int DUMP_MAX = 4*619333;
static_assert(int64_t(K)*DUMP_MAX < INT_MAX, "sieve indices fit int");
vector<int> spf;
vector<int> primes;
array<vector<int>,K+1> avals;

void init(int requested_d) {
    const int lim = K*requested_d;
    spf.assign(lim+1,0);
    for (int i=2;i<=lim;++i) {
        if (!spf[i]) {
            spf[i]=i;
            if (int64_t(i)*i<=lim)
                for (int64_t j=int64_t(i)*i;j<=lim;j+=i)
                    if (!spf[j]) spf[j]=i;
        }
    }
    for (int p=2;p<=K;++p) if (spf[p]==p) primes.push_back(p);
    assert(primes.size()==29);
    for (int b=1;b<=K;++b) for (int a=1;a*b<=K;++a) {
        int v=a; bool sf=true;
        while (v>1) {
            int p=spf[v]; v/=p;
            if (v%p==0) {sf=false; break;}
        }
        if (sf) avals[b].push_back(a);
    }
}

int omega_count(int n) {
    int count=0;
    while (n>1) {
        int p=spf[n]; ++count;
        do n/=p; while (n%p==0);
    }
    return count;
}

vector<int> divisors(int v) {
    vector<int> result(1,1);
    while (v>1) {
        int p=spf[v], pp=1, old=result.size();
        do {
            v/=p; pp*=p;
            for (int j=0;j<old;++j) result.push_back(result[j]*pp);
        } while (v%p==0);
    }
    return result;
}

using Events=unordered_map<uint64_t,uint16_t>;
Events events_for(int d) {
    assert(1<=d && d<=DUMP_MAX);
    Events out;
    out.reserve(110000);
    array<vector<int>,K+1> allowed;
    for (int b=1;b<=K;++b)
        for (int a:avals[b]) if (gcd(a,d)==1) allowed[b].push_back(a);
    for (int b=1;b<=K;++b) {
        int product=b*d;
        for (int u:divisors(product)) {
            int v=product/u;
            if (u>=v || ((v-u)&1)) continue;
            int x=(v-u)/2;
            if (gcd(x,d)!=1) continue;
            for (int a:allowed[b]) {
                int h=a*b;
                uint64_t term=uint64_t(a)*x*x;
                uint64_t max_i=min<uint64_t>(K-h,(term-1)/d);
                for (uint64_t i=0;i<=max_i;++i) {
                    uint64_t n=term-i*d;
                    // Every n is >0 and gcd(n,d)=1 by construction.
                    auto &cnt=out[n];
                    ++cnt;
                    assert(cnt<=K*(K+1)/2);
                }
            }
        }
    }
    return out;
}

int odd_valuation_prime(uint64_t n, int d) {
    for (int p:primes) {
        if (d%p==0) continue; // n is a unit mod d
        int parity=0;
        for (int i=0;i<=K;++i) {
            uint64_t t=n+uint64_t(i)*d;
            while (t%p==0) {t/=p; parity^=1;}
        }
        if (parity) return p;
    }
    return 0;
}

struct Stats {
    uint64_t steps=0, entries=0, distinct=0, eligible=0, survivors=0;
    uint64_t sum_d=0, sum_n_eligible=0, max_pairs=0;
    array<uint64_t,5> gcounts{};
    array<uint64_t,K+1> witnesses{};
    vector<pair<int,uint64_t>> survivor_examples;
    vector<tuple<int,uint64_t,int,int>> records;
    void add(int d) {
        Events e=events_for(d);
        ++steps; sum_d+=d; ++gcounts[gcd(d,4)];
        distinct+=e.size();
        for (auto [n,count]:e) {
            entries+=count;
            max_pairs=max<uint64_t>(max_pairs,count);
            if (count<16) continue;
            ++eligible; sum_n_eligible+=n;
            int p=odd_valuation_prime(n,d);
            records.emplace_back(d,n,count,p);
            if (p) ++witnesses[p];
            else {++survivors; if (survivor_examples.size()<20) survivor_examples.emplace_back(d,n);}
        }
    }
    void merge(const Stats &s) {
        steps+=s.steps; entries+=s.entries; distinct+=s.distinct;
        eligible+=s.eligible; survivors+=s.survivors; sum_d+=s.sum_d;
        sum_n_eligible+=s.sum_n_eligible; max_pairs=max(max_pairs,s.max_pairs);
        for (int i=0;i<5;++i) gcounts[i]+=s.gcounts[i];
        for (int i=0;i<=K;++i) witnesses[i]+=s.witnesses[i];
        for (auto x:s.survivor_examples) if (survivor_examples.size()<20) survivor_examples.push_back(x);
        records.insert(records.end(),s.records.begin(),s.records.end());
    }
    void print() const {
        cout << "steps "<<steps<<" g1 "<<gcounts[1]<<" g2 "<<gcounts[2]<<" g4 "<<gcounts[4]<<" sum_d "<<sum_d<<'\n';
        cout << "events "<<entries<<" distinct "<<distinct<<" max_pairs "<<max_pairs<<'\n';
        cout << "at_least_16 "<<eligible<<" sum_n "<<sum_n_eligible<<" parity_survivors "<<survivors<<'\n';
        cout << "first odd valuation prime counts:";
        for (int p:primes) if (witnesses[p]) cout << ' '<<p<<':'<<witnesses[p];
        cout << '\n';
        for (auto [d,n]:survivor_examples) cout<<"SURVIVOR d="<<d<<" n="<<n<<'\n';
    }
};

int main(int argc,char **argv) {
    // u,v <= b*d <= 109*DUMP_MAX; x<109*DUMP_MAX/2, a<=109.
    // Thus a*x*x < 109*(109*DUMP_MAX)^2 < 2^63; n+i*d is also <2^63.
    assert(uint64_t(K)*uint64_t(K*DUMP_MAX)*(K*DUMP_MAX)
           +uint64_t(K)*DUMP_MAX < (uint64_t(1)<<63));
    int init_d=max(4*K*K,65024);
    if (argc>=2 && (string(argv[1])=="--four" || string(argv[1])=="--four-records"))
        init_d=DUMP_MAX;
    else if (argc>=2 && (string(argv[1])=="--three" || string(argv[1])=="--three-records"))
        init_d=4*THREE_BOUND;
    else if (argc==3 && (string(argv[1])=="--dump" || string(argv[1])=="--single"))
        init_d=stoi(argv[2]);
    assert(1<=init_d && init_d<=DUMP_MAX);
    init(init_d);
    if (argc==3 && string(argv[1])=="--dump") {
        int d=stoi(argv[2]);
        Events e=events_for(d);
        vector<pair<uint64_t,uint16_t>> v(e.begin(),e.end());
        sort(v.begin(),v.end());
        for (auto [n,c]:v) cout<<n<<' '<<c<<'\n';
        return 0;
    }
    if (argc==3 && string(argv[1])=="--single") {
        Stats s; s.add(stoi(argv[2])); s.print(); return s.survivors?1:0;
    }
    bool four=argc>=2 && (string(argv[1])=="--four" || string(argv[1])=="--four-records");
    bool three=argc>=2 && (string(argv[1])=="--three" || string(argv[1])=="--three-records");
    bool dump_records=argc>=2 && (string(argv[1])=="--records" || string(argv[1])=="--three-records" || string(argv[1])=="--four-records");
    bool flagged=three || dump_records;
    int threads=four ? (argc==4?stoi(argv[3]):int(thread::hardware_concurrency()))
                : flagged ? (argc==3?stoi(argv[2]):int(thread::hardware_concurrency()))
                          : (argc==2?stoi(argv[1]):int(thread::hardware_concurrency()));
    threads=max(1,min(threads,64));
    vector<int> ds;
    int bound=three ? THREE_BOUND : K*K;
    if (four) {
        assert(argc>=3);
        ifstream f(argv[2]);
        assert(f.good());
        int d;
        while (f>>d) {
            assert(1<=d && d<=DUMP_MAX && omega_count(d/gcd(d,4))==4);
            ds.push_back(d);
        }
        sort(ds.begin(),ds.end());
        assert(unique(ds.begin(),ds.end())==ds.end());
        assert(ds.size()==29147);
    } else {
        for (int d=1;d<=4*bound;++d) {
            int D=d/gcd(d,4);
            if (D<=bound && omega_count(D)==(three?3:2)) ds.push_back(d);
        }
        assert(ds.size()==(three?57569:10715));
    }
    atomic<size_t> next{0};
    vector<Stats> stats(threads);
    vector<thread> workers;
    for (int t=0;t<threads;++t) workers.emplace_back([&,t] {
        for (;;) {
            size_t j=next.fetch_add(1);
            if (j>=ds.size()) break;
            stats[t].add(ds[j]);
        }
    });
    for (auto &w:workers) w.join();
    Stats total;
    for (auto &s:stats) total.merge(s);
    total.print();
    if (four) {
        assert(total.steps==29147);
        assert(total.gcounts[1]==5363 && total.gcounts[2]==5363 && total.gcounts[4]==18421);
    } else if (three) {
        assert(total.steps==57569);
        assert(total.gcounts[1]==12478 && total.gcounts[2]==12478 && total.gcounts[4]==32613);
    } else {
        assert(total.steps==10715);
        assert(total.gcounts[1]==2953 && total.gcounts[2]==2953 && total.gcounts[4]==4809);
    }
    if (dump_records) {
        sort(total.records.begin(),total.records.end());
        for (auto [d,n,c,p]:total.records) cout<<"CAND "<<d<<' '<<n<<' '<<c<<' '<<p<<'\n';
    }
    if (total.survivors) return 1;
    cout << (four ? "four-prime" : three ? "three-prime" : "two-prime") << " finite certificate: PASS\n";
}
