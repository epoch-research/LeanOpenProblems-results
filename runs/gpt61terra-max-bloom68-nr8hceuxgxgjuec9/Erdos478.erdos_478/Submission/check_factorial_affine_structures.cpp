// Targeted checks for Erdős 478.  This does not modify Spec.lean.
// Compile: g++ -O3 -std=c++17 Submission/check_factorial_affine_structures.cpp -o /tmp/factcheck
// Run: /tmp/factcheck
#include <algorithm>
#include <iomanip>
#include <iostream>
#include <vector>
using namespace std;

bool is_prime(int p) {
  if (p < 2) return false;
  for (int d = 2; 1LL*d*d <= p; ++d) if (p % d == 0) return false;
  return true;
}

int main() {
  for (int p : {101, 1009, 10007, 100003, 1000003}) {
    if (!is_prime(p)) return 1;
    vector<int> f(p, 1), inv(p), even(p), odd(p);
    vector<vector<int>> fiber(p);
    inv[1] = 1; fiber[1].push_back(0); even[1] = 1;
    for (int n = 1; n < p; ++n) {
      // This is the actual numeric order 0!, 1!, ..., (p-1)!.
      f[n] = 1LL*f[n-1]*n % p;
      fiber[f[n]].push_back(n);
      ++((n & 1) ? odd[f[n]] : even[f[n]]);
      if (n >= 2) inv[n] = p - 1LL*(p/n)*inv[p%n] % p;
    }
    int card=0, ecard=0, ocard=0, overlap=0, maxfiber=0;
    long long energy=0, cross=0, anti=0;
    auto r = [&](int x) { return int(fiber[x].size()) - (x == 1); };
    for (int x=1; x<p; ++x) {
      int mult = fiber[x].size();
      card += mult>0; maxfiber=max(maxfiber,mult); energy+=1LL*mult*mult;
      ecard+=even[x]>0; ocard+=odd[x]>0; overlap+=even[x]>0 && odd[x]>0;
      cross+=1LL*even[x]*odd[x]; anti+=1LL*even[x]*odd[p-x];
      if (even[x]!=even[p-inv[x]] || odd[x]!=odd[inv[x]]) return 2;
      if (r(x)+r(p-x)!=r(inv[x])+r(p-inv[x])) return 3;
    }
    if(cross!=anti) return 4;
    for(int n=0;n<p;++n) {
      if(1LL*f[n]*f[p-1-n]%p!=((n&1)?1:p-1)) return 5;
    }
    // For fixed a, enumerate only equal-value pairs.  Each gives its unique
    // intercept b=m-a*n.  Fixed indices n=m are excluded from all counts.
    auto max_affine = [&](int a) {
      vector<int> hist(p);
      for (int x=1;x<p;++x) for (int n:fiber[x]) {
        int an=1LL*a*n%p;
        for(int m:fiber[x]) if(n!=m) ++hist[(m-an+p)%p];
      }
      int b=max_element(hist.begin(),hist.end())-hist.begin();
      return pair<int,int>{hist[b],b};
    };
    auto max_inverse_shift = [&]() {
      vector<int> hist(p);
      for (int x=1;x<p;++x) for (int n:fiber[x]) if(n!=0) {
        for (int m:fiber[x]) if(n!=m) ++hist[(m-inv[n]+p)%p];
      }
      int b=max_element(hist.begin(),hist.end())-hist.begin();
      return pair<int,int>{hist[b],b};
    };
    auto shift=max_affine(1), reflection=max_affine(p-1);
    auto twice=max_affine(2), two_thirds=max_affine(1LL*2*inv[3]%p);
    auto invshift=max_inverse_shift();
    int mobius=0;
    for(int n=0;n<p-1;++n) { // denominator n+1 must be nonzero
      int m=1LL*((n+p-1)%p)*inv[n+1]%p;
      if(n!=m && f[n]==f[m]) ++mobius;
    }
    cout << "p=" << p << " |A|=" << card << " |E|=" << ecard
         << " |O|=" << ocard << " |E intersect O|=" << overlap
         << " maxfiber0=" << maxfiber << fixed << setprecision(6)
         << " E0/p=" << double(energy)/p << " cross/p=" << double(cross)/p
         << " max shift=" << shift.first << "@" << shift.second
         << " max reflection=" << reflection.first << "@" << reflection.second
         << " max twice=" << twice.first << "@" << twice.second
         << " max 2/3=" << two_thirds.first << "@" << two_thirds.second
         << " max inverse+shift=" << invshift.first << "@" << invshift.second
         << " fixed (n-1)/(n+1)=" << mobius << '\n';
  }
}
