from sage.all import *
from collections import Counter, defaultdict
import numpy as np
from math import sqrt


def gen(r):
    r = int(r)
    assert is_prime(r) and r >= 5
    K, t = r - 1, r*r - 1
    m = 2*t
    F = GF(r*r, 'z')
    theta = F.multiplicative_generator()
    table = {}
    x = F.one()
    for i in range(t):
        table[x] = int(i)
        x *= theta
    assert x == 1
    orig = [table[theta + F(z)] for z in range(r)]
    b = [(v-orig[0]) % t for v in orig]
    H = {j*(r+1) for j in range(K)}
    assert len(set(b)) == r and b[0] == 0
    assert set(b) & H == {0}
    assert set(b) & {(-x) % t for x in b} == {0}
    differences = [(x-y)%t for x in b for y in b if x!=y]
    assert len(set(differences)) == r*K and set(differences) == set(range(t)) - H
    s = [0, 0]
    for a in range(1, r):
        for j in range(1, r+1):
            s.append((b[(a*j) % r] + (a % 2)*t) % m)
    B0 = 1 + K*r
    assert len(s) == B0+1 and s[B0] == 0
    w = [0]
    for j in range(1, K//2+1):
        w.append(K-j)
        if j != K//2:
            w.append(j)
    assert len(w)==K and len(set(w))==K
    assert {(w[j]-w[j-1])%K for j in range(1,K)} == set(range(1,K))
    for j in range(1,K):
        s.append((r+1)*w[j])
    assert len(s) == t+1 and s[t] == t//2
    s.extend([None]*t)
    for i in range(t):
        s[m-i] = ((i+1)*t-s[i]) % m
    assert all(x is not None for x in s)
    assert all((s[i]+s[m-i]-(i+1)*t)%m == 0 for i in range(m+1))
    v = [(s[i]-s[i-1]) % m for i in range(1,m+1)]
    assert v[0] == 0 and len(set(v)) == m
    assert all((v[m-i]-v[i-1]-t)%m == 0 for i in range(1,m+1))
    # Exact obstruction to lag-one Costas by the two reversed triples.
    x1, x2 = 2, B0-3
    second1 = (s[x1+2]-2*s[x1+1]+s[x1]) % m
    second2 = (s[x2+2]-2*s[x2+1]+s[x2]) % m
    assert x1 != x2 and second1 == second2
    assert (v[x1+1]-v[x1])%m == (v[x2+1]-v[x2])%m
    positions = defaultdict(list)
    for i in range(1,m+1):
        positions[s[i]].append(i)
    R = len(positions)
    assert R == 11*K//2
    expected = K**3//2 + K**2//4 + 3*K
    C2 = sum(len(I)*(len(I)-1)//2 for I in positions.values())
    assert C2 == expected
    gaps = Counter()
    category = {'A':Counter(), 'Z':Counter(), 'F':Counter()}
    def kind(i):
        if i <= B0: return 'P'
        if i < m-B0: return 'F'
        if i < m: return 'M'
        return 'E'
    for I in positions.values():
        for j in range(len(I)):
            for i in range(j):
                a, b1 = I[i], I[j]
                d = b1-a
                gaps[d] += 1
                if d < t:
                    ka, kb = kind(a), kind(b1)
                    if ka == kb == 'P' or ka == kb == 'M': key = 'A'
                    elif ka == 'P' and kb == 'M': key = 'Z'
                    elif ka == kb == 'F': key = 'F'
                    else: raise AssertionError((r,a,b1,d,ka,kb))
                    category[key][d] += 1
    assert sum(gaps.values()) == C2
    assert all(gaps[d] <= d for d in range(1,m))
    A, Z, Fill = category['A'], category['Z'], category['F']
    for d in range(1,t):
        assert gaps[d] == A[d]+Z[d]+Fill[d]
        assert Fill[d] <= 1
        if Fill[d]:
            assert 3 <= d <= 2*r-7 and d%2 == 1
        assert Z[d] <= K//2+1
        if d < 2*r-4: assert Z[d] == 0
        if 2*r-4 <= d < 3*r-4: assert Z[d] == int(d == 2*r-4)
        assert not (Fill[d] and Z[d])
        if d < r:
            assert A[d] == (d-1 if d%2 else 0)
        elif d == r:
            assert A[d] == r-1
        elif d < 2*r:
            vv = d-r
            assert A[d] <= (r-2 if vv%2 == 0 else 2*vv-2)
        else:
            assert A[d] <= 2*K
    # Check the stronger all-target energy theorem and the core multiplicity
    # bounds independently via quotient histograms for moderate sizes.
    all_target_ratio = None
    if r <= 97:
        arr = np.asarray(s, dtype=int)
        core = np.zeros(m+1, dtype=bool)
        core[2:B0+1] = True
        core[m-B0:m-1] = True
        assert int(sum(~core[1:])) == 2*K
        star = r*r+r-4
        exceptional = {(-2*bz)%t for bz in b[1:]}
        assert len(exceptional) == K and 0 not in exceptional
        all_energy = 0
        for d in range(1,m):
            vals = arr[1+d:m+1]-arr[1:m+1-d]
            all_hist = np.bincount(vals % m, minlength=m)
            all_energy += int(all_hist @ all_hist)
            mask = core[1+d:m+1] & core[1:m+1-d]
            core_hist = np.bincount(vals[mask] % t, minlength=t)
            assert core_hist[0] <= 3*K
            core_hist[0] = 0
            if d == star:
                assert max(core_hist[u] for u in exceptional) <= K+16
                for u in exceptional: core_hist[u] = 0
            assert max(core_hist) <= 16, (r,d,max(core_hist))
        assert all_energy <= 40*m*m
        all_target_ratio = all_energy / (m*m)
    # A concrete limitation: an all-target quadratic degree bound fails.
    if r >= 11:
        target_counts = Counter((s[n+2]-s[n])%m for n in range(1,m-1))
        assert target_counts[r+1] >= K//2-1 > 2
    spectral_text = ''
    if r <= 11:
        # The entire gap matrix is testable at these sizes; the odd/odd block
        # retains exact Wilson cancellation despite the large full norm.
        Rgap = np.zeros((m,m-1), dtype=int)
        for d in range(1,m):
            vals = [(s[n+d]-s[n])%m for n in range(1,m-d+1)]
            Rgap[:,d-1] = np.bincount(vals, minlength=m)
        T = np.fft.fft(Rgap, axis=0)[1:]
        assert abs(T.sum()/m - (C2-(m-1)/2)) < 1e-7*m
        op = np.linalg.svd(T, compute_uv=False)[0]
        assert op >= m/(m-1)*abs(C2-(m-1)/2)-1e-6
        inds = np.arange(1,m,2)
        block = T[np.ix_(inds-1,inds-1)]
        ro = Counter(s[int(d)] for d in inds)
        norm2 = np.linalg.svd(block,compute_uv=False)[0]**2
        exact = m/2*max(ro[a]+ro[(a+t)%m] for a in range(m))
        assert abs(norm2-exact) < 1e-6*max(1,exact)
        stable_rank = np.linalg.norm(T)**2 / op**2
        spectral_text = ' gap-op/m^1.5=%.6f stable-rank=%.3f' % (op/m**1.5,stable_rank)
    counts = np.bincount(np.asarray(s[1:], dtype=int), minlength=m)
    S = np.fft.fft(counts)
    assert np.max(np.abs(S[2::2])) <= 2*K*(sqrt(r)+1) + 1e-7
    assert np.max(np.abs(S[1::2])) <= 3*K + 1e-7
    assert abs(sum(abs(S[1:])**2) - 2*m*C2) <= 1e-7*m*(m+2*C2)
    is_field = is_prime(m+1)
    actual = ''
    if is_field:
        f=1; z=[]
        for n in range(1,m+1):
            f=f*n%(m+1); z.append(f)
        freq=Counter(z)
        ac2=sum(c*(c-1)//2 for c in freq.values())
        actual=' actual_range=%s actual_C2=%s' % (len(freq),ac2)
    energy_text = '' if all_target_ratio is None else ' all-target-E/m^2=%.6f' % all_target_ratio
    print('r=%s m=%s field=%s range=%s C2=%s C2/m^1.5=%.6f maxeven=%.3f maxodd=%.3f%s%s%s' %
          (r,m,is_field,R,C2,C2/m**1.5,np.max(abs(S[2::2])),np.max(abs(S[1::2])),energy_text,spectral_text,actual))

for r in [5,7,11,13,17,19,23,31,43,53,71,97]:
    gen(r)
print('All finite Bose-model and gap-category checks passed (not an asymptotic proof).')
