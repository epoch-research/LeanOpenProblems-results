#!/usr/bin/env python3
"""Independent exact checks for Erdos672Audit.md; Python standard library only."""
from collections import Counter
from itertools import combinations
from math import comb, factorial, gcd, isqrt, prod


def primes_through(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b'\x00' * (((n-p*p)//p)+1)
    return [p for p in range(2, n + 1) if sieve[p]]


def squarefree_through(n):
    sf = bytearray(b'\x01') * (n + 1)
    sf[0] = 0
    for p in primes_through(isqrt(n)):
        sf[p*p:n+1:p*p] = b'\x00' * (((n-p*p)//(p*p))+1)
    return [a for a in range(1, n + 1) if sf[a]]


def sfcore(n):
    assert n > 0
    ans = 1
    for p in PRIMES:
        if p*p > n:
            break
        parity = 0
        while n % p == 0:
            parity ^= 1
            n //= p
        if parity:
            ans *= p
    if n > 1:
        ans *= n
    return ans


def vp(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def local_square(n, p):
    assert n > 0
    e = vp(n, p)
    if e % 2:
        return False
    u = n // p**e
    return u % 8 == 1 if p == 2 else pow(u % p, (p-1)//2, p) == 1


def budget(k):
    return prod(p**(2*((k+p-1)//p//2)) for p in PRIMES if p < k)


MAXK = 1469
PRIMES = primes_through(MAXK)
SF = squarefree_through(4*MAXK)
assert len(SF) >= MAXK
S = [1]
for a in SF[:MAXK]:
    S.append(S[-1] * a)
M = [0] + [budget(k) for k in range(1, MAXK+1)]
assert [k for k in range(4, 110) if S[k] <= M[k]] == [4, 8]
assert [(k, S[k], M[k]) for k in (4,8)] == [(4,30,36), (8,138600,176400)]

# Integer versions of all the stated radical comparisons.
assert 99**2 > 2 * 70**2
assert 45**32 > 2 * 44**32
assert 81 * 6**27 > 7**27
assert 25 * 99 * 45 * 6 < 31 * 70 * 44 * 7
assert 101**25 < 5 * 95**25
assert 6 * 31 * 95 < 7 * 25 * 101
assert 28**49 < 7 * 27**49
assert 10**110 * 4**11 > 5040 * 9**110 * 5**11

# Primewise check of the factorial/binomial upper bound, inclusive of p=2.
for k in range(2, 1001):
    L = k - k % 2
    for p in PRIMES:
        if p > k:
            break
        exponent = 2*((k+p-1)//p//2) if p < k else 0
        q, rem = divmod(k, p)
        vbin, ppower = 0, p
        while ppower <= L:
            vbin += L//ppower - 2*((L//2)//ppower)
            ppower *= p
        assert exponent <= q + vbin
        if exponent > q:
            assert exponent == q+1 and q % 2 == 1 and rem > 0
            assert L//p == q and vbin >= 1
            if p == 2:
                assert k % 4 == 3

# Exhaust the distinct support-only k=8 possibilities: equality is forced.
k = 8
supported = [prod(c) for r in range(5) for c in combinations((2,3,5,7),r)]
supported.sort()
minimal = []
for c in combinations(supported, 8):
    if prod(c) <= M[8]:
        minimal.append(c)
assert minimal == [(1,2,3,5,6,7,10,14)]
assert prod(minimal[0]) == M[8]
for n in range(8):
    for d in (1,3,5,7):
        vals = [(n+i*d) % 8 for i in range(8)]
        assert sum(v % 2 == 0 for v in vals) == 4
        assert vals.count(4) == 1
        assert sum(v % 4 == 0 for v in vals) == 2
print('height audit: independent sieve, exact rational bounds, p=2 carry and k=8 pass')

# Extra repetitions from S(k-2r+2)>M(k). The infinite tail follows from
# b_j <= 2j and the elementary increasing ratio in the accompanying note.
rows = [(2,26,220),(3,49,354),(4,75,498),(5,99,649),
        (6,125,806),(7,135,966),(8,169,1131),(9,189,1299),(10,225,1469)]
for r, first, tail in rows:
    for k in range(first, tail):
        assert S[k-2*r+2] > M[k], (r,k)
    e = 2*r-2
    assert tail > 10*e
    assert 10**tail * 4**11 > 5040 * 9**tail * 5**11 * (2*tail)**e
print('multi-collision tail certificates: r=2..10, all finite intervals pass')

# Sharper k=110 incidence bound, also for an arbitrary 81-term block.
k, L = 110, 81
P = [p for p in PRIMES if p < k]
def freq(p):
    return 2*((k+p-1)//p//2)
globalB = 16 + sum(freq(p) for p in P if p > 7)
windowB = 16 + sum(min((L+p-1)//p, freq(p)) for p in P if p > 7)
assert (globalB, windowB) == (94,80)
assert S[102] > M[110] and S[101] <= M[110]
print('k=110: global 94-core bound; each length-81 window has <=80 cores')
# Refine the window using 105|gcd(105,210): no block of length 73
# can contain both of those cores, so at most 15 cores divide 210.
# Among the larger primes, the following exhaustive bit-mask search proves
# that at least two of the individual incidence capacities are lost to
# short residue classes or intersections. Only Python integers are used.
Q = (11,13,17,19,23,29,31,59,61,67,71)
L73 = 73
qopts, qcaps = [], []
for prime in Q:
    cap = min((L73+prime-1)//prime, freq(prime))
    assert cap == (L73+prime-1)//prime
    qcaps.append(cap)
    options = []
    for residue in range(prime):
        mask = sum(1<<i for i in range(residue,L73,prime))
        deficit = cap-mask.bit_count()
        assert deficit >= 0
        if deficit <= 1:
            options.append((mask,deficit))
    qopts.append(options)
assert qcaps == [7,6,5,4,4,3,3,2,2,2,2]
qnodes = 0
def low_loss_assignment(todo,used,loss):
    global qnodes
    qnodes += 1
    if not todo:
        return True
    best, bestidx = None, None
    for t in range(len(Q)):
        if todo>>t & 1:
            choices = [(m,c) for m,c in qopts[t]
                       if loss+c+(m&used).bit_count() <= 1]
            if best is None or len(choices) < len(best):
                best,bestidx = choices,t
                if not best:
                    return False
    return any(low_loss_assignment(todo^(1<<bestidx),used|m,
                                   loss+c+(m&used).bit_count())
               for m,c in best)
assert not low_loss_assignment((1<<len(Q))-1,0,0)
assert qnodes == 42458
witness = (0,0,2,5,8,9,6,10,3,4,1)
union = 0
for prime,residue in zip(Q,witness):
    union |= sum(1<<i for i in range(residue,L73,prime))
assert sum(qcaps)-union.bit_count() == 2
others = sum(min((L73+p-1)//p, freq(p)) for p in P if p>7 and p not in Q)
assert sum(qcaps) == 40 and others == 19
assert 15+(sum(qcaps)-2)+others == 72
print('k=110 stronger: every length-73 window has at most 72 cores;')
print('11-prime covering search: 42458 nodes; exact loss-two witness checked')
# If r of {2,3,5,7} divide d, at most 2^(4-r) small-supported
# classes remain; primes >7 are conservatively all retained.
for r, expected in enumerate(((81,80),(57,56),(49,48),(43,42),(41,40))):
    for length in range(1,111):
        bound = 2**(4-r) + sum(min((length+p-1)//p, freq(p)) for p in P if p>7)
        if bound < length:
            assert (length,bound) == expected
            break
    else:
        raise AssertionError(r)
# The 57-block bound plus Sylvester--Schur excludes d=3,4 for n>110.
assert 3136*3**2 + 224*3 < 4*113**2
assert 3136*4**2 + 224*4 == 51072 < 4*113**2 == 51076
# For n<=110 the displayed primes are actual isolated terms.
for step in (3,4):
    for first in range(1,111):
        if gcd(first,step) != 1:
            continue
        witness = ({1:127,2:113}[first%3] if step==3
                   else {1:113,3:127}[first%4])
        assert witness > 110 and witness in PRIMES
        assert (witness-first) % step == 0
        idx=(witness-first)//step
        assert 0 <= idx < 110
        assert all((first+i*step) % witness for i in range(110) if i!=idx)
print('d-dependent window counts and d=3,4 prime-witness edge cases pass')

# A fixed all-prime, full-unit boundary model, including every 4-AP and
# every shifted/dilated eight-factor obstruction, at the first open length.
R = sfcore(factorial(k-1))
assert R == 169343656848598816333026188062305 and R > 2*(k-1)
A = [R] + [sfcore(i) for i in range(1,k)]
AA = prod(A)
assert isqrt(AA)**2 == AA and all(a in SF for a in A[1:])
counts = Counter(A)
assert len(counts) == 69 and sum(m//2 for m in counts.values()) == 27
pattern8 = (0,3,5,6,9,10,12,15)

def square_core_product(indices):
    z = prod(A[i] for i in indices)
    return isqrt(z)**2 == z

count4 = count7 = count8 = 0
for h in range(1,(k-1)//3+1):
    for start in range(k-3*h):
        assert not square_core_product(start+j*h for j in range(4))
        count4 += 1
for h in range(1,(k-1)//6+1):
    for start in range(k-6*h):
        assert len({A[start+j*h] for j in range(7)}) >= 3
        count7 += 1
for h in range(1,(k-1)//15+1):
    for start in range(k-15*h):
        assert not square_core_product(start+j*h for j in pattern8)
        count8 += 1
assert (count4,count7,count8) == (1962,954,350)
matching = [(1,4),(2,8),(3,12),(5,20),(6,24),(7,28),(10,40),(11,44)]
assert len(set(i for ab in matching for i in ab)) == 16
assert all(A[i] == A[j] for i,j in matching)
assert all(len(set(A[start:start+81])) <= 80 for start in range(30))
assert all(len(set(A[start:start+73])) <= 72 for start in range(38))
# Geometric branch data: the seven disjoint pair ratios and the global
# product are independent in F_2, with one bit per distinct quadratic B_t.
basis = [sum(1<<i for i in range(k) if i not in matching[0])]
basis += [(1<<a)|(1<<b) for a,b in matching[1:]]
assert all(reduce_xor != 0 for reduce_xor in
           [__import__('functools').reduce(int.__xor__,
            (basis[i] for i in range(8) if bits>>i&1),0)
            for bits in range(1,1<<8)])
assert 2*(k-2) == 216
assert 1+2**7*(k-4) == 13569
# z=2 on the anchored boundary: B_t(2)=3t, all seven ratios are 4.
assert all((4-t)+(t-1)*4 == 3*t for t in range(k))
assert all(v == 4*u for u,v in matching[1:])
print(f'k=110 boundary model: {count4} four-AP and {count8} eight-pattern products nonsquare;')
print(f'all {count7} seven-APs use >=3 cores; 27 disjoint pairs')

# Test the canonical repeated-pair parametrization, gcd, square-product
# equivalence and a|h on many genuine small primitive APs.
def is_square(n):
    return n >= 0 and isqrt(n)**2 == n

pairs = positive = 0
for length in range(3, 11):
    for n in range(1, 61):
        for d in range(1, 26):
            if gcd(n,d) != 1:
                continue
            T = [n+i*d for i in range(length)]
            cores = [sfcore(t) for t in T]
            for i in range(length):
                for j in range(i+1,length):
                    if cores[i] != cores[j]:
                        continue
                    a, h = cores[i], j-i
                    xi, xj = isqrt(T[i]//a), isqrt(T[j]//a)
                    assert a*xi*xi == T[i] and a*xj*xj == T[j]
                    g0 = gcd(xi,xj)
                    X, Y = xi//g0, xj//g0
                    H = Y*Y-X*X
                    G = gcd(h,H)
                    assert a and h % a == 0 and (h//a) % (g0*g0) == 0
                    assert d == H//G and n == (j*X*X-i*Y*Y)//G
                    B = [(j-t)*X*X+(t-i)*Y*Y for t in range(length)]
                    assert all(G*T[t] == B[t] for t in range(length))
                    P0 = prod(B[t] for t in range(length) if t not in (i,j))
                    same = is_square(prod(T))
                    assert same == is_square((G if length % 2 else 1)*P0)
                    pairs += 1
                    positive += same
assert positive > 0  # e.g. the primitive 3-AP 1,25,49
assert is_square(1*25*49)
print('canonical pair parametrization:',pairs,'small primitive repeated pairs checked;',positive,'in square products')

# A primitive *actual* length-110 AP satisfying the stronger height bound,
# exact global square pair, every fixed-kernel local unit equation at p<110,
# and a designated p>110 to exponent 2, but with another q>110 to exponent 1.
s = 8 * factorial(k-1)
M0 = 3 * R * s*s
p, q = 113, 127
assert p in PRIMES and q in PRIMES and gcd(M0,p*q) == 1
up = ((p-1)*pow(M0,-1,p*p)) % (p*p)
uq = ((q-4+M0)*pow(4*M0,-1,q*q)) % (q*q)
u = (up+p*p*((uq-up)*pow(p*p,-1,q*q) % (q*q))) % (p*p*q*q)
if u == 0:
    u += p*p*q*q
x, y = 1+M0*u, 2*(1+M0*u)-M0
assert 1 < x < y < 2*x and gcd(x,y) == 1
assert (y*y-x*x) % 3 == 0 and (4*x*x-y*y) % 3 == 0
d, n = (y*y-x*x)//3, (4*x*x-y*y)//3
assert n > k and d > 0 and gcd(n,d) == 1
assert all(d % prime == 1 for prime in P)
assert n+d == x*x and n+4*d == y*y and 4*n < 9*d*d
assert 4*(n+29*d) < 6400*d*d
assert 4*(n+37*d) < 5184*d*d
T = [n+i*d for i in range(k)]
assert all(t % a == 0 for t,a in zip(T,A))
for prime in P:
    assert all(local_square(t//a,prime) for t,a in zip(T,A))
    es = [vp(t,prime) for t in T]
    assert sum(es) % 2 == 0
    mod = 8 if prime == 2 else prime
    unit = prod((t//prime**e) % mod for t,e in zip(T,es)) % mod
    assert unit == 1 if prime == 2 else pow(unit,(prime-1)//2,prime) == 1
assert vp(T[1],p) == 2 and all(T[i] % p for i in range(k) if i != 1)
assert vp(T[0],q) == 1 and all(T[i] % q for i in range(1,k))
print('actual AP: p<=109 full unit equations; T_1,T_4 squares; v_113(F)=2, v_127(F)=1')
print('u=',u,'; digits(n,d)=',len(str(n)),len(str(d)))
print('all independent certificates passed')
