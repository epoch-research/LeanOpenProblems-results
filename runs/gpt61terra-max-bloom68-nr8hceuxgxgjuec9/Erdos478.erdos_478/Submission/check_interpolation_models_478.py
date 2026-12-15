#!/usr/bin/env python3
"""Finite demonstrations of the symmetry/jet/range constructions in the note.

The proof of matching all prescribed moments uses Weil's Kloosterman bound;
this script instead solves two moment equations by a small finite search.
"""
import math
import random
from collections import Counter, defaultdict
from sympy import primitive_root

P = 1009
B = 3                      # retain 0!,1!,2! and their reflected partners
K = 2                      # retain the top two monomial/Newton coefficients
L = 3*K
Q = P-1
M = Q//2
RNG = random.Random(478)


def factorials():
    values = [1]*P
    for n in range(1, P):
        values[n] = values[n-1]*n % P
    return values

FACT = factorials()
TARGET = [sum((pow(n,j,P)*FACT[n]) for n in range(P)) % P for j in range(K)]
assert TARGET[1] == P-1  # coefficient of X^(p-2) is -TARGET[1] = 1
DEGREE = P-1 if TARGET[0] else P-2
RESERVED = list(range(B, B+L))


def pair(word, n, u):
    assert 0 <= n < M and 1 <= u < P
    sign = P-1 if n % 2 == 0 else 1
    word[n] = u
    word[Q-n] = sign*pow(u,-1,P) % P


def baseline():
    word = [None]*P
    for n in range(M):
        pair(word,n,FACT[n] if n < B else 1)
    word[M] = FACT[M]
    return word


def contribution(n,u):
    sign = P-1 if n % 2 == 0 else 1
    v = sign*pow(u,-1,P) % P
    return ((u+v)%P, (n*u+(Q-n)*v)%P)


def moments(word):
    return [sum(pow(n,j,P)*word[n] for n in range(P))%P for j in range(K)]


def force_two_moments(word):
    # Six pairs are reserved. Vary three explicitly and, if necessary,
    # randomize the other three and repeat. This is just a finite checker.
    n1,n2,n3,*extra = RESERVED
    c1 = [None]+[contribution(n1,u) for u in range(1,P)]
    c2 = [None]+[contribution(n2,u) for u in range(1,P)]
    c3 = [None]+[contribution(n3,u) for u in range(1,P)]
    lookup = defaultdict(list)
    for u in range(1,P):
        lookup[c3[u][0]].append(u)
    for attempt in range(20):
        if attempt:
            for n in extra:
                pair(word,n,RNG.randrange(1,P))
        current = moments(word)
        old = [contribution(n,word[n]) for n in (n1,n2,n3)]
        wanted = [(TARGET[j]-current[j]+sum(a[j] for a in old))%P
                  for j in range(2)]
        for u in range(1,P):
            a = c1[u]
            for v in range(1,P):
                b = c2[v]
                for w in lookup[(wanted[0]-a[0]-b[0])%P]:
                    if (a[1]+b[1]+c3[w][1])%P == wanted[1]:
                        pair(word,n1,u)
                        pair(word,n2,v)
                        pair(word,n3,w)
                        assert moments(word) == TARGET
                        return
    raise RuntimeError('finite three-variable search found no solution')


def quotient_set(values):
    return {(a*pow(b,-1,P))%P for a in values for b in values}


def check(word):
    assert word[:B] == FACT[:B]
    assert word[M] == FACT[M]
    assert all(1 <= a < P for a in word)
    for n in range(M):
        sign = P-1 if n%2 == 0 else 1
        assert word[n]*word[Q-n] % P == sign
    actual_moments = moments(word)
    assert actual_moments == TARGET
    # The coefficients of X^(p-1) and X^(p-2) are the negatives
    # of these two moments; the second is nonzero for the factorial map.
    leading, second = [(-moment) % P for moment in actual_moments]
    assert second == 1
    assert (P-1 if leading else P-2) == DEGREE
    image = set(word[1:])
    assert image == set(word)       # g(0)=g(1)=1
    assert len(quotient_set(image)) == Q
    return image


def low_model():
    word = baseline()
    h = math.isqrt(Q)
    if h*h < Q:
        h += 1
    g = int(primitive_root(P))
    limit = (Q-1+h-1)//h
    exponents = set(range(h)) | {j*h % Q for j in range(limit+1)}
    difference_basis = {pow(g,j,P) for j in exponents}
    assert len(quotient_set(difference_basis)) == Q
    available = list(range(B+L, M))
    assert len(available) >= len(difference_basis)
    for n,u in zip(available, sorted(difference_basis)):
        pair(word,n,u)
    force_two_moments(word)
    image = check(word)
    assert difference_basis <= image
    return len(image),len(difference_basis)


def high_model():
    word = baseline()
    free = list(range(B+L, M))
    even = [n for n in free if n%2 == 0]
    odd = [n for n in free if n%2 == 1]
    seen = set()
    for a in range(1,P):
        if a in seen:
            continue
        inv = pow(a,-1,P)
        orbit = {a,(-a)%P,inv,(-inv)%P}
        seen |= orbit
        if len(orbit) != 4:
            continue
        if len(even) >= 2:
            starts,sign = even,P-1
        elif len(odd) >= 2:
            starts,sign = odd,1
        else:
            break
        remaining = set(orbit)
        while remaining:
            u = min(remaining)
            v = sign*pow(u,-1,P) % P
            assert v != u and v in remaining
            remaining.remove(u)
            remaining.remove(v)
            pair(word,starts.pop(),u)
    force_two_moments(word)
    image = check(word)
    assert len(image) >= P-1-2*(B+L)-8
    return len(image)


def poisson_samples(count=20):
    supports=[]
    occupancies=[]
    for _ in range(count):
        word = baseline()
        for n in range(B+L,M):
            pair(word,n,RNG.randrange(1,P))
        force_two_moments(word)
        image = check(word)
        supports.append(len(image))
        mult = Counter(word)
        occupancies.append([sum(mult.get(a,0)==j for a in range(P))
                            for j in range(4)])
    return supports, occupancies

if __name__ == '__main__':
    low,basis = low_model()
    high = high_model()
    supports,occupancies = poisson_samples()
    print('p =', P, 'prescribed moments =', TARGET)
    print('difference basis size =',basis,'; low-support size =',low)
    print('high-support size =',high)
    print('20 reflected/jet-matched sample supports:',supports)
    print('sample mean support =',sum(supports)/len(supports),
          '; iid prediction ~', round((1-math.exp(-1))*P,2))
    print('mean N_0,...,N_3 =', [round(sum(row[j] for row in occupancies)/len(occupancies),2)
                                  for j in range(4)])
    print('All reflection, moments, degree, ratio-set and support checks passed.')
