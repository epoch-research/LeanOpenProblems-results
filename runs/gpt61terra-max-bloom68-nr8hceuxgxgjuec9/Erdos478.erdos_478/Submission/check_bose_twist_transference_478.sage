# Run with: sage Submission/check_bose_twist_transference_478.sage
# Finite consistency checks for BoseTwistTransference478.md.  They are not
# proofs of the asymptotic statements.  Spec.lean is not modified.
from sage.all import GF, is_prime
from collections import Counter
import itertools
import math
import random
import numpy as np


def build(ell, seed=None, assignment=None):
    ell = int(ell)
    assert not (seed is not None and assignment is not None)
    q = int(2 * (ell*ell - 1))
    T, K = q // 2, ell - 1
    field = GF(ell*ell, 'z')
    theta = field.multiplicative_generator()
    logarithm = {}
    x = field.one()
    for j in range(T):
        logarithm[x] = j
        x *= theta
    assert x == 1 and len(logarithm) == T
    B = [(logarithm[theta + field(z)] - logarithm[theta]) % T
         for z in range(ell)]
    assert B[0] == 0 and len(set(B)) == ell
    H = {j * (ell+1) for j in range(K)}
    diffs = [(x-y) % T for x in B for y in B if x != y]
    assert len(set(diffs)) == ell*K
    assert set(diffs) == set(range(T)) - H
    assert set(B) & H == {0}
    assert set(B) & {(-x) % T for x in B} == {0}
    # The exact character-square identity (7), using FFT only as a check.
    chars = np.fft.fft(np.bincount(B, minlength=T))
    sq = abs(chars[1:])**2
    assert all(min(abs(float(v)-1), abs(float(v)-ell)) < 1e-6 for v in sq)
    labels = B[:]
    sign = [0] * ell
    if seed is not None:
        rng = random.Random(int(seed))
        values = labels[1:]
        rng.shuffle(values)
        labels = [0] + values
        sign = [0] + [rng.randrange(2) for _ in range(K)]
    if assignment is not None:
        permutation, signs = assignment
        assert sorted(permutation) == list(range(1, ell))
        assert len(signs) == K and set(signs) <= {0, 1}
        labels = [0] + [B[j] for j in permutation]
        sign = [0] + list(signs)
    s = [0, 0]
    label_at = [0, 0]
    for a in range(1, ell):
        for j in range(1, ell+1):
            z = a*j % ell
            s.append(int((labels[z] + (a+sign[z])*T) % q))
            label_at.append(z)
    J = 1 + K*ell
    assert len(s) == J+1 and s[J] == 0
    w = [0]
    for j in range(1, K//2+1):
        w.append(K-j)
        if j != K//2:
            w.append(j)
    assert len(w) == K and w[-1] == K//2
    assert {(w[j]-w[j-1]) % K for j in range(1, K)} == set(range(1, K))
    for j in range(1, K):
        s.append(int((ell+1)*w[j]))
        label_at.append(-1)  # special filler, not a Bose label
    assert len(s) == T+1 and s[T] == T//2
    s.extend([None]*T)
    label_at.extend([None]*T)
    for i in range(T):
        s[q-i] = int(((i+1)*T-s[i]) % q)
        label_at[q-i] = label_at[i]
    assert all(v is not None for v in s + label_at)
    s = np.asarray(s, dtype=np.int64)
    label_at = np.asarray(label_at, dtype=np.int64)
    increments = (s[1:] - s[:-1]) % q
    assert increments[0] == 0
    assert sorted(increments.tolist()) == list(range(q))
    assert all(int((increments[q-i]-increments[i-1]) % q) == T
               for i in range(1, q+1))
    assert all(int((s[i]+s[q-i]-(i+1)*T) % q) == 0
               for i in range(q+1))
    return s, label_at


def coset_mean_root_identity(s, collision_counts, index, residue):
    q = len(s)-1
    assert q % index == 0 and 0 <= residue < index
    numerator = 0
    for d in range(1, q):
        g = math.gcd(d*index, q)
        v = (s[1+d:q+1] - s[1:q+1-d] + d*residue) % g
        numerator += g * int(np.count_nonzero(v == 0))
    # Both are the coset mean, multiplied by q.
    assert numerator == index * sum(collision_counts[residue::index])


def verify(ell, seed):
    ell, seed = int(ell), int(seed)
    reference, _ = build(ell)
    s, labels = build(ell, seed)
    q, K = len(s)-1, ell-1
    # Same equality relation, not just same support or total collision count.
    for i in range(q+1):
        assert np.array_equal(s == s[i], reference == reference[i])
    counts = Counter(s[1:].tolist())
    C0 = sum(v*(v-1)//2 for v in counts.values())
    assert C0 == K**3//2 + K**2//4 + 3*K
    assert len(counts) == 11*K//2
    actual_same_labels = Counter(int(x) for x in labels[1:] if x > 0)
    assert len(actual_same_labels) == K
    assert set(actual_same_labels.values()) == {2*K}
    dstar = ell*ell + ell - 4
    assert math.gcd(dstar, q) <= 2*(ell-3)
    max_nonexceptional = 0
    all_target_energy = 0
    for d in range(1, q):
        differences = (s[1+d:q+1]-s[1:q+1-d]) % q
        gap_counts = np.bincount(differences, minlength=q)
        assert int(gap_counts[0]) <= d
        all_target_energy += int(gap_counts @ gap_counts)
        left, right = labels[1:q+1-d], labels[1+d:q+1]
        n_same = int(np.count_nonzero((left > 0) & (left == right)))
        if d != dstar:
            max_nonexceptional = max(max_nonexceptional, n_same)
            assert n_same <= 6*ell
        else:
            assert n_same == K*K
    assert all_target_energy <= 40*q*q
    # The filler has many gap-two pairs at an even, hence reachable, target.
    if ell >= 11:
        differences = (s[3:q+1]-s[1:q-1]) % q
        filler_count = int(np.count_nonzero(differences == ell+1))
        assert filler_count >= K//2-1 > 2
        bad_twist = (-(ell+1)//2) % (q//2)
        assert (2*bad_twist + ell+1) % q == 0
        assert int(np.count_nonzero((differences+2*bad_twist) % q == 0)) > 2
    n = np.arange(1, q+1, dtype=np.int64)
    cs, max_fibre, max_fft = [], 0, 0.0
    for u in range(q):
        hist = np.bincount((s[1:]+u*n) % q, minlength=q)
        cs.append(int(hist @ (hist-1) // 2))
        max_fibre = max(max_fibre, int(max(hist)))
        max_fft = max(max_fft, float(max(abs(np.fft.fft(hist)[1:]))))
    assert cs[0] == C0
    for index in (1, 2, 3, 4, 6):
        if q % index == 0:
            for residue in range(index):
                coset_mean_root_identity(s, cs, index, residue)
    tau = sum(q % d == 0 for d in range(1, q+1))
    max_normalized_coset_error = 0.0
    for index in range(1, q+1):
        if q % index:
            continue
        for residue in range(index):
            mean = sum(cs[residue::index]) / (q//index)
            ratio = abs(mean-(q-1)/2) / (
                index*tau*q**0.75*math.sqrt(math.log(2*q)))
            max_normalized_coset_error = max(max_normalized_coset_error, ratio)
    return {
        'ell': ell, 'q': q, 'p=q+1_prime': bool(is_prime(q+1)),
        'C2_at_1': C0, 'support_at_1': len(counts),
        'twist_mean': round(sum(cs)/q, 6),
        'baseline': (q-1)/2,
        'max_fibre_all_twists': max_fibre,
        'max_character_twist': round(max_fft, 4),
        'dstar_same_label_pairs': K*K,
        'max_other_same_label_pairs': max_nonexceptional,
        'energy_over_q2': round(all_target_energy/(q*q), 6),
        'max_coset_error_normalized': round(max_normalized_coset_error, 6),
    }


def check_matrix_factorial_moments():
    # Exhaustively verify (16) for random nonnegative matrices with row sums <=1.
    rng = random.Random(int(478))
    checks = 0
    for K in range(2, 8):
        mat = []
        for _ in range(K):
            row = [rng.random() for _ in range(K)]
            scale = max(1, sum(row))
            mat.append([x/scale for x in row])
        for j in range(1, K//2+1):
            total = 0.0
            permutations = list(itertools.permutations(range(K)))
            for pi in permutations:
                y = [mat[z][pi[z]] for z in range(K)]
                total += sum(math.prod(y[i] for i in I)
                             for I in itertools.combinations(range(K), j))
            lhs = total/len(permutations)
            falling = math.prod(range(K-j+1, K+1))
            bound = K**j/(math.factorial(j)*falling)
            assert lhs <= bound + 1e-12
            checks += 1
    return checks


def check_exact_small_ensemble():
    # Independently compare all 4!*2^4 words against the local two-label
    # expectation and coset root equation.  This validates (12)--(14) at q=48.
    from fractions import Fraction
    ell, K, q = 5, 4, 48
    T = q//2
    J = 1+K*ell
    reference, lab = build(ell)
    bose = [int(reference[1+j] % T) for j in range(1, ell)]
    eps, const = {}, {}
    for i in range(1, q+1):
        z = int(lab[i])
        if z <= 0:
            continue
        eps[i] = 1 if 2 <= i <= J else -1
        assert 2 <= i <= J or q-J <= i <= q-2
        t = int((reference[i]-eps[i]*bose[z-1]) % q)
        assert t in (0, T)
        const[i] = t//T
    twists = np.arange(1, q+1, dtype=np.int64)
    total_c = np.zeros(q, dtype=np.int64)
    count = 0
    for perm in itertools.permutations(range(1, ell)):
        for signs in itertools.product((0, 1), repeat=K):
            word, _ = build(ell, assignment=(perm, signs))
            for u in range(q):
                hist = np.bincount((word[1:]+u*twists) % q, minlength=q)
                total_c[u] += int(hist @ (hist-1) // 2)
            count += 1
    assert count == math.factorial(K)*2**K
    cosets = [(s, b) for s in (1, 2, 3, 4, 6, 8) for b in range(s)]
    local = {sb: Fraction(int(0)) for sb in cosets}
    for i in range(1, q+1):
        for j in range(i+1, q+1):
            d = j-i
            zi, zj = int(lab[i]), int(lab[j])
            if zi <= 0 and zj <= 0:
                pairs = [(int(reference[i]), int(reference[j]))]
            elif zi > 0 and zj > 0 and zi == zj:
                pairs = [((eps[i]*x+(const[i]+sgn)*T) % q,
                          (eps[j]*x+(const[j]+sgn)*T) % q)
                         for x in bose for sgn in (0, 1)]
            elif zi > 0 and zj > 0:
                pairs = [((eps[i]*x+(const[i]+a)*T) % q,
                          (eps[j]*y+(const[j]+b)*T) % q)
                         for x in bose for y in bose if x != y
                         for a in (0, 1) for b in (0, 1)]
            elif zi > 0:
                pairs = [((eps[i]*x+(const[i]+a)*T) % q, int(reference[j]))
                         for x in bose for a in (0, 1)]
            else:
                pairs = [(int(reference[i]), (eps[j]*y+(const[j]+b)*T) % q)
                         for y in bose for b in (0, 1)]
            for s, b in cosets:
                g = math.gcd(s*d, q)
                good = sum((y-x+d*b) % g == 0 for x, y in pairs)
                local[s, b] += Fraction(int(g*good), int(q*len(pairs)))
    for s, b in cosets:
        observed = Fraction(int(s*int(sum(total_c[b::s]))), int(q*count))
        assert local[s, b] == observed, (s, b, local[s, b], observed)
    return count, len(cosets), str(local[1, 0])


print('elementary-symmetric permutation matrix checks:', check_matrix_factorial_moments())
print('exact small ensemble (words, cosets, expected full mean):', check_exact_small_ensemble())
for ell in [5, 7, 11, 13, 17, 23, 31]:
    print(verify(ell, 20261129+ell), flush=True)
print('All finite Bose transference checks passed; these are not asymptotic proofs.')
