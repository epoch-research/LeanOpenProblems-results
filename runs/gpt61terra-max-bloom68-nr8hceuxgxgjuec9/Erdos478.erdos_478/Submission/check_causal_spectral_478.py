#!/usr/bin/env python3
"""Numerical checks for the causal/odd-time Fourier identities in Erdős 478.

Finite tests are sanity checks, not proofs.  No independence is assumed.
Uses NumPy; primitive-root tests are performed only for small primes.
"""
import math
import sys
import numpy as np


def prime(n):
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def primitive_root(p):
    q = p - 1
    fac = [d for d in range(2, q + 1) if q % d == 0 and prime(d)]
    for g in range(2, p):
        if all(pow(g, q // d, p) != 1 for d in fac):
            return g
    raise AssertionError("primitive root not found")


def close(a, b, scale, tol=3e-11):
    if abs(a - b) > tol * max(1.0, scale):
        raise AssertionError((a, b, abs(a-b), scale))


def check(p):
    assert prime(p) and p >= 5
    q, m = p - 1, 2 * (p - 1)
    u = 1 - 1/p
    # x_n=1/n!. Build backwards using Wilson: x_(p-1)=-1.
    x = np.zeros(q + 1, dtype=np.int64)
    x[q] = q
    for n in range(q, 0, -1):
        x[n-1] = (n * x[n]) % p
    assert x[0] == x[1] == 1
    assert np.all((x[1:] * np.arange(1, q + 1)) % p == x[:-1])

    eps = np.zeros(q+1, dtype=np.float64)
    first_of = np.zeros(p, dtype=np.int64)
    first_at = np.zeros(q+1, dtype=np.int64)
    prefix_count = np.zeros(q+1, dtype=np.int64)
    for n in range(1, q+1):
        a = x[n]
        if first_of[a] == 0:
            eps[n] = 1
            first_of[a] = n
        first_at[n] = first_of[a]
        prefix_count[n] = prefix_count[n-1] + int(eps[n])
    s_count = int(eps.sum())
    assert s_count == len(set(x[1:].tolist()))

    w = np.zeros(q+1)
    w[1:] = np.power(u, q - np.arange(1, q+1))
    W, F = w.sum(), np.dot(eps, w)
    repeat = 1 - eps
    D = np.dot(w[1:], repeat[1:] - prefix_count[:-1]/p)
    close(D, W - s_count, p)
    close(W, p * (1 - u**q), p)
    L_abs = np.dot(w[1:], np.abs(repeat[1:] - prefix_count[:-1]/p))
    # All new labels first is the universal fixed-support minimizer.
    front = sum(w[n+1] * n / p for n in range(1, s_count))
    front += sum(w[n+1] * (1 - s_count/p) for n in range(s_count, q))
    assert L_abs + 1e-10*p >= front

    prefix_w = np.cumsum(w)
    baseline_sign = sum(W - 2*prefix_w[j-1] - w[j]
                        for j in range(1, q+1) if eps[j])
    O = ((W - F) - baseline_sign/q)/2
    R = np.dot(w[1:], prefix_count[:-1])/(p*q)
    even = (W*(1-s_count/q) - (1-1/q)*F)/2
    close(D, even + O + R, p)
    assert 0 <= R < 1

    # Fourier convention: fft gives negative exponential; m*ifft positive.
    sign = np.zeros(m)
    sign[1:q] = 1
    sign[q+1:] = -1
    shat = np.fft.fft(sign)/m
    for t in range(-q+1, q):
        expected = (-1j/q / math.tan(math.pi*t/(2*q))) if (t % 2) else 0
        close(shat[t % m], expected, 1)
    assert abs(shat[q]) < 1e-12

    e_pad = np.zeros(m)
    w_pad = np.zeros(m)
    e_pad[1:q+1] = eps[1:]
    w_pad[1:q+1] = w[1:]
    A0 = np.fft.fft(e_pad)
    G0 = np.fft.ifft(w_pad) * m
    gap_mass = np.zeros(m)
    np.add.at(gap_mass, np.arange(1, q+1) - first_at[1:], w[1:])
    Z = np.fft.ifft(gap_mass) * m
    aggregate = Z - A0 * G0/q
    O_fft = np.dot(shat, aggregate)/2
    close(O_fft, O, p)

    # Fejer smoothing, with L chosen within the proved range.
    kdeg = min(q-1, max(2, int(p ** (2/3))))
    L = min(q//2, max(2, int(p ** (4/9))))
    assert 1 <= kdeg < q and 2 <= L <= q//2
    t_abs = np.minimum(np.arange(m), m-np.arange(m))
    taper = np.maximum(0, 1-t_abs/(kdeg+1))
    shat_k = shat*taper
    smooth = np.fft.ifft(shat_k*m)
    assert abs(smooth[0]) < 1e-12 and abs(smooth[q]) < 1e-12
    assert np.max(np.abs(smooth.imag)) < 1e-11
    assert np.max(np.abs(smooth)) <= 1 + 1e-11
    away = [d for d in range(m)
            if min(d, m-d, abs(d-q)) >= L]
    if away:
        assert max(abs(sign[d]-smooth[d]) for d in away) <= m/((kdeg+1)*(L-1)) + 1e-10
    O_k = np.dot(shat_k, aggregate)/2
    bound = L*(L-1)/2 + 5*(L-1) + p*m/((kdeg+1)*(L-1))
    assert abs(O - O_k) <= bound + 1e-8*p

    # Higher-order positive Jackson kernel: |D_H|^(2r), degree <= kdeg.
    # For r=1 this is the Fejer kernel; r>1 yields sharper tail control.
    r = 2
    H_j = kdeg//r + 1
    d_j = np.minimum(np.arange(m), m-np.arange(m))
    v = np.empty(m)
    v[0] = H_j
    nonzero = d_j != 0
    v[nonzero] = np.sin(np.pi*H_j*d_j[nonzero]/m) / np.sin(np.pi*d_j[nonzero]/m)
    kernel = (np.abs(v)/H_j)**(2*r)
    kernel /= np.mean(kernel)
    kappa = np.fft.fft(kernel)/m
    assert np.max(np.abs(kappa.imag)) < 1e-11
    assert kappa.real.min() > -1e-11 and kappa.real.max() < 1+1e-11
    assert np.max(np.abs(kappa[d_j > r*(H_j-1)]), initial=0) < 1e-11
    smoothed_j = np.fft.ifft(shat*kappa*m)
    assert abs(smoothed_j[0]) < 1e-11 and abs(smoothed_j[q]) < 1e-11
    O_j = np.dot(shat*kappa, aggregate)/2
    a = 2*r-1
    factor = 4*r/((2*r-1)*2**(2*r))
    jackson_bound = L*(L-1)/2 + 5*(L-1) + factor*p*(m/(H_j*(L-1)))**a
    assert abs(O-O_j) <= jackson_bound + 1e-8*p

    # Check the exact sourcewise grouping and its singleton lower bound.
    r = np.bincount(x[1:], minlength=p)
    rw = np.bincount(x[1:], weights=w[1:], minlength=p)
    sources = rw[r > 0]-1
    close(sources.sum(), D, p)
    assert np.all(rw[r >= 3] > 1)
    singles = int(np.count_nonzero(r == 1))
    assert singles >= 2*s_count-q
    neg = np.maximum(-sources, 0).sum()
    singleton_bound = singles-p*(1-u**singles)
    assert neg + 1e-10*p >= singleton_bound

    # Check short-gap collision bound and the sparse-source gap packing.
    h_max = min(q-1, L)
    c_short = [int(np.count_nonzero(x[1:q-d+1] == x[1+d:q+1]))
               for d in range(1, h_max+1)]
    assert all(c <= d for d, c in enumerate(c_short, 1))
    first_labels = x[np.flatnonzero(eps)]
    for K in sorted(set([1, max(1, s_count//8), max(1, s_count//2), s_count])):
        B = first_labels[:K]
        mass = int(np.maximum(r[B]-1, 0).sum())
        for H in sorted(set([1, max(1, int((p*K)**(1/3))), min(q, max(1, L))])):
            assert mass <= K*(q-1)/H + (H*H-1)/6 + 1e-8

    # Exhaust all character orthogonality and sample projected Fourier sums.
    if p <= 101:
        g = primitive_root(p)
        logs = np.zeros(p, dtype=np.int64)
        a = 1
        for z in range(q):
            logs[a] = z
            a = a*g % p
        assert a == 1
        chi = np.exp(2j*np.pi*np.outer(np.arange(q), logs[x])/q)
        t = 1
        A = np.sum(chi.conjugate()*eps[None, :] *
                   np.exp(-2j*np.pi*t*np.arange(q+1)/m)[None, :], axis=1)
        close(np.vdot(A,A), q*s_count, p*p)
        # T may be an arbitrary list of nonprincipal modes.
        T = sorted(set([1, max(1, q//3), q-1]))
        direct = 0j
        for h in T:
            accum = 0j
            for k in range(1, q+1):
                direct += w[k]*chi[h,k]*accum/q
                accum += eps[k]*np.conjugate(chi[h,k])
        H = np.zeros(m)
        H[1:q] = 1
        hhat = np.fft.fft(H)/m
        spectral = 0j
        for h in T:
            aa = np.zeros(m, dtype=complex)
            gg = np.zeros(m, dtype=complex)
            aa[1:q+1] = eps[1:]*chi[h,1:].conjugate()
            gg[1:q+1] = w[1:]*chi[h,1:]
            spectral += np.dot(hhat, np.fft.fft(aa)*np.fft.ifft(gg)*m)/q
        close(direct, spectral, p)
        # All nonprincipal modes plus the principal correction equal D.
        all_modes = 0j
        for h in range(1,q):
            accum = 0j
            for k in range(1,q+1):
                all_modes += w[k]*chi[h,k]*accum/q
                accum += eps[k]*np.conjugate(chi[h,k])
        close(all_modes + R, D, p)

    print(f"p={p:7d} S={s_count:7d} D/p={D/p:+.9f} "
          f"O/p={O/p:+.9f} Fejer_err={abs(O-O_k):.5g} "
          f"Jackson_err={abs(O-O_j):.5g} abs/p={L_abs/p:.9f}")


def check_reflected_model(p):
    """A nonfactorial first-occurrence model with Wilson and the gap cap.

    The actual multiplier order, multiplier permutation, and full Costas
    fail.  It is used only to test an obstruction, never as a factorial word.
    """
    assert prime(p) and p % 4 == 1 and p > 125
    q, t = p-1, (p-1)//2
    inv = np.zeros(p, dtype=np.int64)
    inv[1] = 1
    for n in range(2,p):
        inv[n] = (p-(p//n)*int(inv[p % n])) % p
    for a in range(2,p):
        ii = pow(a,q//4,p)
        if ii*ii % p == p-1:
            break
    x = np.zeros(q+1, dtype=np.int64)
    x[0], x[q], x[t] = 1, q, ii
    for n in range(1,t):
        x[n] = n
        x[q-n] = inv[n] if n % 2 else p-inv[n]
    reflected = np.where(np.arange(q+1) % 2 == 1, 1, p-1)
    assert np.all(x*x[::-1] % p == reflected)
    assert x[0] == x[1] == 1 and x[q] == p-1
    I, J = set(x[1:t].tolist()), set(x[t+1:q].tolist())
    assert len(I) == len(J) == t-1
    overlap = len(I & J)
    S = len(set(x[1:].tolist()))
    assert 2*(t-1)-overlap <= S <= 2*(t-1)-overlap+2

    # All gaps for small p; a deterministic sample for the larger examples.
    ds = range(1,q) if p <= 1009 else sorted(set(
        list(range(1,15)) + [q//8,q//4,q//3,q//2,3*q//4,q-3,q-2,q-1]))
    for d in ds:
        c = int(np.count_nonzero(x[1:q-d+1] == x[1+d:q+1]))
        assert c <= min(d,6)
        if d <= 5:
            assert c == 0

    eps = np.zeros(q+1)
    first = np.zeros(p, dtype=np.int64)
    for n in range(1,q+1):
        if first[x[n]] == 0:
            first[x[n]] = n
            eps[n] = 1
    assert int(eps.sum()) == S
    u = 1-1/p
    w = np.zeros(q+1)
    w[1:] = np.power(u, q-np.arange(1,q+1))
    W, F = w.sum(), np.dot(eps,w)
    pref = np.cumsum(eps)
    D = np.dot(w[1:], 1-eps[1:]-pref[:-1]/p)
    close(D, W-S, p)
    pref_w = np.cumsum(w)
    j = np.flatnonzero(eps)
    O = ((W-F) - np.sum(W-2*pref_w[j-1]-w[j])/q)/2
    R = np.dot(w[1:],pref[:-1])/(p*q)
    close(D, (W*(1-S/q)-(1-1/q)*F)/2 + O + R, p)
    multipliers = x[1:]*inv[x[:-1]] % p
    distinct_mult = len(set(multipliers.tolist()))
    assert distinct_mult < q   # Hence the nonzero-reflected full Costas fails.

    # The large asymptotic envelopes come from Kloosterman completion.
    envelope = 20*math.sqrt(p)*math.log(p)**2
    assert abs(S-3*p/4) <= envelope
    assert abs(distinct_mult-3*p/4) <= envelope
    F_lim = (1+math.exp(-.5))/2-math.exp(-1)
    O_lim = 3/8+math.exp(-.5)/4-11*math.exp(-1)/8
    assert abs(F-F_lim*p) <= envelope
    assert abs(O-O_lim*p) <= envelope
    print(f"model p={p:7d} S/p={S/p:.9f} D/p={D/p:+.9f} "
          f"F/p={F/p:.9f} O/p={O/p:.9f} "
          f"multiplier_distinct/p={distinct_mult/p:.9f}")


def main():
    primes = [5, 7, 11, 13, 17, 29, 59, 101, 257, 1009, 10007, 100003]
    if len(sys.argv) > 1:
        primes = [int(x) for x in sys.argv[1:]]
    for p in primes:
        check(p)
    for p in (137, 257, 1009, 10009):
        check_reflected_model(p)
    print("All causal, cotangent, Jackson, sparse-source and model checks passed.")


if __name__ == '__main__':
    main()
