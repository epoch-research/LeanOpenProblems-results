# Sage exact checks for MarkedRootSum478.md, not proofs of asymptotics.
from sage.all import *

R = PolynomialRing(ZZ, 'x')
x = R.gen()
RRR = RealField(256)
F = {d: prod(x+j for j in range(1, d+1))-1 for d in range(1, 19)}
root_tests = 0
for d in range(7, 19):
    roots = sorted(F[d].roots(AA, multiplicities=False), reverse=True)
    assert len(roots) == d
    amin = factorial((d-1)//2)*factorial(d//2)
    assert amin > 4*(d-1)
    for j in range(1, d+1):
        A = factorial(j-1)*factorial(d-j)
        t = roots[j-1]+j
        assert abs(t) < QQ(2)/A
        assert (t > 0) if j % 2 else (t < 0)
        # Verify the translated algebraic unit norm exactly.
        assert abs(F[d](-j)) == 1
        # Check the claimed height asymptotics numerically at high precision;
        # roots themselves are certified real-algebraic Sage objects.
        ht = sum(max(RRR(0), log(abs(RRR(alpha)+j)))
                 for alpha in roots)/d
        main = log(RRR(A))/d
        bound = 16*sum(QQ(1)/k for k in range(1, d))/(d*amin)
        assert abs(ht-main) < RRR(bound)
        root_tests += 1
    h = sum(max(RRR(0), log(abs(RRR(alpha)))) for alpha in roots)/d
    main = log(RRR(factorial(d)))/d
    bound = 16*sum(QQ(1)/k for k in range(1, d+1))/(d*amin)
    assert abs(h-main) < RRR(bound)
    D = F[d].discriminant()
    assert D > 0
    B = prod(factorial(k) for k in range(1, d))
    rel_log = abs(log(RRR(D)/RRR(B*B)))
    disc_bound = 16*d*sum(QQ(1)/k for k in range(1, d))/amin
    assert rel_log <= RRR(disc_bound)

resultant_tests = 0
for H in range(2, 16):
    B = ZZ(1)
    for d in range(1, H):
        for e in range(d+1, H+1):
            Rde = F[d].resultant(F[e])
            assert Rde != 0
            assert abs(Rde) <= 2^d*(2*H+1)^(d*(e-d))
            if e == d+1:
                assert Rde == (-1)^(d+1)
            B *= abs(Rde)
            resultant_tests += 1
    assert B <= 2^binomial(H+1, 3)*(2*H+1)^binomial(H+2, 4)

character_tests = 0
split_tests = 0
for p in prime_range(3, 350):
    K = GF(p)
    for k in range(1, 9):
        d = 2*k
        if d >= p:
            continue
        roots = F[d].change_ring(K).roots(multiplicities=False)
        if len(roots) == d:
            a = prod(K(2*j-1)/K(2) for j in range(1, k+1))
            val = a^2-(-1)^k
            assert val != 0 and val.is_square()
            character_tests += 1
    # Verify the exact positive-Toeplitz simultaneous-splitting inequality.
    for H in range(1, min(12, p-1)+1):
        if all(len(F[d].change_ring(K).roots(multiplicities=False)) == d
               for d in range(1, H+1)):
            rhs = 1/(2*sin(RRR.pi()/(2*(H+1)))^2)
            assert RRR(p) >= rhs
            split_tests += 1

# Two same-start common roots at a prime much larger than both degrees.
p = ZZ(678334693)
assert p.is_prime()
f6, f12 = F[6], F[12]
assert f6.resultant(f12) == 2^6*3^6*10331*p^2
common = gcd(f6.change_ring(GF(p)), f12.change_ring(GF(p)))
y = common.parent().gen()
assert common == y^2+13*y+323030985
assert sorted(common.roots(multiplicities=False)) == [186158894, 492175786]
assert sum(ZZ(a) for a in common.roots(multiplicities=False)) == p-13

# The documented small simultaneous-splitting prime.
assert all(len(F[d].change_ring(GF(449)).roots(multiplicities=False)) == d
           for d in (1, 2, 3, 4))
print('certified real-root/unit/height tests:', root_tests)
print('exact resultant tests:', resultant_tests)
print('even-degree split-character tests:', character_tests)
print('simultaneous-splitting Gram tests:', split_tests)
print('p=449 splits F_1,...,F_4. All checks passed.')
