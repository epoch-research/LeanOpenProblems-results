#!/usr/bin/env python3
"""Symbolic characteristic-two checks (requires SymPy)."""
from sympy import Poly, expand, reduced, symbols

x, u, k, a, b, eta, xi, delta, lam, w = symbols('x u k a b eta xi delta lam w')
variables = (x, u, k, a, b, eta, xi, delta, lam, w)

def equal_mod_two(lhs, rhs):
    assert Poly(expand(lhs - rhs), *variables, modulus=2).is_zero

L = lambda z: z**2 + k*z
P = lambda z: L(z)**3
lam_u = L(u)
target = P(x) + P(x + u) + a*x + b*(x + u) + eta + xi
linearized = lam_u**3 + lam_u**2*L(x) + lam_u*L(x)**2 + (a+b)*x + b*u + eta + xi
equal_mod_two(target, linearized)
expanded_quartic = lam*x**4 + (lam**2 + lam*k**2)*x**2 + (lam**2*k + delta)*x
equal_mod_two(lam**2*L(x) + lam*L(x)**2 + delta*x, expanded_quartic)
equal_mod_two((x+u)**3 + x**3, u**3 + u**2*x + u*x**2)
equal_mod_two(P(x+k), P(x))
print('PASS: nonlinear pair identity, linearized quartic, APN derivative, special period')

# In a quadratic extension write w^2+w=delta.  Compute the coefficient of w
# in (x+w)^(2^r+1) for r=1,2.  This is the polynomial whose fiber bounds
# the cross-length graph count.
for r, expected in [(1, x**2+x+1+delta),
                    (2, x**4+x+1+delta+delta**2)]:
    expr = expand((x+w)**((1 << r)+1))
    remainder = reduced(expr, [w**2+w+delta], w, x, delta, modulus=2)[1]
    coefficient = Poly(remainder, w, x, delta, modulus=2).as_dict()
    high = sum(coef*x**i*delta**j for (pw, i, j), coef in coefficient.items() if pw == 1)
    equal_mod_two(high, expected)
    print(f'PASS: Gold degree {1 << r | 1} cross-length high coefficient = {expected}')

# New curvature kappa'=k+w in a quadratic tower.  The coefficient of w in
# P_{kappa'}(x) is degree five, so each such graph hits the old field only
# O(1) times even after any lower-degree graph perturbation.
expr = expand((x**2+(k+w)*x)**3)
remainder = reduced(expr, [w**2+w+delta], w, x, k, delta, modulus=2)[1]
coefficient = Poly(remainder, w, x, k, delta, modulus=2).as_dict()
high = sum(coef*x**i*k**j*delta**ell
           for (pw, i, j, ell), coef in coefficient.items() if pw == 1)
equal_mod_two(high, x**5+x**4+(k**2+k+1+delta)*x**3)
print(f'PASS: changing the nonlinear curvature gives high coefficient {high}')

