# Optional independent Sage audit of the curve in Erdos672LocalRigidity.md.
# The uniform smoothness, geometric integrality, and Weil argument are proved
# in the note; checking finitely many reductions alone would not prove them.
P = ProjectiveSpace(QQ, 3, 'X')
x = P.gens()
C = P.subscheme([9*x[0]^3 - 8*x[1]^3 + x[2]^3,
                 4*x[1]^3 - 2*x[2]^3 + 6*x[3]^3])
h = C.defining_ideal().hilbert_polynomial()
assert C.dimension() == 1 and C.degree() == 9 and C.is_smooth()
assert h(0) == -9 and h(1) == 0 and 1-h(0) == 10
print('over QQ: smooth, degree 9, Hilbert polynomial', h, ', genus 10')

count = 0
for p in prime_range(5, 521):
    Pp = ProjectiveSpace(GF(p), 3, 'Z')
    z = Pp.gens()
    Cp = Pp.subscheme([9*z[0]^3 - 8*z[1]^3 + z[2]^3,
                       4*z[1]^3 - 2*z[2]^3 + 6*z[3]^3])
    assert Cp.is_smooth()
    if p == 5:
        Cp([4, 2, 2, 4])
        assert all((GF(p)(a)*GF(p)(xi)^3 - GF(p)(1+i)) == 0
                   for i, (a, xi) in enumerate(zip((9, 4, 1, 6), (4, 2, 2, 4))))
    else:
        Cp([1, 1, -1, -1])
        assert GF(p)(9) and GF(p)(-5)
    count += 1
assert count == 95
assert (521-62)^2 - 400*521 == 2281
print('95 reductions at 5 <= p < 521 smooth; explicit mod-p points checked')
print('independent audit passed')
