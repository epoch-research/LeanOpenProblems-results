# Arbitrarily large finite factorial-support deficits on infinite prime sets

This result is **not** a proof or disproof of the target asymptotic. It only
says that no fixed constant bounds the number of absent nonzero residues on
all primes; the primes depend on that constant.

For every K there exist infinitely many primes p such that

    |{n! mod p : 1 <= n < p}| <= p - 1 - K.

A general finite fixed-gap endpoint inequality, formalized in
`GeneralGapDeficit.lean`, is the final combinatorial step.

## Proof

Fix d=2K (the case K=0 is trivial), and put

    F(Y) = Y(Y-1)...(Y-d+1) - 1.

There are at least K *distinct* complex roots of F. Indeed, the derivative
of the product before subtracting 1 has, by Rolle's theorem, one real zero
in each open interval (j,j+1), 0<=j<d-1. These d-1 zeros exhaust its
degree, so all are simple. A root of F therefore has multiplicity at most
2, and its degree is d.

Let L be the splitting field of F over Q. Infinitely many rational primes
split completely in L. Exclude the finitely many primes of bad reduction
and all primes at most d!+1. For each remaining splitting prime p the
reductions of the distinct complex roots yield at least K distinct roots
of F in F_p. This follows, for example, by choosing an integral primitive
field generator and excluding the finitely many prime divisors of the
resultants distinguishing the roots. The infinitude of completely splitting
primes is the classical Frobenius splitting-prime theorem; it can also be
proved elementarily from Schur's theorem on prime divisors of values of the
minimal polynomial of an integral primitive element.

Represent each root by an integer y in [0,p-1]. None can lie in [0,d-1],
because F(y)=-1 there. Nor can y=d, because F(d)=d!-1 is positive and
smaller than p. Therefore d+1 <= y < p. Put n=y-d. Then

    (n+d)! / n! = (n+1)...(n+d) = y(y-1)...(y-d+1) = 1 (mod p),

so n! and y! agree modulo p, with 1<=n<y<p. The K distinct roots give K
distinct upper indices y which repeat earlier values. Deleting all such
indices preserves the factorial image (apply backward induction if their
witnesses are also deleted). Thus its size is at most (p-1)-K.

The argument gives no fixed positive proportion of missing residues, because
K is fixed before the infinite prime family is selected.
