# A compatible fractional witness (not an Erdős 66 set)

There is an explicit sequence \(b_n\in[0,1]\), defined once at **all**
scales, whose ordinary convolution is exactly

\[
 \sum_{j=0}^n b_jb_{n-j}=H_{n+1}=\log n+\gamma+o(1).\tag{P1}
\]
It is not Boolean: for example \(b_0=1\), \(b_1=3/4\),
\(b_2=61/96\). Hence it does **not** satisfy `Spec.lean`. It is useful as
a compatible target profile, not as a construction of a set.

Put

\[
 D(z)=\sum_{j\ge1}\frac{z^j}{j(j+1)},\qquad
 C(z)=1-\sqrt{1-D(z)}=\sum_{j\ge1}c_jz^j.
\]
The coefficients \(c_j\) are nonnegative: expand
\(1-\sqrt{1-u}=\sum_{k\ge1}a_ku^k\) with \(a_k>0\), and use the
nonnegative coefficients of \(D\). Moreover \(D(1)=1\) and \(C(1)=1\),
so \(\sum_jc_j=1\). Define

\[
 b_n=\sum_{j>n}c_j,\qquad
 B(z)=\sum_{n\ge0}b_nz^n=\frac{1-C(z)}{1-z}.
\]
Thus \(1=b_0\ge b_1\ge\cdots\ge0\), and \(b_n\to0\). Since
\(1-D(z)=-(1-z)\log(1-z)/z\), we obtain

\[
 B(z)^2=\frac{1-D(z)}{(1-z)^2}
 =-\frac{\log(1-z)}{z(1-z)}
 =\sum_{n\ge0}H_{n+1}z^n,
\]
which proves (P1) coefficientwise. The same Tauberian theorem as in the
main note, followed by the monotone-density theorem, yields
\(\sum_{j\le N}b_j\sim2\sqrt{N\log N/\pi}\) and
\(b_N\sim\sqrt{\log N/(\pi N)}\). Thus its macroscopic prefix mass has
exactly the required square-root profile.

For any \(c>0\), the fractional weights \(a_n=\min(1,\sqrt c\,b_n)\)
satisfy \(0\le a_n\le1\) and

\[
 \sum_{j=0}^na_ja_{n-j}=cH_{n+1}+o(1)=c\log n+c\gamma+o(1).
\]
Only finitely many entries are clipped because \(b_n\to0\); a finite change
has convolution cross-term tending to zero. Thus analytic compatibility and
the leading logarithmic coefficient alone are not the obstacle.

The missing step is a **Boolean** rounding with uniform \(o(\log n)\)
convolution error, which is not established. In fact
`UniversalFluctuations.md` proves that no Boolean rounding, or any other
set, can achieve bounded error or even a global \(o(\sqrt{\log n})\) error.
That necessary error floor still leaves the Erdős 66 range open.
