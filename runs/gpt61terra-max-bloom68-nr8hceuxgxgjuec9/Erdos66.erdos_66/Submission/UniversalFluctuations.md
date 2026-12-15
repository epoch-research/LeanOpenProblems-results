# A universal all-scale error floor

This is a necessary condition, not a disproof of Erdős 66. For every
\(A\subset\mathbb N\) and every \(c>0\), ordered representation counts
satisfy

\[
 \boxed{\limsup_{n\to\infty}
 \frac{|r_A(n)-c\log n|}{\sqrt{\log n}}\ge\sqrt c.}\tag{F1}
\]
More quantitatively, with \(L=\log(1/(1-s))\),

\[
 (1-s)\sum_{n\ge0}
  \bigl(r_A(n)-c\log(n+2)\bigr)^2s^n
 \ge cL-O_c(\sqrt L)\qquad(s\uparrow1).\tag{F2}
\]
The error forced by (F1) is still \(o(\log n)\), so this does not rule out
the requested limit. The proof below uses ordinary power-series addition;
no cyclic or probabilistic model is assumed.

## Proof

Write \(x_n=1_A(n)\), \(F(z)=\sum_{n\ge0}x_nz^n\), and

\[
 G(z)=\sum_{n\ge0}H_{n+1}z^n
      =-\frac{\log(1-z)}{z(1-z)},\qquad
 d_n=r_A(n)-cH_{n+1}.
\]
Then \(F(z)^2-cG(z)=\sum d_nz^n\). Define

\[
 T_s=\Bigl(\sum_{n\ge0}d_n^2s^n\Bigr)^{1/2},\qquad
 a_s=(1-s)^{-1/2}.
\]
On the circle \(z=\sqrt s\,e^{i\theta}\), Parseval, the triangle
inequality, and \(x_n^2=x_n\) imply

\[
 \begin{aligned}
 F(s)&=\int_0^{2\pi}|F(\sqrt s\,e^{i\theta})|^2\,\frac{d\theta}{2\pi}\\
 &\le T_s+c\int_0^{2\pi}|G(\sqrt s\,e^{i\theta})|\,\frac{d\theta}{2\pi}
 =T_s+O_c(L^2).\tag{F3}
 \end{aligned}
\]
For the last estimate, with \(d=1-\sqrt s\),
\(|1-\sqrt s e^{i\theta}|\asymp d+|\theta|\) for \(|\theta|\le\pi\), and
\(\int_0^\pi(1+\log^+(1/(d+\theta)))/(d+\theta)\,d\theta=O(L^2)\).

At the positive real point \(z=s\), Cauchy--Schwarz gives

\[
 \frac{cL}{s(1-s)}=cG(s)
 \le F(s)^2+a_sT_s
 \le (T_s+O_c(L^2))^2+a_sT_s.\tag{F4}
\]
Completing the square and using \(L^2/a_s\to0\) yields

\[
 \sqrt{1-s}\,T_s\ge\sqrt{cL/s}-\tfrac12-o_c(1).\tag{F5}
\]
The difference \(H_{n+1}-\log(n+2)\) is uniformly bounded, so the
corresponding weighted \(\ell^2\) norms differ by \(O_c(a_s)\). Replacing
\(H_{n+1}\) with \(\log(n+2)\) in (F5), and squaring, proves (F2).

If the limsup in (F1) were below \(\sqrt c\), then for some \(d<c\),
\(|r_A(n)-c\log(n+2)|^2\le d\log(n+2)\) eventually. The left side of
(F2) would be at most \((d+o(1))L\), since
\((1-s)\sum_n\log(n+2)s^n=L/s+O(1)\), a contradiction. The same Abelian
argument gives the stronger averaged consequence

\[
 \limsup_{N\to\infty}\frac{1}{N\log N}
 \sum_{2\le n\le N}(r_A(n)-c\log n)^2\ge c.\tag{F6}
\]
For (F6), note that \(r_A(n)\le n+1\), so the squares with targets
\(c\log n\) and \(c\log(n+2)\) differ by only \(O_c(1)\); then apply
Abel summation to their cumulative sums.

These estimates use the Boolean property of \(1_A\) essentially in (F3).
They leave open all errors between the forced \(\sqrt{\log n}\) scale and
the required \(o(\log n)\) scale.
