import Submission.PrimeTapeDefs
import Submission.PrimeKernel
import Submission.PrimeSection
import Submission.PrimeRadicals
import Submission.OddSeparator

/-! Numerical and observation interfaces for packet colors. -/

namespace PrimeColor

/-- Hypotheses used at one modulus for digit-lift separation, with `K` a uniform
bound for structure constants and coefficient cross-multiplication. -/
structure Sizes (p q M T W e d K C S Q : ℕ) : Prop where
  Mbig : 1 < M
  Tpos : 0 < T
  admissible : p < (W+1)^d
  fits : 2*S*W < M^e
  noCarry : K*T < M
  noKernel : C * (e*M^(e-1)*K*T)^d < p
  qlarge : max Q M < q
  qp : q.Prime

/-- `sepColor` with the coarse color included; equality lets us use PairLines. -/
noncomputable def sepColor {O F V : Type*} [CommRing O] [Field F] [Finite F]
    {d M T n : ℕ} {b : Module.Basis (Fin d) ℤ O} {r : V → O}
    (t : Tape b r (n*n) M T) (E : Fin d → O →+* F) (v : V) :
    Bucket d (n*n) M T × (Fin d → F) :=
  (t.bucket v, fun k ↦ OddSeparator.separator F n (fun l ↦ E k (t.digit v l)))

end PrimeColor
