import Submission.P773PivotGrid
import Submission.P773Osc1D

namespace P773Kernel
open Finset
open scoped ComplexConjugate
noncomputable section
abbrev G := GaussianInt
abbrev SFn := ℤ → ℂ
abbrev PFn := G → ℂ

def num (p : G) : ℕ := p.norm.natAbs

def rootI (N : ℕ) : Finset ℤ := Icc (-(N:ℤ)) N

def crop (N : ℕ) (f : SFn) (x : ℤ) : ℂ := if x ∈ rootI N then f x else 0

def tensor (N : ℕ) (f g : SFn) (z : G) : ℂ := crop N f z.re * crop N g z.im

def mu (N : ℕ) (f : SFn) : ℂ := (∑ x ∈ rootI N, f x) / N

def chirp (t h : ℝ) (x : ℤ) : ℂ := P773Osc1D.e (t*(x:ℝ)^2+h*x)

def beta (π τ : G) := π * star τ

def alphaBox (P N : ℕ) : Finset G := P773PivotGrid.box (2*(N:ℝ)/P)

def fourGood (z w : G) : Prop := 0 ∉ [z.re.natAbs,z.im.natAbs,w.re.natAbs,w.im.natAbs] ∧
  [z.re.natAbs,z.im.natAbs,w.re.natAbs,w.im.natAbs].Nodup

/-- Per pair of distinct primes; `trunc=true` removes zero and coincident absolute roots. -/
def raw (P N : ℕ) (trunc : Bool) (b : G) (F H : PFn) : ℂ := by
  classical
  exact
    (num b : ℂ)/N^2 * ∑ a ∈ alphaBox P N,
      if trunc = true ∧ ¬fourGood (a*b) (a*star b) then 0 else F (a*b) * conj (H (a*star b))

/-- Prime representatives S with norms in [P,4P), one in each rational prime; normalized using all M² pairs even after diagonal deletion. -/
def law (P N : ℕ) (S : Finset G) (trunc : Bool) (F H : PFn) : ℂ :=
  (∑ π ∈ S, ∑ τ ∈ S.erase π, raw P N trunc (beta π τ) F H) / (S.card : ℂ)^2

def form (P N : ℕ) (S : Finset G) (trunc : Bool) (f g v w : SFn) : ℂ :=
  law P N S trunc (tensor N f g) (tensor N v w)

end
end P773Kernel
