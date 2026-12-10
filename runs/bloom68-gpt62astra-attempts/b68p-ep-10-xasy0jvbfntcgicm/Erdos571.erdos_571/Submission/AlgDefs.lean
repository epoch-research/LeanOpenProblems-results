import Submission.Defs

namespace Erdos571

/-- Polynomials used for host edges: a univariate polynomial along each of H directions,
with t coefficients per direction. Inputs live in dimension d. -/
abbrev CoIdx (a H t : ℕ) := Fin a × Fin H × Fin t

def linearArg {K : Type*} [CommSemiring K] {d : ℕ} (i : ℕ) (u : Fin d → K) : K :=
  ∑ j, (i : K)^j.val * u j

def hostEval {K : Type*} [CommSemiring K] {d a H t : ℕ} (C : CoIdx a H t → K)
    (i : Fin a) (u : Fin d → K) : K :=
  ∑ h : Fin H, ∑ j : Fin t, C (i,h,j) * (linearArg h.val u)^j.val

/-- Input dimension is twice the vertex dimension. Use two disjoint parts for dense hosts. -/
def pairArg {K : Type*} {b : ℕ} (u v : Fin b → K) : Fin (b+b) → K := Fin.addCases u v

/-- Linear projection indexing: more than the total number of potential bad roots. -/
def dirCount (d t : ℕ) := d*t*t+1

end Erdos571

namespace Erdos571
open MvPolynomial

/-- A tuple avoids all low-degree dependencies over the fixed prime field. -/
def IndepTo {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    {I : Type*} (x : I → K) (D : ℕ) : Prop :=
  ∀ f : MvPolynomial I (ZMod p), f ≠ 0 → f.totalDegree ≤ D → aeval x f ≠ 0

/-- Algebraic configurations that would be forced by many disjoint groups. Here `m`
counts scalar variables used to name all the vertices, `s` selected coordinates are among
these variables, `t` is the number of distinct edges. `u` enumerates all scalar variables. -/
structure AlgConfig (p a d H t s m D : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] where
  C : CoIdx a H t → K
  u : Fin m → K
  sel : Fin s → Fin m
  inp : Fin t → Fin d → Fin m
  distinct : Function.Injective (fun e j => u (inp e j))
  zeros : ∀ e i, hostEval C i (fun j => u (inp e j)) = 0
  generic : IndepTo (p := p) (Sum.elim C (u ∘ sel)) D

end Erdos571
