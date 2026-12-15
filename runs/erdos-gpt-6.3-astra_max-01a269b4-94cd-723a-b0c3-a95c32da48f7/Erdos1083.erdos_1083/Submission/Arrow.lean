import Submission.Cross
import Submission.Projection
import Submission.ProjRank
/-! # Arrowhead coordinates in a split quadric -/
noncomputable section
namespace Erdos1083.Arrow
open Module
variable {I K : Type} [Field K]

abbrev End (I K : Type) [Field K] := (I → K) →ₗ[K] (I → K)

def trace (P : End I K) (e : Dual K (I → K)) (z v : I → K) := P v - e v • z

def emit (B : LinearMap.BilinForm K (I → K)) (e : Dual K (I → K)) (z v : I → K) :=
  2 * B z v - B z z * e v

variable [Fintype I]
open scoped Classical in
def data (z r : I → K) (s : K) := vals z ∪ vals r ∪ {s}

structure Packet (B : LinearMap.BilinForm K (I → K)) (P p : End I K) (e : Dual K (I → K))
    (u z r : I → K) (s : K) : Prop where
  sym : B.IsSymm
  null : ∀ v w, B (v - P v) (w - P w) = 0
  factor : ∀ v, p (P v) = p v
  kill : p z = 0
  gap : e (p u) ≠ e u
  xnull : B (p u) (p u) = 0
  ynull : B u u = 0
  left : trace P e z (p u) = r
  right : trace P e z u = r
  left' : emit B e z (p u) = s
  right' : emit B e z u = s

end Erdos1083.Arrow
