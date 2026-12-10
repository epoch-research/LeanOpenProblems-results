import Submission.PacketPolynomial

/-! # Single-place packet bound in a field realized by meromorphic germs -/
namespace Erdos104.PacketBridge
open SlopeCertificate Polynomial Filter
open scoped Topology

/-- This property refers only to a *split* polynomial and a single normalized
meromorphic parameter. It places no absolute-irreducibility demand on `P`.
Contact depths and slopes are measured at the same place. -/
def SplitBound (K I : Type*) [Field K] : Prop :=
  ∀ (M : GermPolynomial.Lift (𝓝[≠] (0:ℂ)) K ℂ), (∀ k, MeromorphicAt (M.rep k) 0) →
  ∀ (P : K[X][X]), P.natDegree ≠ 0 → exception P ≠ 0 → (exception P).Splits →
  ∀ (A : Finset I) (w u z : I → K) (c : ℂ) (h : ℤ) (m : I → ℤ), c ≠ 0 →
    (∀ i ∈ A, P.evalEval (w i) (u i) = 0 ∧ P.derivative.evalEval (w i) (u i) ≠ 0 ∧
      (dx P).evalEval (w i) (u i) + P.derivative.evalEval (w i) (u i)*z i = 0) →
    (∀ i ∈ A, ∀ᶠ t in 𝓝[≠] (0:ℂ), M.rep (u i) t = c*t*deriv (M.rep (w i)) t) →
    (∀ i ∈ A, Tendsto (M.rep (z i)) (𝓝[≠] 0) (𝓝 (c*m i))) →
    (∀ i ∈ A, h ≤ m i) →
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → meromorphicOrderAt (M.rep (w i)-M.rep (w j)) 0 < h) →
    A.card ≤ (1+P.natDegree*(wdeg P+P.natDegree+1))*((exception P).natDegree+1)

end Erdos104.PacketBridge
