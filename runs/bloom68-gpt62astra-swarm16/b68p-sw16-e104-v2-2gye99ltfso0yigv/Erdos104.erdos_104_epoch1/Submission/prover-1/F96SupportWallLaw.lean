import Submission.F96Sweep

/-! Lightweight join signature: the wall geometry and the supported-role induction
can be verified separately without exchanging their large implementation closures.
`RawWall` is supplied by `ComplexPackets.law` (f425); it is *not* a packet axiom. -/
namespace Erdos104.F96SupportLift
open F96WallPower
open scoped ComplexConjugate

/-- Definitionally `PinTable.Genuine (split a) (split b) (split c) (split q)`. -/
def rawTrue (a b c q : ℂ) : Prop :=
  ((q-a)*(conj q-conj a)=1 ∧ (q-b)*(conj q-conj b)=1) ∧ (q-c)*(conj q-conj c)=1 ∧
    (b-a)*(conj c-conj a)-(conj b-conj a)*(c-a) ≠ 0

/-- Exact input/output from the actual geometric wall before fixed-degree padding. -/
def RawWall : Prop := ∀ {E : Type} (es : Finset E) (a b c q : E → ℂ) (m n j : ℕ)
  (F : MvPolynomial (Fin 2) ℝ), F ≠ 0 → F.totalDegree ≤ m →
  (∀ e ∈ es, MvPolynomial.eval ![(b e).re,(b e).im] F = 0) → (es.image a).card ≤ n →
  (es.image b).card ≤ n → (es.image c).card ≤ n → n^2 ≤ j*es.card → Set.InjOn q es →
  (∀ e ∈ es, rawTrue (a e) (b e) (c e) (q e)) →
  n ≤ 20000000000*(j+1)*(m+1)^10 ∨ ∀ k, 2 ≤ k → k ≤ n →
  Nonempty (Sweep es a b c n (20000000000*(j+1)*(m+1)^10) k)

end Erdos104.F96SupportLift
