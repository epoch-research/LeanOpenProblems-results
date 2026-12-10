import Mathlib
/-! Shared field-only interface for the geometric no-Abel endpoint. The sampler
can take this as a local hypothesis and prove its own theorem independently;
`Submission.NoAbel15` supplies the genuine proof at integration time. -/
open IntermediateField
namespace Erdos104.Section
universe u v
/-- A geometric obstruction statement, expressed entirely in Mathlib types. -/
class NoAbelLaw (k : Type u) (E : Type v) [Field k] [Field E] [Algebra k E] : Prop where
  test {u v : E} (hu : Transcendental k u)
    (z w a : Fin 3 → E) (hpair : AlgebraicIndependent k ![z 0,z 1])
    (hz : ∀ i, Transcendental k (z i)) (hinj : Function.Injective z)
    (hunit : ∀ i, (z i-u)*(w i-v)=1) (hw : ∀ i, IsAlgebraic k⟮z i⟯ (w i))
    (c : k ≃+* k) (τ : E ≃+* E) (hC : τ.toRingHom.comp (algebraMap k E) = (algebraMap k E).comp c.toRingHom)
    (hzw : ∀ i, τ (z i) = w i) (hwz : ∀ i, τ (w i) = z i)
    (halg : ∀ i, IsAlgebraic k⟮z i⟯ (a i)) (ha : ∀ i, a i ≠ 0)
    (hrel : ∀ D : Derivation k E E, ∑ i, a i*D (z i) = 0) : False
end Erdos104.Section
