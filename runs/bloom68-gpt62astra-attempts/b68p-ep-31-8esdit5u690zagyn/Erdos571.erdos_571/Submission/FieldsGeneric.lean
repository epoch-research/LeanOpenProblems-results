import Submission.FieldsHost

/-! Countability lemmas used for choosing generic coefficients and private coordinates. -/
namespace Erdos571.Work.Fields
open Set

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Countable k]

/-- Only countably many elements are algebraic over a countably indexed independent family. -/
theorem countable_algebraic_over {B : Type*} [Countable B] {c : B → K}
    (hc : AlgebraicIndependent k c) :
    Set.Countable {x : K | IsAlgebraic (Algebra.adjoin k (range c)) x} := by
  have : Countable (MvPolynomial B k) := Cardinal.mk_le_aleph0_iff.mp $
    MvPolynomial.cardinalMk_le_max_lift.trans (by simp)
  have : Countable (Algebra.adjoin k (range c)) := hc.aevalEquiv.surjective.countable
  exact Algebraic.countable _ _

/-- Because all finite-stage coefficient choices are allowed, we can instead choose the generic
coefficients in the uncountable limit field, then lift through the quotient. -/
theorem exists_generic [Uncountable K] (B : Type*) [Countable B] :
    ∃ c : B → K, AlgebraicIndependent k c := by
  classical
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' k K
  have : Infinite ι := by
    refine ⟨fun hfin => ?_⟩
    have := hx.isAlgebraic
    have hc := countable_algebraic_over hx.1
    exact Set.not_countable_univ (α := K) (hc.mono fun y _ => Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨f⟩ := nonempty_embedding_nat B
  let g := f.trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ g, hx.1.comp _ g.injective⟩

end Erdos571.Work.Fields
