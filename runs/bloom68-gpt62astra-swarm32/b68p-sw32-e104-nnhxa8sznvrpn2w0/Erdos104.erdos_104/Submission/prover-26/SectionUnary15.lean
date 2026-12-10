import Submission.SectionSupport15

/-! # Irreducible supports for unary algebraic points -/

open Polynomial Polynomial.Bivariate IntermediateField
open scoped Polynomial.Bivariate

namespace Erdos104.Section

variable {k E : Type*} [Field k] [Field E] [Algebra k E] {z w : E}

/-- Descend a relation over `k⟮z⟯` to `k[z]`, then lift its coefficients to `k[X]`. -/
private lemma exists_curve_relation (hz : Transcendental k z) (hw : IsAlgebraic k⟮z⟯ w) :
    ∃ p : k[X][Y], p ≠ 0 ∧ curveVal (algebraMap k E) z w p = 0 := by
  obtain ⟨q, hq, hroot⟩ := IntermediateField.isAlgebraic_adjoin_iff.mp hw
  let e := Polynomial.algEquivOfTranscendental k z hz
  obtain ⟨p, rfl⟩ := Polynomial.map_surjective e.toRingHom e.surjective q
  have hcomp : (algebraMap (Algebra.adjoin k {z}) E).comp e.toRingHom =
      eval₂RingHom (algebraMap k E) z := by
    ext <;> simp [e]
  refine ⟨p, fun hp => hq (by simp [hp]), ?_⟩
  rwa [aeval_def, eval₂_map, hcomp] at hroot

/-- A point whose first coordinate is transcendental and whose second coordinate is
algebraic over the first lies on an irreducible curve of positive vertical degree. -/
theorem exists_irreducible_support (hz : Transcendental k z) (hw : IsAlgebraic k⟮z⟯ w) :
    ∃ p : k[X][Y], Irreducible p ∧ p.natDegree ≠ 0 ∧ curveVal (algebraMap k E) z w p = 0 := by
  obtain ⟨q, hq, hroot⟩ := exists_curve_relation hz hw
  let ev := eval₂RingHom (eval₂RingHom (algebraMap k E) z) w
  change ev q = 0 at hroot
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu => exact ((hu.map ev).ne_zero hroot).elim
  | mul a i ha hi ih =>
    rw [map_mul, mul_eq_zero] at hroot
    rcases hroot with hi' | ha'
    · exact ⟨i, hi, outer_degree_ne_zero hi.ne_zero hz hi', hi'⟩
    · exact ih ha ha'

/-- If compatible automorphisms of the two fields exchange the coordinates, the
support can be taken with equal bidegrees. Their common value is the degree of
`w` over `k⟮z⟯`. -/
theorem exists_irreducible_support_real_bidegree (hz : Transcendental k z)
    (hw : IsAlgebraic k⟮z⟯ w) (c : k ≃+* k) (τ : E ≃+* E)
    (hC : τ.toRingHom.comp (algebraMap k E) = (algebraMap k E).comp c.toRingHom)
    (hzw : τ z = w) (hwz : τ w = z) :
    ∃ p : k[X][Y], Irreducible p ∧ p.natDegree ≠ 0 ∧ curveVal (algebraMap k E) z w p = 0 ∧
      p.natDegree = (swap p).natDegree ∧ Module.finrank k⟮z⟯ k⟮z⟯⟮w⟯ = p.natDegree := by
  obtain ⟨p, hp, hn, hval⟩ := exists_irreducible_support hz hw
  exact ⟨p, hp, hn, hval, real_bidegree hp hz hval c τ hC hzw hwz,
    (adjoin.finrank hw.isIntegral).trans (minpoly_degree_snd hp hz hval)⟩

end Erdos104.Section
