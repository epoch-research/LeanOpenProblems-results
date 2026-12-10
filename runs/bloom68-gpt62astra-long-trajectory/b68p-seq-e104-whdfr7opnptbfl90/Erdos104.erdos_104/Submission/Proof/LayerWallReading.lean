import Submission.Proof.LayerWallBatch
import Submission.Proof.LayerWallResidue

/-! # Specializing both walls at the same matched reading -/

namespace Audit104.LayerWall
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.SpanWall Audit104.PoleLayer Finset
open scoped Classical
variable {k F I E V K : Type*} [Field k] [Field F] [Algebra k F]
  {T : Table I E} {D : Model T V K} [Fintype V]

private theorem val_lt_of_prec {P : Place k F} {y : F} {m : ℤ} (h : AtLeast P m y) (hm : 0 < m) :
    P.valuation y < 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (P.valuation_lt_one_iff_ord_pos hy).mpr (hm.trans_le (h.resolve_left hy))

variable [IsAlgClosed k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Sufficient first-jet matching data using just one scalar expansion:
remainder of order `> e` in the valuation at a finite base reading. Its
clock derivative has positive order (or is zero), even for `e > 1`. -/
theorem reads_of_taylor [CharZero k] (P : Place k F) {t : F} (ht : Transcendental k t) {u : k}
    (hu : Above P t (some u)) (y : F) (z w : k)
    (fit : AtLeast P ((ramificationIdx P t (some u) : ℤ)+1)
      (y - (algebraMap k F z + algebraMap k F w * (t-algebraMap k F u)))) :
    Reads P y z ∧ Reads P (paramDeriv k ht y) w := by
  let d := paramDeriv k ht
  let v := t-algebraMap k F u
  let p := algebraMap k F z + algebraMap k F w * v
  have h₁ : P.valuation (y-p) < 1 := val_lt_of_prec fit (by positivity)
  have hv : P.valuation v < 1 := val_lt_of_prec (Or.inr le_rfl : AtLeast P (P.ord v) v) hu
  have hmul : P.valuation (algebraMap k F w * v) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (P.mem_integers_iff.mp (P.algebraMap_mem_integers w)) zero_le).trans_lt
      ((one_mul _).trans_lt hv)
  have he : y-algebraMap k F z = y-p + algebraMap k F w * v := by dsimp [p]; ring
  refine ⟨?_,?_⟩
  · unfold Reads; rw [he]; exact (P.valuation.map_add ..).trans_lt (max_lt h₁ hmul)
  · have h₂ := atLeast_paramDeriv P ht hu fit
    have hdp : d p = algebraMap k F w := by
      simp [d,p,v,Derivation.leibniz,smul_eq_mul,paramDeriv_self]
    change AtLeast P _ (d (y-p)) at h₂
    rw [map_sub,hdp] at h₂
    exact val_lt_of_prec h₂ (by simp [orderShift])

/-- A single primitive reduction transports all targets on this wall at once,
and all the sampled rows (not just the ones in `G`). -/
theorem specialize_sample (P : Place k F) {G : Finset E} {L N : ℕ} {τ : ℝ} {S : Finset I}
    {y w : I → F} {z v : I → k} {p : PlanePoly F} (hp : SampleWall D G L N τ S y w p)
    (hs : S ⊆ T.ends) (hm : ∀ i ∈ T.ends, Reads P (y i) (z i) ∧ Reads P (w i) (v i)) :
    ∃ q : PlanePoly k, SampleWall D G L N τ S z v q ∧
      ∀ i ∈ T.ends, atPoint p (y i) (w i) = 0 → atPoint q (z i) (v i) = 0 := by
  obtain ⟨q,hq,hd,h⟩ := specialize P hp.ne_zero
  have move (i) (hi : i ∈ T.ends) := h _ _ _ _ (hm i hi).1 (hm i hi).2
  exact ⟨q,⟨hq,hd.trans hp.degree_le,fun i hi ↦ move i (hs hi) (hp.sample i hi),
    fun i hi ht ↦ move i hi (hp.capture i hi ht)⟩,move⟩

/-- Primitive specialization preserves the counted sites, with no hypothesis
on distinct residue coordinates, transversality, or a unit among the original
coefficients. The reading need not belong to the list of paying places. -/
theorem TwoWalls.specialize (P : Place k F) {G : Finset E} {L N : ℕ} {τ fraction : ℝ}
    {y w : I → F} {z v : I → k} (h : TwoWalls D G L N τ fraction y w)
    (hm : ∀ i ∈ T.ends, Reads P (y i) (z i) ∧ Reads P (w i) (v i)) : TwoWalls D G L N τ fraction z v := by
  obtain ⟨S,hs,U,hu,hS,hU,p,q,hp,hq,hh,hc⟩ := h
  obtain ⟨p',hp',mp⟩ := specialize_sample P hp hs hm
  obtain ⟨q',hq',mq⟩ := specialize_sample P hq hu hm
  refine ⟨S,hs,U,hu,hS,hU,p',q',hp',hq',hh,hc.trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro e he
  obtain ⟨he,hl,hr⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,mp _ (T.q_end e) hl,mq _ (T.r_end e) hr⟩

/-- Concrete count of sites on two nonzero ordinary bivariate polynomials;
slot 0 is the actual position and slot 1 the actual velocity. -/
theorem TwoWalls.captured_count {W : Type*} [Field W] {G : Finset E} {L N : ℕ} {τ fraction : ℝ}
    {z v : I → W} (h : TwoWalls D G L N τ fraction z v) :
    ∃ p q : PlanePoly W, p ≠ 0 ∧ q ≠ 0 ∧ p.totalDegree ≤ 2*wallDegree N ∧ q.totalDegree ≤ 2*wallDegree N ∧
      fraction * G.card ≤ ((G.filter fun e ↦ MvPolynomial.eval ![z (T.q e),v (T.q e)] p = 0 ∧
        MvPolynomial.eval ![z (T.r e),v (T.r e)] q = 0).card : ℝ) := by
  obtain ⟨_,_,_,_,_,_,p,q,hp,hq,_,hc⟩ := h
  exact ⟨p,q,hp.ne_zero,hq.ne_zero,hp.degree_le,hq.degree_le,hc⟩

end
end Audit104.LayerWall
