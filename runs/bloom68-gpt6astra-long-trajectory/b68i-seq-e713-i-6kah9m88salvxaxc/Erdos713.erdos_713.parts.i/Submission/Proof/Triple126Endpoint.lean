import Submission.Proof.CoreQuotient

/-! Joint actual output theorem: the same spanning deletion has the full-three
modulus and the weak quotient moment. Original Erdős713 remains unresolved. -/
open Finset
open scoped BigOperators
set_option maxHeartbeats 0

namespace TripleCore
namespace GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The quotient really is that of the constructed output, not a different model. -/
theorem quotient_repair_eq (J : SimpleGraph V) [DecidableRel J.Adj] {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) :
    quotient (repair J P hdis) P = quotient J P := by
  ext A B
  change (A ≠ B ∧ CompleteBlock (repair J P hdis) A.val B.val) ↔
    (A ≠ B ∧ CompleteBlock J A.val B.val)
  constructor
  · rintro ⟨hne, hc⟩
    exact ⟨hne, fun x hx y hy => repair_le P hdis (hc x hx y hy)⟩
  · rintro ⟨hne, hc⟩
    refine ⟨hne, ?_⟩
    intro x hx y hy
    exact ⟨A.val, A.property, B.val, B.property, hx, hy, fun he => hne (Subtype.ext he), hc⟩

end GraphRepair
namespace Actual
open ActualContext GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- All requested finite repair conclusions hold for one and the same actual output.
There is no source, maximum H-degree, or context-multiplicity premise. -/
theorem full_repair_and_quotient (h : LocallyClustered J H) {R : ℕ} (hR : 3 ≤ R)
    (hr : RankBound J H R) {μ : ℝ} (hμ : 0 < μ) :
    ∃ P : Finset (Finset V), ∃ hdis : (P : Set (Finset V)).PairwiseDisjoint id,
      (∀ T ∈ P, T.card = 3 ∧ (∃ C ∈ contexts J H, T ⊆ C) ∧ H.IsClique (T : Set V)) ∧
      covered P ⊆ goodVertices (contexts J H) (weights J H) R μ ∧
      repair J P hdis ≤ J ∧ IsFullThree (repair J P hdis) ∧
      (J.edgeFinset.card : ℝ) - (repair J P hdis).edgeFinset.card ≤
        8 * badLoad (contexts J H) (weights J H) P ∧
      badLoad (contexts J H) (weights J H) P ≤
        (incidenceA R * degreeVariance J μ + incidenceB R * ((N3 J H : ℝ) + (P3 J H : ℝ))) / μ ∧
      (J.edgeFinset.card : ℝ) - (repair J P hdis).edgeFinset.card ≤
        repairModulus R * (degreeVariance J μ + (N3 J H : ℝ) + (P3 J H : ℝ)) / μ ∧
      (Xi (quotient (repair J P hdis) P) : ℝ) ≤
        (4 * (lightCount J H : ℝ) + R * (P3 J H : ℝ)) / 81 := by
  obtain ⟨P, hdis, hp, hg, hsub, hfull, h8, hb, hcost⟩ := actual_core_repair J H h hR hr hμ
  refine ⟨P, hdis, hp, hg, hsub, hfull, h8, hb, hcost, ?_⟩
  have hx := quotient_Xi_bound_real h hr hdis (fun T ht => (hp T ht).1) (fun T ht => (hp T ht).2.2)
  simpa only [quotient_repair_eq] using hx

end Actual
end TripleCore
