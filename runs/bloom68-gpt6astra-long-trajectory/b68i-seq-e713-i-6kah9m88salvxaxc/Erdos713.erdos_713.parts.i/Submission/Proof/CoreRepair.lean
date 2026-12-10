import Submission.Proof.ActualCore
import Submission.Proof.FullThree

/-! Unconditional finite triple-core repair at the actual local-cap interface.
Original Erdős713 is not resolved. No exact-source or P/Q premise is required. -/
open Finset
open scoped BigOperators

namespace TripleCore

theorem incidenceA_le_incidenceB {R : ℕ} (hR : 3 ≤ R) : incidenceA R ≤ incidenceB R := by
  have hr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hm : (1 : ℝ) ≤ multiplicity R := by exact_mod_cast multiplicity_one_le hR
  have hr2 : (9 : ℝ) ≤ (R : ℝ)^2 := by nlinarith
  have hm2 : (1 : ℝ) ≤ (multiplicity R : ℝ)^2 := by nlinarith
  have hprod : (9 : ℝ) ≤ (R : ℝ)^2 * (multiplicity R : ℝ)^2 := by nlinarith
  have hfactor : 0 ≤ 1 + 3 * (R : ℝ) / 2 := by positivity
  have hmul := mul_nonneg hfactor (show 0 ≤ 27 * (R : ℝ)^2 * (multiplicity R : ℝ)^2 - 72 by nlinarith)
  have hlast : 0 ≤ 5 * (R : ℝ) * multiplicity R := by positivity
  unfold incidenceA incidenceB
  nlinarith

/-- The useful uniform R-modulus, with no auxiliary degree or context count. -/
theorem repairModulus_formula (R : ℕ) :
    repairModulus R = 216 * (R : ℝ)^2 * (multiplicity R : ℝ)^2 * (1 + 3 * (R : ℝ) / 2) +
      40 * R * multiplicity R := by
  unfold repairModulus incidenceB
  ring

theorem repairModulus_values : repairModulus 3 = 10812 ∧ repairModulus 6 = 7778400 ∧
    repairModulus 12 = 1787728800 := by
  norm_num [repairModulus, incidenceB, multiplicity, Nat.choose]

namespace Actual
open ActualContext GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Actual disjoint core selection with the original exact incidence constants. -/
theorem exists_actual_cores (h : LocallyClustered J H) {R : ℕ} (hR : 3 ≤ R)
    (hr : RankBound J H R) {μ : ℝ} (hμ : 0 < μ) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ T ∈ P, T.card = 3 ∧ (∃ C ∈ contexts J H, T ⊆ C)) ∧
      covered P ⊆ goodVertices (contexts J H) (weights J H) R μ ∧
      badLoad (contexts J H) (weights J H) P ≤
        (incidenceA R * degreeVariance J μ + incidenceB R * ((N3 J H : ℝ) + (P3 J H : ℝ))) / μ := by
  have hw : ∀ C ∈ contexts J H, 0 ≤ weights J H C := fun _ _ => Nat.cast_nonneg _
  obtain ⟨P, hdis, hp, hgood, hb⟩ := exists_disjoint_cores hw hR
    (fun _ hc => context_rank_le hr hc) hμ
  rw [variance_eq J H h μ, unsignedEnergy_eq J H] at hb
  exact ⟨P, hdis, hp, hgood, hb⟩

/-- Full kernel repair mechanism, exposing both the cores and the actual deletion.
The packets need not themselves occur as contexts. -/
theorem actual_core_repair (h : LocallyClustered J H) {R : ℕ} (hR : 3 ≤ R)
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
        repairModulus R * (degreeVariance J μ + (N3 J H : ℝ) + (P3 J H : ℝ)) / μ := by
  obtain ⟨P, hdis, hp, hgood, hb⟩ := exists_actual_cores J H h hR hr hμ
  have hthree : ∀ T ∈ P, T.card = 3 := fun T ht => (hp T ht).1
  have hactual : ∀ T ∈ P, ∃ C ∈ contexts J H, T ⊆ C := fun T ht => (hp T ht).2
  have hcost := deletion_bound_real J H h hdis hthree hactual
  refine ⟨P, hdis, ?_, hgood, repair_le P hdis, repair_isFullThree J hdis hthree, hcost, hb, ?_⟩
  · intro T ht
    exact ⟨hthree T ht, hactual T ht, core_isClique J H h (hactual T ht)⟩
  · have hv : 0 ≤ degreeVariance J μ := sum_nonneg (fun _ _ => sq_nonneg _)
    have ha := mul_le_mul_of_nonneg_right (incidenceA_le_incidenceB hR) hv
    calc
      _ ≤ 8 * badLoad (contexts J H) (weights J H) P := hcost
      _ ≤ 8 * ((incidenceA R * degreeVariance J μ + incidenceB R *
          ((N3 J H : ℝ) + (P3 J H : ℝ))) / μ) := by linarith
      _ ≤ 8 * ((incidenceB R * degreeVariance J μ + incidenceB R *
          ((N3 J H : ℝ) + (P3 J H : ℝ))) / μ) := by gcongr
      _ = _ := by unfold repairModulus; ring

/-- Source-free finite spanning full-three endpoint, on precisely the original V. -/
theorem exists_fullThree_repair (h : LocallyClustered J H) {R : ℕ} (hR : 3 ≤ R)
    (hr : RankBound J H R) {μ : ℝ} (hμ : 0 < μ) :
    ∃ Y : SimpleGraph V, ∃ _ : DecidableRel Y.Adj,
      Y ≤ J ∧ IsFullThree Y ∧
      (J.edgeFinset.card : ℝ) - Y.edgeFinset.card ≤
        repairModulus R * (degreeVariance J μ + (N3 J H : ℝ) + (P3 J H : ℝ)) / μ := by
  obtain ⟨P, hdis, _, _, hsub, hfull, _, _, hcost⟩ := actual_core_repair J H h hR hr hμ
  exact ⟨repair J P hdis, inferInstance, hsub, hfull, hcost⟩

end Actual
end TripleCore
