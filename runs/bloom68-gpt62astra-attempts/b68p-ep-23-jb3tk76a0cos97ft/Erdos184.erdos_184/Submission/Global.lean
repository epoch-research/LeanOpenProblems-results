import Submission.Global.Accounting
import Submission.Global.Neighborhood
import Submission.Global.Packing

/-!
# From fractional retirement to a global edge partition

The invariant is a budget on the *current* graph. A heavy cycle pays for
itself from the summable degree charges. A local FR packing pays for itself
from the fixed credits at the vertices it isolates. In either case only
unused edges are passed to the next application of the induction hypothesis.
-/

noncomputable section
open scoped Classical
open SimpleGraph

namespace EG
universe u
namespace Global

/-- Every nonempty residual edge set admits a paid move. We first handle any
active vertex of degree at most `D`: this also disposes of all bounded-order
exceptions to the high-degree estimate and to the FR hypothesis. -/
private lemma paid_move {N C T D : ℕ} (fr : FR.{u} N C) (hT : ∀ t ≥ T, LargeEnough t)
    (hD : 1 + N + 3*T + 12*C ≤ D) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hE : (GEdges G).Nonempty) : PaidStep D G := by
  classical
  by_cases hl : ∃ v, 0 < G.degree v ∧ G.degree v ≤ D
  · obtain ⟨v, hv, hd⟩ := hl
    exact bounded_step D v hv hd
  have hbig (v) (hv : v ∈ G.support) : D < G.degree v := lt_of_not_ge fun h ↦
    hl ⟨v, (G.degree_pos_iff_mem_support v).mpr hv, h⟩
  have hactive : G.support.Nonempty := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with | h a b =>
      exact ⟨a, G.mem_support.mpr ⟨b, mem_GEdges.mp he⟩⟩
  obtain ⟨B,U,hB,hBU,hsup,hn,hsize,z,c,hc,hs⟩ := rotation_region G hactive
    (fun v hv ↦ by have := hbig v hv; omega)
  by_cases hw : 1 ≤ ∑ b ∈ B, weight (G.degree b)
  · exact cycle_step D B hB c hc hs hw
  -- The whole neighborhood of each end lies in `U`. Since every active
  -- degree is large, both `U` and `B` exceed the necessary cutoffs.
  have hm : D < U.card := by
    obtain ⟨b, hb⟩ := hB
    have hsub : G.neighborFinset b ⊆ U := fun x hx ↦ hn b hb ((G.mem_neighborFinset b x).mp hx)
    exact (hbig b (hsup b hb)).trans_le (Finset.card_le_card hsub)
  let A := B.filter fun b ↦ (3*(B.card : ℝ))^alpha ≤ G.degree b
  have hAB : A ⊆ B := Finset.filter_subset ..
  have hpos (b) (hb : b ∈ B) : 0 < G.degree b := (G.degree_pos_iff_mem_support b).mpr (hsup b hb)
  have hhalf : B.card ≤ 2*A.card := many_high B (fun b ↦ G.degree b) hB hpos
    (hT B.card (by omega)) (lt_of_not_ge hw)
  have hdeg (a) (ha : a ∈ A) : (U.card : ℝ)^alpha ≤ G.degree a := by
    have hreal : (U.card : ℝ) ≤ 3*(B.card : ℝ) := by exact_mod_cast hsize
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hreal (by norm_num [alpha])).trans
      (Finset.mem_filter.mp ha).2
  obtain ⟨P,R,hRA,hAR,hcost,hcov⟩ := local_FR fr G A U (hAB.trans hBU)
    (fun a ha ↦ hn a (hAB ha)) (by omega) (by omega) hdeg
  have hBpos := hB.card_pos
  apply retirement_step D P R (Finset.card_pos.mp (by omega)) (fun a ha ↦ hpos a (hAB (hRA ha))) hcov
  calc P.parts.card ≤ C * U.card := hcost
    _ ≤ C * (12 * R.card) := Nat.mul_le_mul_left _ (by omega)
    _ = (12*C) * R.card := by ring
    _ ≤ D * R.card := Nat.mul_le_mul_right _ (by omega)

/-- Exhaust the edges by paid moves. The global invariant is valid regardless
of how cycles and retirement moves are interleaved. -/
private lemma exhaust {V : Type u} [Fintype V] (D : ℕ)
    (step : ∀ G : SimpleGraph V, (GEdges G).Nonempty → PaidStep D G) (G : SimpleGraph V) :
    ∃ P : Pack G, P.used = GEdges G ∧ (P.parts.card : ℝ) ≤ potential D G := by
  classical
  induction hn : (GEdges G).card using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hE : (GEdges G).Nonempty
    · obtain ⟨P, hp, hpay⟩ := step G hE
      obtain ⟨Q, hQ, hbudget⟩ := ih (GEdges (rest P)).card (by rw [← hn]; exact rest_smaller P hp) (rest P) rfl
      let Q' := weaken Q (rest_le P)
      have hused : Q'.used = GEdges G \ P.used := hQ.trans (rest_edges P)
      have hd : Disjoint P.used Q'.used := hused ▸ Finset.disjoint_sdiff
      refine ⟨P.join Q' hd, ?_, ?_⟩
      · rw [Pack.used_join, hused, Finset.union_sdiff_of_subset (used_subset P)]
      · have hj : ((P.join Q' hd).parts.card : ℝ) ≤ (P.parts.card : ℝ) + Q.parts.card := by
          exact_mod_cast P.card_join Q' hd
        linarith
    · refine ⟨Pack.empty G, (Finset.not_nonempty_iff_eq_empty.mp hE).symm, ?_⟩
      simpa using potential_nonneg D G

end Global

open Global in
/-- Fractional retirement with any fixed threshold and cost constant implies a
linear bound on a full partition into edge-disjoint cycles and single edges. -/
theorem global_of_FR {N C : ℕ} (fr : FR.{u} N C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      ∃ P : Pack G, P.used = GEdges G ∧ (P.parts.card : ℝ) ≤ K * (Fintype.card V : ℝ) := by
  obtain ⟨T,hT⟩ := exists_cutoff
  let D := 1 + N + 3*T + 12*C
  refine ⟨(D : ℝ) + ∑' j, weight j, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (show 0 < D by dsimp [D]; omega))
      (tsum_nonneg weight_nonneg)
  · intro V _ G
    obtain ⟨P, he, hbudget⟩ := exhaust D (fun H h ↦ paid_move fr hT le_rfl H h) G
    exact ⟨P, he, hbudget.trans (potential_le D G)⟩

end EG
