import Submission.AgentAK_LimCounting

/-!
# Actual mixed-edge count and finite first moment

This file reduces the expectation of the actual high-stage conflict graph
to a finite sum of the proved labelled collision-event probabilities.  It
uses only first-moment estimates; different events may be dependent.
-/

open Filter MeasureTheory
open AgentAK
open scoped ENNReal

namespace AgentAKLim

abbrev MixedQuad := (ℕ × ℕ) × (ℕ × ℕ)

/-- The event for a quadruple represented as `(high,low)` pairs. -/
def quadEvent (i j : ℕ) (v : MixedQuad) : Set Slope :=
  mixedEvent i j v.1.1 v.2.1 v.1.2 v.2.2

/-- Candidates for which the equality actually holds at the chosen slope. -/
noncomputable def activeMixedCandidates (α : Slope) (i j : ℕ) : Finset MixedQuad := by
  classical
  exact (mixedCandidates i j).filter (fun v => α ∈ quadEvent i j v)

/-- The ordered high edge represented by a quadruple. -/
noncomputable def quadHighEdge (α : Slope) (j : ℕ) (v : MixedQuad) : ℕ × ℕ :=
  (AgentP.markedCode realRadix (realLogDigit α.1 j v.1.1) j,
   AgentP.markedCode realRadix (realLogDigit α.1 j v.2.1) j)

/-- Edges obtained from the finite labelled candidates at lower stages. -/
noncomputable def coveredMixedEdges (α : Slope) (j : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range j).biUnion (fun i =>
    (activeMixedCandidates α i j).image (quadHighEdge α j))

/-- Every genuine edge of the concrete conflict graph is covered by an
actual candidate: recover its four prime labels and use the product gap. -/
theorem conflictPairs_subset_coveredMixedEdges (α : Slope) (j : ℕ) :
    AgentP.conflictPairs (realLogTower α) j ⊆ coveredMixedEdges α j := by
  classical
  intro xy hxy
  rcases xy with ⟨x,y⟩
  obtain ⟨hxyRaw, hxylt, hxyconf⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxyRaw
  change x ∈ (realLogLabels j).image
    (fun p => AgentP.markedCode realRadix (realLogDigit α.1 j p) j) at hx
  change y ∈ (realLogLabels j).image
    (fun p => AgentP.markedCode realRadix (realLogDigit α.1 j p) j) at hy
  obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,hqy⟩ := Finset.mem_image.mp hy
  obtain ⟨_, i, hij, rcode, hrcode, scode, hscode, heq⟩ := hxyconf
  change rcode ∈ (realLogLabels i).image
    (fun r => AgentP.markedCode realRadix (realLogDigit α.1 i r) i) at hrcode
  change scode ∈ (realLogLabels i).image
    (fun s => AgentP.markedCode realRadix (realLogDigit α.1 i s) i) at hscode
  obtain ⟨r,hr,hrr⟩ := Finset.mem_image.mp hrcode
  obtain ⟨s,hs,hss⟩ := Finset.mem_image.mp hscode
  have hpq : p ≠ q := by
    intro hpq
    apply (ne_of_lt hxylt)
    rw [← hpx, ← hqy, hpq]
  have hevent : α ∈ mixedEvent i j p q r s := by
    change AgentP.markedCode realRadix (realLogDigit α.1 j p) j +
        AgentP.markedCode realRadix (realLogDigit α.1 i r) i =
      AgentP.markedCode realRadix (realLogDigit α.1 j q) j +
        AgentP.markedCode realRadix (realLogDigit α.1 i s) i
    rw [hpx, hrr, hqy, hss]
    exact heq
  have hcand := mixedEvent_mem_candidates α i j p q r s hij hp hq hr hs hpq hevent
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_range.mpr hij, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨((p,r),(q,s)), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨hcand, hevent⟩
  · change (AgentP.markedCode realRadix (realLogDigit α.1 j p) j,
      AgentP.markedCode realRadix (realLogDigit α.1 j q) j) = (x,y)
    rw [hpx, hqy]

/-- Finite pointwise cardinality bound for the actual graph. -/
theorem conflictPairs_card_le_active (α : Slope) (j : ℕ) :
    (AgentP.conflictPairs (realLogTower α) j).card ≤
      ∑ i ∈ Finset.range j, (activeMixedCandidates α i j).card := by
  calc
    _ ≤ (coveredMixedEdges α j).card :=
      Finset.card_le_card (conflictPairs_subset_coveredMixedEdges α j)
    _ ≤ ∑ i ∈ Finset.range j,
        ((activeMixedCandidates α i j).image (quadHighEdge α j)).card :=
      Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (by intro i hi; exact Finset.card_image_le)

/-- Each active-candidate cardinality is a finite sum of event indicators. -/
theorem activeMixedCandidates_card_indicator (α : Slope) (i j : ℕ) :
    ((activeMixedCandidates α i j).card : ℝ≥0∞) =
      ∑ v ∈ mixedCandidates i j, (quadEvent i j v).indicator (fun _ => 1) α := by
  classical
  unfold activeMixedCandidates
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases he : α ∈ quadEvent i j v <;> simp [he]

/-- An upper bound uniform in the labels, obtained using `|p-q| ≥ 1`. -/
noncomputable def uniformMixedProbability (i j : ℕ) : ℝ≥0∞ :=
  ((4*realPrecision i + 256*primeTop j : ℕ) : ℝ≥0∞) / (realPrecision j : ℝ≥0∞)

theorem quadEvent_measure_le_uniform (i j : ℕ) (v : MixedQuad)
    (hv : v ∈ mixedCandidates i j) :
    slopeMeasure (quadEvent i j v) ≤ uniformMixedProbability i j := by
  rcases v with ⟨⟨p,r⟩,⟨q,s⟩⟩
  obtain ⟨helig,hp,hr,hq,hs,hpq,_,_⟩ := (mem_mixedCandidates i j p q r s).1 hv
  have hp' := realLogLabels_spec j p hp
  have hq' := realLogLabels_spec j q hq
  have hgap := one_le_abs_nat_difference p q hpq
  have hT : (0 : ℝ) < realPrecision j := by unfold realPrecision; positivity
  have hden : (realPrecision j : ℝ) ≤
      (realPrecision j : ℝ)*|(p : ℝ)-(q : ℝ)| := by nlinarith
  have hdiv : 256*(primeTop j : ℝ)/
      ((realPrecision j : ℝ)*|(p : ℝ)-(q : ℝ)|) ≤
      256*(primeTop j : ℝ)/(realPrecision j : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hT hden
  have hexpr : 4*(realPrecision i : ℝ)/(realPrecision j : ℝ) +
      256*(primeTop j : ℝ)/((realPrecision j : ℝ)*|(p : ℝ)-(q : ℝ)|) ≤
      (((4*realPrecision i + 256*primeTop j : ℕ) : ℝ)/(realPrecision j : ℝ)) := by
    push_cast
    rw [add_div]
    linarith only [hdiv]
  have hid : ENNReal.ofReal
      ((((4*realPrecision i + 256*primeTop j : ℕ) : ℝ))/(realPrecision j : ℝ)) =
      uniformMixedProbability i j := by
    rw [ENNReal.ofReal_div_of_pos hT]
    change ENNReal.ofReal (((4*realPrecision i + 256*primeTop j : ℕ) : ℝ)) /
      ENNReal.ofReal ((realPrecision j : ℕ) : ℝ) =
      ((4*realPrecision i + 256*primeTop j : ℕ) : ℝ≥0∞) / (realPrecision j : ℝ≥0∞)
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  change slopeMeasure (mixedEvent i j p q r s) ≤ uniformMixedProbability i j
  exact (mixedEvent_measure_le_arithmetic i j p q r s (primeTop j) helig.1
    hp'.2.1.pos hq'.2.1.pos hp'.2.2.1 hq'.2.2.1 hpq).trans
    ((ENNReal.ofReal_le_ofReal hexpr).trans_eq hid)

/-- The graph's expected edge count is at most the finite sum of candidate
counts times their uniform event-probability bound. -/
theorem expected_conflictPairs_le_candidates (j : ℕ) :
    (∫⁻ α, ((AgentP.conflictPairs (realLogTower α) j).card : ℝ≥0∞) ∂slopeMeasure) ≤
      ∑ i ∈ Finset.range j,
        ((mixedCandidates i j).card : ℝ≥0∞) * uniformMixedProbability i j := by
  classical
  have hpoint (α : Slope) :
      ((AgentP.conflictPairs (realLogTower α) j).card : ℝ≥0∞) ≤
        ∑ i ∈ Finset.range j,
          ∑ v ∈ mixedCandidates i j, (quadEvent i j v).indicator (fun _ => 1) α := by
    have hc := conflictPairs_card_le_active α j
    have hcast : ((AgentP.conflictPairs (realLogTower α) j).card : ℝ≥0∞) ≤
        ((∑ i ∈ Finset.range j, (activeMixedCandidates α i j).card : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hc
    rw [Nat.cast_sum] at hcast
    simpa only [activeMixedCandidates_card_indicator] using hcast
  have hm (i : ℕ) (v : MixedQuad) :
      Measurable ((quadEvent i j v).indicator (fun _ : Slope => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_mixedEvent i j v.1.1 v.2.1 v.1.2 v.2.2)
  have hint (i : ℕ) :
      (∫⁻ α, ∑ v ∈ mixedCandidates i j,
        (quadEvent i j v).indicator (fun _ => 1) α ∂slopeMeasure) =
      ∑ v ∈ mixedCandidates i j, slopeMeasure (quadEvent i j v) := by
    rw [lintegral_finsetSum _ (by intro v hv; exact hm i v)]
    apply Finset.sum_congr rfl
    intro v hv
    exact lintegral_indicator_one (measurableSet_mixedEvent i j v.1.1 v.2.1 v.1.2 v.2.2)
  calc
    _ ≤ ∫⁻ α, ∑ i ∈ Finset.range j,
        ∑ v ∈ mixedCandidates i j, (quadEvent i j v).indicator (fun _ => 1) α ∂slopeMeasure :=
      lintegral_mono hpoint
    _ = ∑ i ∈ Finset.range j, ∑ v ∈ mixedCandidates i j,
        slopeMeasure (quadEvent i j v) := by
      rw [lintegral_finsetSum _ (by
        intro i hi
        exact Finset.measurable_sum _ (by intro v hv; exact hm i v))]
      exact Finset.sum_congr rfl (by intro i hi; exact hint i)
    _ ≤ ∑ i ∈ Finset.range j,
        ((mixedCandidates i j).card : ℝ≥0∞) * uniformMixedProbability i j := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ _v ∈ mixedCandidates i j, uniformMixedProbability i j :=
          Finset.sum_le_sum (by intro v hv; exact quadEvent_measure_le_uniform i j v hv)
        _ = _ := by simp [nsmul_eq_mul]

#print axioms conflictPairs_subset_coveredMixedEdges
#print axioms conflictPairs_card_le_active
#print axioms activeMixedCandidates_card_indicator
#print axioms quadEvent_measure_le_uniform
#print axioms expected_conflictPairs_le_candidates

end AgentAKLim
