import Submission.StarWindowCoreIncidence

/-!
# Good eligible anchors and whole-core discards

Sampling exclusions change only `goodEligible`, never a reference support or
its edges. Low-good-mass cores may then be discarded as whole routing cores.
This module deliberately makes no new global edge-loss claim after discards.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Eligible labels with small ORIGINAL external degree; references are untouched. -/
def goodEligible (P : Finset V) (t : ℝ) (U : Finset V) : Finset V :=
  (P ∩ U).filter fun v => (externalDegree G U v : ℝ) ≤ t

/-- Only entire cores with at least one thirty-second good eligible density are retained. -/
def retainedCores (P : Finset V) (t : ℝ) (C : Finset (Finset V)) : Finset (Finset V) :=
  C.filter fun U => (U.card : ℝ) / 32 ≤ (goodEligible G P t U).card

/-- Union of the good eligible labels of a specified core family. -/
def anchors (P : Finset V) (t : ℝ) (C : Finset (Finset V)) : Finset V :=
  C.biUnion (goodEligible G P t)

@[simp] lemma mem_goodEligible (P : Finset V) (t : ℝ) (U : Finset V) (v : V) :
    v ∈ goodEligible G P t U ↔ v ∈ P ∧ v ∈ U ∧ (externalDegree G U v : ℝ) ≤ t := by
  simp [goodEligible, and_assoc]

lemma goodEligible_subset (P : Finset V) (t : ℝ) (U : Finset V) : goodEligible G P t U ⊆ U :=
  fun _ h => ((mem_goodEligible G P t U _).mp h).2.1

lemma anchors_subset_eligible (P : Finset V) (t : ℝ) (C : Finset (Finset V)) :
    anchors G P t C ⊆ P := by
  intro v hv
  obtain ⟨U, hU, hvU⟩ := Finset.mem_biUnion.mp hv
  exact ((mem_goodEligible G P t U v).mp hvU).1

lemma goodEligible_disjoint (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) :
    (↑C : Set (Finset V)).PairwiseDisjoint (goodEligible G P t) := by
  intro U hU W hW hne
  exact (hC hU hW hne).mono (goodEligible_subset G P t U) (goodEligible_subset G P t W)

lemma anchors_card (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) :
    (anchors G P t C).card = ∑ U ∈ C, (goodEligible G P t U).card :=
  Finset.card_biUnion (goodEligible_disjoint G P t hC)

lemma retainedCores_subset (P : Finset V) (t : ℝ) (C : Finset (Finset V)) :
    retainedCores G P t C ⊆ C := Finset.filter_subset _ _

lemma retainedCores_density (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    {U : Finset V} (hU : U ∈ retainedCores G P t C) :
    (U.card : ℝ) / 32 ≤ (goodEligible G P t U).card := (Finset.mem_filter.mp hU).2

/-- Losing all low-density cores costs at most one thirty-second of their total
order in good labels. This is a label bound, NOT an edge-loss bound. -/
lemma discarded_good_mass_le (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) :
    ((anchors G P t C).card : ℝ) ≤
      (anchors G P t (retainedCores G P t C)).card + (∑ U ∈ C, (U.card : ℝ)) / 32 := by
  classical
  have hR : (↑(retainedCores G P t C) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hU _ hW hne => hC ((retainedCores_subset G P t C) hU)
      ((retainedCores_subset G P t C) hW) hne
  rw [anchors_card G P t hC, anchors_card G P t hR]
  push_cast
  change (∑ U ∈ C, ((goodEligible G P t U).card : ℝ)) ≤
    (∑ U ∈ C.filter _, ((goodEligible G P t U).card : ℝ)) + _
  rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro U hU
  split_ifs with hden
  · have : (0 : ℝ) ≤ (U.card : ℝ) / 32 := by positivity
    linarith
  · have : ((goodEligible G P t U).card : ℝ) < (U.card : ℝ) / 32 := lt_of_not_ge hden
    linarith

lemma degreeWithin_lt_card {U : Finset V} {v : V} (hv : v ∈ U) : degreeWithin G U v < U.card := by
  let z : (↑U : Set V) := ⟨v, hv⟩
  have hz := (G.induce (↑U : Set V)).degree_lt_card_verts z
  have htype : Fintype.card (↑U : Set V) = U.card := Fintype.card_coe U
  rw [degree_induce_eq_degreeWithin, htype] at hz
  exact hz

lemma retained_good_nonempty (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    {U : Finset V} (hU : U ∈ retainedCores G P t C) (hne : U.Nonempty) :
    (goodEligible G P t U).Nonempty := by
  have hden := retainedCores_density G P t hU
  have hm : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hp : (0 : ℝ) < (goodEligible G P t U).card := by linarith
  exact Finset.card_pos.mp (by exact_mod_cast hp)

lemma good_reference_degree {Ω P : Finset V} (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    {h t : ℝ} (hdegree : ∀ v ∈ P, h ≤ (G.degree v : ℝ))
    {U : Finset V} {v : V} (hv : v ∈ goodEligible G P t U) :
    h - t ≤ (degreeWithin (fullStarGraph G Ω P) U v : ℝ) := by
  have hv' := (mem_goodEligible G P t U v).mp hv
  have heq := eligible_reference_degree_add_external G Ω P hP hclosed hv'.1 (U := U)
  have her : (degreeWithin (fullStarGraph G Ω P) U v : ℝ) + externalDegree G U v = G.degree v := by
    exact_mod_cast heq
  linarith [hdegree v hv'.1, hv'.2.2]

/-- The improved order lower bound uses a GOOD ELIGIBLE anchor, not the helper minimum. -/
lemma retained_order_gt {Ω P : Finset V} (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    {h t d a : ℝ} (hdegree : ∀ v ∈ P, h ≤ (G.degree v : ℝ)) (ht : t ≤ h / 2)
    (T : Peeling (fullStarGraph G Ω P) d a Ω) {U : Finset V}
    (hU : U ∈ retainedCores G P t T.cores) : h / 2 < (U.card : ℝ) := by
  have hpre := retainedCores_subset G P t T.cores hU
  obtain ⟨v, hv⟩ := retained_good_nonempty G P t hU (T.cores_valid U hpre).nonempty
  have hd := good_reference_degree G hP hclosed hdegree hv
  have hlt : (degreeWithin (fullStarGraph G Ω P) U v : ℝ) < U.card := by
    exact_mod_cast degreeWithin_lt_card (fullStarGraph G Ω P)
      ((mem_goodEligible G P t U v).mp hv).2.1
  linarith

/-- Sum of retained orders stays at most the ORIGINAL support order. -/
lemma retained_sum_order_le {d a : ℝ} {Ω P : Finset V} (t : ℝ)
    (T : Peeling (fullStarGraph G Ω P) d a Ω) :
    (∑ U ∈ retainedCores G P t T.cores, U.card) ≤ Ω.card := by
  exact (Finset.sum_le_sum_of_subset (retainedCores_subset G P t T.cores)).trans T.sum_core_card_le

/-- Generic strict core-count consequence of `m_i > h/2`, including the empty family. -/
lemma core_count_lt {C : Finset (Finset V)} {h N : ℝ} (hh : 0 < h) (hN : 0 < N)
    (horder : ∀ U ∈ C, h / 2 < (U.card : ℝ))
    (hsum : (∑ U ∈ C, (U.card : ℝ)) ≤ N) : (C.card : ℝ) < 2 * N / h := by
  classical
  by_cases he : C.Nonempty
  · have hl : (∑ _ ∈ C, h / 2) < ∑ U ∈ C, (U.card : ℝ) := by
      apply Finset.sum_lt_sum
      · intro U hU
        exact (horder U hU).le
      · obtain ⟨U, hU⟩ := he
        exact ⟨U, hU, horder U hU⟩
    simp only [Finset.sum_const, nsmul_eq_mul] at hl
    apply (lt_div_iff₀ hh).mpr
    linarith
  · have hc : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp only [hc, Finset.card_empty, Nat.cast_zero]
    positivity

end StarWindow
