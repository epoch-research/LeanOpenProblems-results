import Submission.StarWindowCoreMass

/-!
# All-label external ranks after whole-core discards

Ranks are defined on every original label, including helpers inside retained
references. The exact double count uses only retained GOOD anchors. Their
external original edges still lie in the OLD pre-discard loss ledger; no bound
on the total edges lost by discarding entire cores is asserted.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Anchors adjacent to `x` in a different retained core, or in any retained
core if `x` belongs to none. All original edges are tested. -/
def externalAnchors (P : Finset V) (t : ℝ) (C : Finset (Finset V)) (x : V) : Finset V :=
  C.biUnion fun U => (goodEligible G P t U).filter fun v => G.Adj x v ∧ x ∉ U

/-- The all-label external anchor rank `k_ext`. -/
def externalRank (P : Finset V) (t : ℝ) (C : Finset (Finset V)) (x : V) : ℕ :=
  (externalAnchors G P t C x).card

/-- Deficit at an anchor, zero off the anchor set. Disjoint cores ensure that
at an anchor this is exactly its original external degree in its one core. -/
def anchorDeficit (P : Finset V) (t : ℝ) (C : Finset (Finset V)) (v : V) : ℕ :=
  ∑ U ∈ C, if v ∈ goodEligible G P t U then externalDegree G U v else 0

/-- Exceptional labels are not removed from the references. -/
def exceptional (Ω P : Finset V) (t q : ℝ) (C : Finset (Finset V)) : Finset V :=
  Ω.filter fun x => q < (externalRank G P t C x : ℝ)

lemma externalRank_sum_cores (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) (x : V) :
    externalRank G P t C x =
      ∑ U ∈ C, ((goodEligible G P t U).filter fun v => G.Adj x v ∧ x ∉ U).card := by
  apply Finset.card_biUnion
  intro U hU W hW hne
  exact (goodEligible_disjoint G P t hC hU hW hne).mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)

lemma sum_externalRank (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) :
    (∑ x, externalRank G P t C x) =
      ∑ U ∈ C, ∑ v ∈ goodEligible G P t U, externalDegree G U v := by
  classical
  simp_rw [externalRank_sum_cores G P t hC]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  have hb (x : V) : ((goodEligible G P t U).filter fun v => G.Adj x v ∧ x ∉ U).card =
      ∑ v ∈ goodEligible G P t U, if G.Adj x v ∧ x ∉ U then 1 else 0 := by simp
  simp_rw [hb]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_boole]
  have hs : (Finset.univ.filter fun x => G.Adj x v ∧ x ∉ U) = G.neighborFinset v \ U := by
    ext x
    simp [G.adj_comm]
  simp only [hs, Nat.cast_id, externalDegree]

lemma anchorDeficit_zero_of_not_anchor (P : Finset V) (t : ℝ) (C : Finset (Finset V))
    {v : V} (hv : v ∉ anchors G P t C) : anchorDeficit G P t C v = 0 := by
  apply Finset.sum_eq_zero
  intro U hU
  have hn : v ∉ goodEligible G P t U := fun h => hv (Finset.mem_biUnion.mpr ⟨U, hU, h⟩)
  simp [hn]

lemma anchorDeficit_at_core (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id)
    {U : Finset V} (hU : U ∈ C) {v : V} (hv : v ∈ goodEligible G P t U) :
    anchorDeficit G P t C v = externalDegree G U v := by
  classical
  unfold anchorDeficit
  rw [Finset.sum_eq_single U]
  · simp [hv]
  · intro W hW hne
    have hn : v ∉ goodEligible G P t W := by
      intro hvW
      exact (Finset.disjoint_left.mp (hC hW hU hne))
        (goodEligible_subset G P t W hvW) (goodEligible_subset G P t U hv)
    simp [hn]
  · exact fun hn => (hn hU).elim

/-- Exact retained-incidence identity, also after arbitrary whole-core discards. -/
theorem sum_externalRank_eq_sum_anchorDeficit (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) :
    (∑ x, externalRank G P t C x) = ∑ v ∈ anchors G P t C, anchorDeficit G P t C v := by
  rw [sum_externalRank G P t hC]
  have hz : (∑ v ∈ anchors G P t C, anchorDeficit G P t C v) =
      ∑ v, anchorDeficit G P t C v := by
    exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv =>
      anchorDeficit_zero_of_not_anchor G P t C hv)
  rw [hz]
  unfold anchorDeficit
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- In a retained core the rank counts exactly neighbors in anchors outside that
core. Its bad anchors and all helpers remain ordinary reference vertices. -/
lemma externalAnchors_at_core (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id)
    {U : Finset V} (hU : U ∈ C) {x : V} (hx : x ∈ U) :
    externalAnchors G P t C x = G.neighborFinset x ∩ (anchors G P t C \ U) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨W, hW, hvW⟩ := Finset.mem_biUnion.mp hv
    have hg := Finset.mem_filter.mp hvW
    refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hg.2.1,
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨W, hW, hg.1⟩, ?_⟩⟩
    intro hvU
    by_cases he : W = U
    · exact hg.2.2 (he.symm ▸ hx)
    · exact (Finset.disjoint_left.mp (hC hW hU he)) (goodEligible_subset G P t W hg.1) hvU
  · intro hv
    have hh := Finset.mem_inter.mp hv
    have hh' := Finset.mem_sdiff.mp hh.2
    obtain ⟨W, hW, hvW⟩ := Finset.mem_biUnion.mp hh'.1
    apply Finset.mem_biUnion.mpr
    refine ⟨W, hW, Finset.mem_filter.mpr ⟨hvW, (G.mem_neighborFinset x v).mp hh.1, ?_⟩⟩
    intro hxW
    by_cases he : U = W
    · exact hh'.2 (he.symm ▸ goodEligible_subset G P t W hvW)
    · exact (Finset.disjoint_left.mp (hC hU hW he)) hx hxW

lemma externalAnchors_outside_cores (P : Finset V) (t : ℝ) (C : Finset (Finset V))
    {x : V} (hx : ∀ U ∈ C, x ∉ U) :
    externalAnchors G P t C x = G.neighborFinset x ∩ anchors G P t C := by
  classical
  ext v
  simp only [externalAnchors, anchors, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨U, hU, hv, ha, _⟩
    exact ⟨ha, U, hU, hv⟩
  · rintro ⟨ha, U, hU, hv⟩
    exact ⟨U, hU, hv, ha, hx U hU⟩

lemma externalRank_at_core_le (P : Finset V) (t : ℝ) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id)
    {U : Finset V} (hU : U ∈ C) {x : V} (hx : x ∈ U) :
    externalRank G P t C x ≤ externalDegree G U x := by
  unfold externalRank externalDegree
  rw [externalAnchors_at_core G P t hC hU hx]
  apply Finset.card_le_card
  intro v hv
  have hv' := Finset.mem_inter.mp hv
  exact Finset.mem_sdiff.mpr ⟨hv'.1, (Finset.mem_sdiff.mp hv'.2).2⟩

lemma exceptional_disjoint_anchors (Ω P : Finset V) {t q : ℝ} (htq : t ≤ q)
    {C : Finset (Finset V)} (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) :
    Disjoint (exceptional G Ω P t q C) (anchors G P t C) := by
  apply Finset.disjoint_left.mpr
  intro v hvX hvA
  have hvq := (Finset.mem_filter.mp hvX).2
  obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp hvA
  have hv' := (mem_goodEligible G P t U v).mp hv
  have hr : (externalRank G P t C v : ℝ) ≤ externalDegree G U v := by
    exact_mod_cast externalRank_at_core_le G P t hC hU hv'.2.1
  linarith [hv'.2.2]

variable {Ω P : Finset V} (hP : P ⊆ Ω)
variable (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
variable {d a t : ℝ} (T : Peeling (fullStarGraph G Ω P) d a Ω)

include hP hclosed

/-- This applies to ANY retained subfamily of the actual terminal cores. It
charges retained-anchor incidences only, not all discarded edges. -/
theorem retained_incidence_le {C : Finset (Finset V)} (hCT : C ⊆ T.cores) :
    (∑ x, (externalRank G P t C x : ℝ)) =
      ∑ v ∈ anchors G P t C, (anchorDeficit G P t C v : ℝ) ∧
    (∑ x, (externalRank G P t C x : ℝ)) ≤ 2 * (T.loss.card : ℝ) := by
  have hC : (↑C : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hU _ hW hne => T.cores_disjoint (hCT hU) (hCT hW) hne
  have he : (∑ x, (externalRank G P t C x : ℝ)) =
      ∑ v ∈ anchors G P t C, (anchorDeficit G P t C v : ℝ) := by
    exact_mod_cast sum_externalRank_eq_sum_anchorDeficit G P t hC
  refine ⟨he, ?_⟩
  rw [he]
  calc
    (∑ v ∈ anchors G P t C, (anchorDeficit G P t C v : ℝ)) ≤
        ∑ v ∈ anchors G P t C, (incidence T.loss v : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp hv
      rw [anchorDeficit_at_core G P t hC hU hv]
      have hv' := (mem_goodEligible G P t U v).mp hv
      exact_mod_cast eligible_external_le_loss G Ω P hP hclosed T (hCT hU) hv'.1 hv'.2.1
    _ ≤ ∑ v, (incidence T.loss v : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := sum_incidence_real (fullStarGraph G Ω P) T.loss T.loss_subset_edges

lemma externalRank_outside_support {C : Finset (Finset V)} {x : V} (hx : x ∉ Ω) :
    externalRank G P t C x = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp hv
  have hv' := Finset.mem_filter.mp hv
  have hvP := ((mem_goodEligible G P t U v).mp hv'.1).1
  exact hx (hclosed v hvP x hv'.2.1.symm)

/-- The exceptional-label Markov bound, with strictness inherited from the
original loss bound, including an empty exceptional set. -/
theorem exceptional_card_lt {C : Finset (Finset V)} (hCT : C ⊆ T.cores) {q : ℝ} (hq : 0 < q)
    (hloss : (T.loss.card : ℝ) < 2 * (Ω.card : ℝ) * d) :
    ((exceptional G Ω P t q C).card : ℝ) < 4 * (Ω.card : ℝ) * d / q := by
  have hinc := (retained_incidence_le G hP hclosed T hCT (t := t)).2
  have hm : ((exceptional G Ω P t q C).card : ℝ) * q ≤
      ∑ x, (externalRank G P t C x : ℝ) := by
    calc
      ((exceptional G Ω P t q C).card : ℝ) * q = ∑ _ ∈ exceptional G Ω P t q C, q := by simp
      _ ≤ ∑ x ∈ exceptional G Ω P t q C, (externalRank G P t C x : ℝ) :=
        Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
      _ ≤ ∑ x, (externalRank G P t C x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  apply (lt_div_iff₀ hq).mpr
  linarith

end StarWindow
