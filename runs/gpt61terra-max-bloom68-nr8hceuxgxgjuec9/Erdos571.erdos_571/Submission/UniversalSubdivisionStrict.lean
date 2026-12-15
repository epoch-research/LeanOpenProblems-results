import Submission.UniversalSubdivisionMinimum

/-!
# Strictness and uniqueness of the slack minimizer

This development uses positive old nonroot and edge counts.  It establishes
that every selection different from the explicit minimum has strictly larger
slack.  It makes no analytic Turán-number assertion.
-/

open Finset SimpleGraph
open scoped Classical BigOperators
open E571UniversalSubdivisionPath E571UniversalOrbitSlack

namespace E571UniversalSubdivision

set_option maxHeartbeats 1200000

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- If a path is not full but has at least one selected interior, its slack
contribution is strictly positive when the old graph has an edge. -/
theorem path_slack_pos (a b d : ℕ) (hb : 0 < b) (S : Finset (Fin (d+2)))
    (hS : S ≠ univ) (hI : (selectedInterior d S).Nonempty) :
    (0 : ℤ) < ((a+(d+1)*b : ℕ) : ℤ) * (selectedInterior d S).card -
      ((a+d*b : ℕ) : ℤ) * (selectedSegments d S).card := by
  have hle : ((selectedSegments d S).card : ℤ) ≤ (selectedInterior d S).card := by
    exact_mod_cast selectedSegments_card_le_of_ne_univ d S hS
  have ht : (0 : ℤ) < (selectedInterior d S).card := by
    exact_mod_cast (Finset.card_pos.mpr hI)
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hp : 0 < (b : ℤ) * (selectedInterior d S).card := mul_pos hb' ht
  have hn : 0 ≤ ((a : ℤ) + (d : ℤ)*b) *
      ((selectedInterior d S).card - (selectedSegments d S).card : ℤ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  have hid : ((a+(d+1)*b : ℕ) : ℤ) * (selectedInterior d S).card -
      ((a+d*b : ℕ) : ℤ) * (selectedSegments d S).card =
      ((a : ℤ) + (d : ℤ)*b) *
        ((selectedInterior d S).card - (selectedSegments d S).card : ℤ) +
        (b : ℤ) * (selectedInterior d S).card := by
    push_cast
    ring
  rw [hid]
  linarith

/-- A disagreement with the prescribed all-or-none interior selection forces
a strict excess in that individual edge's slack. -/
theorem local_slack_strict_of_mismatch (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (d : ℕ) (Y : Finset (QVertex F c U d))
    (ha : 0 < U.card) (hb : 0 < F.edgeFinset.card) (e : Edge F c) (j : Fin d)
    (hmis : ¬ (mid e j ∈ Y ↔ e ∈ oldActive F c U d Y)) :
    (if e ∈ oldActive F c U d Y then -(U.card : ℤ) else 0) <
      ((U.card+(d+1)*F.edgeFinset.card : ℕ) : ℤ) *
        (selectedInterior d (pathSelection F c U d Y e)).card -
      ((U.card+d*F.edgeFinset.card : ℕ) : ℤ) *
        (selectedSegments d (pathSelection F c U d Y e)).card := by
  by_cases he : e ∈ oldActive F c U d Y
  · have hj : mid e j ∉ Y := by
      intro hj
      apply hmis
      exact ⟨fun _ => he, fun _ => hj⟩
    have hnot : pathSelection F c U d Y e ≠ univ := by
      intro hf
      have hp : interiorPos j ∈ pathSelection F c U d Y e := by rw [hf]; simp
      rw [mem_pathSelection] at hp
      change pathAt (A := Occupied c U) e ⟨j.val+1, by have := j.isLt; omega⟩ ∈ _ at hp
      rw [pathAt_mid, interior_mem_active] at hp
      exact hj hp
    have hh := path_slack_lower U.card F.edgeFinset.card d (pathSelection F c U d Y e)
    simp only [if_neg hnot] at hh
    simp only [if_pos he]
    have ha' : (0 : ℤ) < U.card := by exact_mod_cast ha
    linarith
  · have hj : mid e j ∈ Y := by
      by_contra hj
      apply hmis
      exact ⟨fun h => (hj h).elim, fun h => (he h).elim⟩
    have hnot : pathSelection F c U d Y e ≠ univ :=
      fun hf => he (oldActive_of_full_path F c U d Y e hf)
    have hI : (selectedInterior d (pathSelection F c U d Y e)).Nonempty := by
      refine ⟨j, (mem_selectedInterior _ j).mpr ?_⟩
      rw [mem_pathSelection]
      change pathAt (A := Occupied c U) e ⟨j.val+1, by have := j.isLt; omega⟩ ∈ _
      rw [pathAt_mid, interior_mem_active]
      exact hj
    simpa only [if_neg he] using
      path_slack_pos U.card F.edgeFinset.card d hb (pathSelection F c U d Y e) hnot hI

/-- Different selections with the same old part must differ at some private
interior, and the local edge must disagree with the minimizer's rule. -/
theorem exists_mismatch_of_ne_minimum (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (d : ℕ) (Y : Finset (QVertex F c U d))
    (hY : Y ⊆ QNonroots F c U d)
    (hneq : Y ≠ minimumSelection F c U (oldChoice F c U d Y) d) :
    ∃ e : Edge F c, ∃ j : Fin d, ¬ (mid e j ∈ Y ↔ e ∈ oldActive F c U d Y) := by
  by_contra hnone
  have hmatch (e : Edge F c) (j : Fin d) :
      mid e j ∈ Y ↔ e ∈ oldActive F c U d Y := by
    by_contra hh
    exact hnone ⟨e,j,hh⟩
  apply hneq
  ext v
  cases v with
  | inl w =>
    change old w ∈ Y ↔ old w ∈ minimumSelection F c U (oldChoice F c U d Y) d
    rw [old_mem_minimumSelection, mem_oldChoice]
    constructor
    · intro hw
      exact ⟨(old_mem_nonroots F c U d (Occupied c U) w).mp (hY hw), hw⟩
    · exact And.right
  | inr v =>
    cases v with
    | inl z =>
      rcases z with ⟨e,j⟩
      change mid e j ∈ Y ↔ mid e j ∈ minimumSelection F c U (oldChoice F c U d Y) d
      rw [mid_mem_minimumSelection, mem_activeAt, ← mem_oldActive]
      exact hmatch e j
    | inr a =>
      have ha : (Sum.inr (Sum.inr a) : QVertex F c U d) ∉ Y := by
        intro h
        exact (apex_not_mem_nonroots F c U d (Occupied c U) a) (hY h)
      simp [ha, minimumSelection]

/-- Strict improvement over old slack at every non-minimizing selection. -/
theorem slack_gt_old_of_ne_minimum (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (d : ℕ) (Y : Finset (QVertex F c U d))
    (hY : Y ⊆ QNonroots F c U d) (ha : 0 < U.card) (hb : 0 < F.edgeFinset.card)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hne : Y ≠ minimumSelection F c U (oldChoice F c U d Y) d) :
    slack F U (oldChoice F c U d Y) < slack (Q F c U d) (QNonroots F c U d) Y := by
  obtain ⟨e,j,hmis⟩ := exists_mismatch_of_ne_minimum F c U d Y hY hne
  have hsum := Finset.sum_lt_sum (s := (univ : Finset (Edge F c)))
    (fun f _ => local_slack_lower F c U d Y f)
    ⟨e, mem_univ _, local_slack_strict_of_mismatch F c U d Y ha hb e j hmis⟩
  have hleft : (∑ e : Edge F c, if e ∈ oldActive F c U d Y then -(U.card : ℤ) else 0) =
      -(U.card : ℤ) * (internalEdges F (Uᶜ ∪ oldChoice F c U d Y)).card := by
    rw [← Finset.sum_filter]
    have hf : (univ : Finset (Edge F c)).filter (fun e => e ∈ oldActive F c U d Y) =
        oldActive F c U d Y := by ext e; simp
    rw [hf]
    simp [Finset.sum_const, oldActive_card F c U d Y hc, mul_comm]
  rw [hleft] at hsum
  rw [new_slack_decomposition F c U d Y hY hc]
  unfold slack
  linarith

/-- Uniqueness of the minimizing selection when the old counts are positive. -/
theorem Q_slack_unique_minimum (F : SimpleGraph W) (c : W → Bool) (U X : Finset W)
    (d : ℕ) (hX : X ⊆ U) (ha : 0 < U.card) (hb : 0 < F.edgeFinset.card)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    ∀ Y ⊆ QNonroots F c U d, oldChoice F c U d Y = X →
      Y ≠ minimumSelection F c U X d →
      slack (Q F c U d) (QNonroots F c U d) (minimumSelection F c U X d) <
        slack (Q F c U d) (QNonroots F c U d) Y := by
  intro Y hY hXY hne
  rw [minimumSelection_slack_eq F c U X d hX hc, ← hXY]
  apply slack_gt_old_of_ne_minimum F c U d Y hY ha hb hc
  simpa only [hXY] using hne


/-- With independent old roots there are no active old edges when no old
nonroots have been selected. -/
theorem activeAt_empty (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (hcover : RootCover F U) : activeAt F c U ∅ = ∅ := by
  ext e
  rw [mem_activeAt]
  simp only [union_empty, mem_compl]
  constructor
  · intro h
    rcases hcover (edge_adj e) with hl | hr
    · exact (h.1 hl).elim
    · exact (h.2 hr).elim
  · intro h
    exact (Finset.notMem_empty e h).elim

/-- The empty old selection has the empty unique minimizer. -/
theorem minimumSelection_empty (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (hcover : RootCover F U) : minimumSelection F c U ∅ d = ∅ := by
  rw [minimumSelection, activeAt_empty F c U hcover]
  simp

/-- Selecting all old nonroots makes every old edge active. -/
theorem activeAt_full (F : SimpleGraph W) (c : W → Bool) (U : Finset W) :
    activeAt F c U U = univ := by
  ext e
  simp [mem_activeAt]
  tauto

/-- The full old selection has the full new nonroot set as minimizer. -/
theorem minimumSelection_full (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) : minimumSelection F c U U d = QNonroots F c U d := by
  rw [minimumSelection, activeAt_full]
  simp [QNonroots, nonroots, Finset.univ_product_univ]

/-- The empty old selection has zero slack under root independence. -/
theorem slack_empty_of_rootCover (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) (hcover : RootCover F U) :
    slack F U ∅ = 0 := by
  have hX : (∅ : Finset W) ⊆ U := empty_subset U
  have h := oldActive_card F c U 0 (minimumSelection F c U ∅ 0) hc
  rw [oldActive_minimumSelection F c U ∅ 0 hX,
    oldChoice_minimumSelection F c U ∅ 0 hX, activeAt_empty F c U hcover, card_empty] at h
  have h' : (internalEdges F Uᶜ).card = 0 := by simpa using h.symm
  simp [slack, h']

/-- The full old selection has zero slack for any finite graph. -/
theorem slack_full (F : SimpleGraph W) (U : Finset W) : slack F U U = 0 := by
  have he : internalEdges F (univ : Finset W) = F.edgeFinset := by
    ext e
    simp [internalEdges, Finset.mem_sym2_iff]
  unfold slack
  have hu : Uᶜ ∪ U = (univ : Finset W) := by ext w; simp; tauto
  rw [hu,he]
  ring

/-- Strict balance is preserved and reflected under the hypotheses in the
analytic note: positive old counts and independent old roots. -/
theorem Q_strictBalanced_iff (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) (hcover : RootCover F U)
    (ha : 0 < U.card) (hb : 0 < F.edgeFinset.card) :
    StrictBalanced (Q F c U d) (QNonroots F c U d) ↔ StrictBalanced F U := by
  constructor
  · intro hnew
    apply (strict_balanced_iff_slack_pos F U).mpr
    intro X hX hXn hXp
    let Y := minimumSelection F c U X d
    have hY : Y ⊆ QNonroots F c U d := minimumSelection_subset F c U X d hX
    have hYn : Y.Nonempty := by
      obtain ⟨w,hw⟩ := hXn
      exact ⟨old w, (old_mem_minimumSelection F c U X d w).mpr hw⟩
    have hYp : Y ≠ QNonroots F c U d := by
      have hdiff : (U \ X).Nonempty := Finset.sdiff_nonempty.mpr (by
        intro hh
        exact hXp (Finset.Subset.antisymm hX hh))
      obtain ⟨w,hw⟩ := hdiff
      have hwU : w ∈ U := (mem_sdiff.mp hw).1
      have hwn : w ∉ X := (mem_sdiff.mp hw).2
      intro hEq
      have hwY : old (F := F) (c := c) (d := d) (A := Occupied c U) w ∈ Y := by
        rw [hEq]
        exact (old_mem_nonroots F c U d (Occupied c U) w).mpr hwU
      exact hwn ((old_mem_minimumSelection F c U X d w).mp hwY)
    have h := (strict_balanced_iff_slack_pos _ _).mp hnew Y hY hYn hYp
    rwa [minimumSelection_slack_eq F c U X d hX hc] at h
  · intro hold
    apply (strict_balanced_iff_slack_pos _ _).mpr
    intro Y hY hYn hYp
    let X := oldChoice F c U d Y
    have hX : X ⊆ U := Finset.filter_subset _ _
    by_cases hX0 : X = ∅
    · have hne : Y ≠ minimumSelection F c U X d := by
        rw [hX0, minimumSelection_empty F c U d hcover]
        exact hYn.ne_empty
      have hs := slack_gt_old_of_ne_minimum F c U d Y hY ha hb hc hne
      change slack F U X < _ at hs
      rw [hX0, slack_empty_of_rootCover F c U hc hcover] at hs
      exact hs
    · by_cases hXU : X = U
      · have hne : Y ≠ minimumSelection F c U X d := by
          rw [hXU, minimumSelection_full]
          exact hYp
        have hs := slack_gt_old_of_ne_minimum F c U d Y hY ha hb hc hne
        change slack F U X < _ at hs
        rw [hXU, slack_full] at hs
        exact hs
      · have hXn : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
        have hp := (strict_balanced_iff_slack_pos F U).mp hold X hX hXn hXU
        exact hp.trans_le (slack_ge_old F c U d Y hY hc)

end E571UniversalSubdivision
