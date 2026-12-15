import Submission.UniversalSubdivisionBalance

/-!
# The minimizing selection for subdivision slack

Given old nonroots `X`, select all interiors of an old edge exactly when
both of its endpoints lie in the old roots together with `X`.  This file
constructs that selection in the actual graph and proves the minimum-slack
identity, independently of any analytic upper bound.
-/

open Finset SimpleGraph
open scoped Classical BigOperators
open E571UniversalSubdivisionPath
open E571UniversalOrbitSlack

namespace E571UniversalSubdivision

set_option maxHeartbeats 1200000

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Original edges whose two endpoints are in the old roots or `X`. -/
noncomputable def activeAt (F : SimpleGraph W) (c : W → Bool) (U X : Finset W) :
    Finset (Edge F c) :=
  univ.filter fun e => left e ∈ Uᶜ ∪ X ∧ right e ∈ Uᶜ ∪ X

@[simp] theorem mem_activeAt (F : SimpleGraph W) (c : W → Bool) (U X : Finset W)
    (e : Edge F c) : e ∈ activeAt F c U X ↔
      left e ∈ Uᶜ ∪ X ∧ right e ∈ Uᶜ ∪ X := by
  classical
  unfold activeAt
  simp only [mem_filter, mem_univ, true_and]

/-- The minimizing selection: old choices are `X`, with complete private
paths for precisely the active old edges. -/
noncomputable def minimumSelection (F : SimpleGraph W) (c : W → Bool) (U X : Finset W)
    (d : ℕ) : Finset (QVertex F c U d) :=
  X.disjSum (((activeAt F c U X) ×ˢ (univ : Finset (Fin d))).disjSum ∅)

@[simp] theorem old_mem_minimumSelection (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (w : W) :
    old w ∈ minimumSelection F c U X d ↔ w ∈ X := by
  simp [minimumSelection, old]

@[simp] theorem mid_mem_minimumSelection (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (e : Edge F c) (j : Fin d) :
    mid e j ∈ minimumSelection F c U X d ↔ e ∈ activeAt F c U X := by
  simp [minimumSelection, mid]

/-- This is indeed a new nonroot selection. -/
theorem minimumSelection_subset (F : SimpleGraph W) (c : W → Bool) (U X : Finset W)
    (d : ℕ) (hX : X ⊆ U) : minimumSelection F c U X d ⊆ QNonroots F c U d := by
  intro v hv
  cases v with
  | inl w =>
    have hw : w ∈ X := (old_mem_minimumSelection F c U X d w).mp hv
    exact (old_mem_nonroots F c U d (Occupied c U) w).mpr (hX hw)
  | inr v =>
    cases v with
    | inl z =>
      rcases z with ⟨e,j⟩
      exact mid_mem_nonroots F c U d (Occupied c U) e j
    | inr a => simp [minimumSelection] at hv

@[simp] theorem oldChoice_minimumSelection (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (hX : X ⊆ U) :
    oldChoice F c U d (minimumSelection F c U X d) = X := by
  ext w
  rw [mem_oldChoice, old_mem_minimumSelection]
  exact ⟨And.right, fun hw => ⟨hX hw,hw⟩⟩

@[simp] theorem oldActive_minimumSelection (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (hX : X ⊆ U) :
    oldActive F c U d (minimumSelection F c U X d) = activeAt F c U X := by
  ext e
  rw [mem_oldActive, oldChoice_minimumSelection F c U X d hX, mem_activeAt]

/-- For the minimizing selection, all positions on a path are active iff the
old edge's endpoints are active. -/
theorem minimumSelection_path_full_iff (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (hX : X ⊆ U) (e : Edge F c) :
    pathSelection F c U d (minimumSelection F c U X d) e = univ ↔
      e ∈ activeAt F c U X := by
  constructor
  · intro h
    have he := oldActive_of_full_path F c U d (minimumSelection F c U X d) e h
    simpa only [oldActive_minimumSelection F c U X d hX] using he
  · intro he
    obtain ⟨hl,hr⟩ := (mem_activeAt F c U X e).mp he
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    rw [mem_pathSelection]
    unfold pathAt
    split_ifs with h0 hlast
    · rw [old_mem_active_iff, oldChoice_minimumSelection F c U X d hX]
      exact hl
    · rw [old_mem_active_iff, oldChoice_minimumSelection F c U X d hX]
      exact hr
    · rw [interior_mem_active, mid_mem_minimumSelection]
      exact he

/-- On an inactive old edge, no interior vertex is selected. -/
theorem minimumSelection_interior_empty (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (e : Edge F c) (he : e ∉ activeAt F c U X) :
    selectedInterior d (pathSelection F c U d (minimumSelection F c U X d) e) = ∅ := by
  ext j
  simp only [mem_selectedInterior, mem_pathSelection, interiorPos, pathAt_mid,
    interior_mem_active, mid_mem_minimumSelection, he]
  simp

/-- Therefore an inactive old edge also contributes no active segments. -/
theorem minimumSelection_segments_empty (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (hX : X ⊆ U) (e : Edge F c)
    (he : e ∉ activeAt F c U X) :
    (selectedSegments d (pathSelection F c U d (minimumSelection F c U X d) e)).card = 0 := by
  have hnot : pathSelection F c U d (minimumSelection F c U X d) e ≠ univ :=
    fun h => he ((minimumSelection_path_full_iff F c U X d hX e).mp h)
  have hb := selectedSegments_card_le_of_ne_univ d
    (pathSelection F c U d (minimumSelection F c U X d) e) hnot
  rw [minimumSelection_interior_empty F c U X d e he, card_empty] at hb
  omega

/-- The minimizing path's slack contribution is exactly the claimed one. -/
theorem minimumSelection_local_slack (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (hX : X ⊆ U) (e : Edge F c) :
    ((U.card+(d+1)*F.edgeFinset.card : ℕ) : ℤ) *
      (selectedInterior d (pathSelection F c U d (minimumSelection F c U X d) e)).card -
    ((U.card+d*F.edgeFinset.card : ℕ) : ℤ) *
      (selectedSegments d (pathSelection F c U d (minimumSelection F c U X d) e)).card =
    (if e ∈ activeAt F c U X then -(U.card : ℤ) else 0) := by
  by_cases he : e ∈ activeAt F c U X
  · have hf := (minimumSelection_path_full_iff F c U X d hX e).mpr he
    simp only [hf, selectedInterior_univ, selectedSegments_univ, card_univ,
      Fintype.card_fin, if_pos he, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  · have hi := minimumSelection_interior_empty F c U X d e he
    have hs := minimumSelection_segments_empty F c U X d hX e he
    simp only [hi, card_empty, Nat.cast_zero, mul_zero, hs, sub_zero, if_neg he]


/-- The selected full paths attain exactly the old integral slack. -/
theorem minimumSelection_slack_eq (F : SimpleGraph W) (c : W → Bool)
    (U X : Finset W) (d : ℕ) (hX : X ⊆ U)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    slack (Q F c U d) (QNonroots F c U d) (minimumSelection F c U X d) = slack F U X := by
  let Y := minimumSelection F c U X d
  have hY : Y ⊆ QNonroots F c U d := minimumSelection_subset F c U X d hX
  have hx : oldChoice F c U d Y = X := oldChoice_minimumSelection F c U X d hX
  have hact : oldActive F c U d Y = activeAt F c U X :=
    oldActive_minimumSelection F c U X d hX
  have hcard : (activeAt F c U X).card = (internalEdges F (Uᶜ ∪ X)).card := by
    have h := oldActive_card F c U d Y hc
    rwa [hact, hx] at h
  have hsum : (∑ e : Edge F c, if e ∈ activeAt F c U X then -(U.card : ℤ) else 0) =
      -(U.card : ℤ) * (internalEdges F (Uᶜ ∪ X)).card := by
    rw [← Finset.sum_filter]
    have hf : (univ : Finset (Edge F c)).filter (fun e => e ∈ activeAt F c U X) =
        activeAt F c U X := by ext e; simp
    rw [hf]
    simp [Finset.sum_const, hcard, mul_comm]
  change slack (Q F c U d) (QNonroots F c U d) Y = slack F U X
  rw [new_slack_decomposition F c U d Y hY hc, hx]
  change (F.edgeFinset.card : ℤ) * X.card +
    ∑ e : Edge F c,
      (((U.card+(d+1)*F.edgeFinset.card : ℕ) : ℤ) *
        (selectedInterior d (pathSelection F c U d (minimumSelection F c U X d) e)).card -
       ((U.card+d*F.edgeFinset.card : ℕ) : ℤ) *
        (selectedSegments d (pathSelection F c U d (minimumSelection F c U X d) e)).card)
      = slack F U X
  simp_rw [minimumSelection_local_slack F c U X d hX]
  rw [hsum]
  unfold slack
  ring

/-- Exact minimum in Section 6: holding the old nonroots fixed, the explicit
selection attains the old slack and no other selection has smaller slack. -/
theorem Q_slack_minimum (F : SimpleGraph W) (c : W → Bool) (U X : Finset W)
    (d : ℕ) (hX : X ⊆ U)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    slack (Q F c U d) (QNonroots F c U d) (minimumSelection F c U X d) = slack F U X ∧
    ∀ Y ⊆ QNonroots F c U d, oldChoice F c U d Y = X →
      slack (Q F c U d) (QNonroots F c U d) (minimumSelection F c U X d) ≤
        slack (Q F c U d) (QNonroots F c U d) Y := by
  refine ⟨minimumSelection_slack_eq F c U X d hX hc, ?_⟩
  intro Y hY hXY
  rw [minimumSelection_slack_eq F c U X d hX hc, ← hXY]
  exact slack_ge_old F c U d Y hY hc

/-- Balance is preserved and reflected by the graph operation. -/
theorem Q_balanced_iff (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    E571Greedy.BalancedDensity (Q F c U d) (QNonroots F c U d) ↔
      E571Greedy.BalancedDensity F U := by
  constructor
  · intro hQ
    apply (balanced_iff_slack_nonneg F U).mpr
    intro X hX
    have hY := minimumSelection_subset F c U X d hX
    have h := (balanced_iff_slack_nonneg _ _).mp hQ _ hY
    rwa [minimumSelection_slack_eq F c U X d hX hc] at h
  · exact Q_balanced F c U d hc

end E571UniversalSubdivision
