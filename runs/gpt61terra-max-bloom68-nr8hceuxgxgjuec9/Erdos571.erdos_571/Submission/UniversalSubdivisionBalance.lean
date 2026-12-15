import Submission.UniversalSubdivisionPath
import Submission.UniversalSubdivisionPower
import Submission.UniversalOrbitSlack

/-!
# Balance and slack of the private-path operation

This file works directly with the finite graph constructed in
`UniversalSubdivision`.  It uses the selected-path lemma and the
complement-slack formulation of the existing rooted-balance predicate.
No extremal upper-transfer theorem is used.
-/

open Finset SimpleGraph
open scoped Classical BigOperators
open E571UniversalSubdivisionPath
open E571UniversalOrbitSlack

namespace E571UniversalSubdivision
set_option maxHeartbeats 1200000


variable {W : Type*} [Fintype W] [DecidableEq W]

abbrev QVertex (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ) :=
  E571UniversalSubdivision.Vertex F c d (Occupied c U)

/-- The old nonroots retained by a new nonroot selection. -/
noncomputable def oldChoice (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) : Finset W :=
  U.filter fun w => old w ∈ Y

@[simp] theorem mem_oldChoice (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) (w : W) :
    w ∈ oldChoice F c U d Y ↔ w ∈ U ∧ old w ∈ Y := by
  classical
  unfold oldChoice
  exact Finset.mem_filter

/-- Every root is always active; a nonroot is active exactly when selected. -/
noncomputable def activeVertices (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) : Finset (QVertex F c U d) :=
  (QNonroots F c U d)ᶜ ∪ Y

/-- Restrict the active set to the vertices of a particular private path. -/
noncomputable def pathSelection (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) (e : Edge F c) : Finset (Fin (d+2)) :=
  univ.filter fun i => pathAt e i ∈ activeVertices F c U d Y

@[simp] theorem mem_pathSelection (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (Y : Finset (QVertex F c U d)) (e : Edge F c) (i : Fin (d+2)) :
    i ∈ pathSelection F c U d Y e ↔ pathAt e i ∈ activeVertices F c U d Y := by
  simp [pathSelection]

@[simp] theorem interior_mem_active (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (Y : Finset (QVertex F c U d)) (e : Edge F c) (j : Fin d) :
    mid e j ∈ activeVertices F c U d Y ↔ mid e j ∈ Y := by
  simp [activeVertices, QNonroots]

@[simp] theorem apex_mem_active (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (Y : Finset (QVertex F c U d)) (a : Occupied c U) :
    apex a ∈ activeVertices F c U d Y := by
  simp [activeVertices, QNonroots]

/-- An old vertex is active iff it is an old root or a selected old nonroot. -/
theorem old_mem_active_iff (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (Y : Finset (QVertex F c U d)) (w : W) :
    old w ∈ activeVertices F c U d Y ↔ w ∈ Uᶜ ∪ oldChoice F c U d Y := by
  simp only [activeVertices, QNonroots, mem_union, mem_compl, old_mem_nonroots,
    oldChoice, mem_filter]
  tauto

/-- A new selection splits into old choices and per-edge private interiors. -/
theorem selection_card (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (Y : Finset (QVertex F c U d)) (hY : Y ⊆ QNonroots F c U d) :
    Y.card = (oldChoice F c U d Y).card +
      ∑ e : Edge F c, (selectedInterior d (pathSelection F c U d Y e)).card := by
  classical
  let I : Finset (Edge F c × Fin d) := univ.filter fun z => mid z.1 z.2 ∈ Y
  have hrep : Y = (oldChoice F c U d Y).disjSum (I.disjSum ∅) := by
    ext v
    cases v with
    | inl w =>
      have hwu : (Sum.inl w : QVertex F c U d) ∈ Y → w ∈ U := by
        intro h
        have h' := hY h
        simpa [QNonroots, nonroots] using h'
      rw [Finset.inl_mem_disjSum, mem_oldChoice]
      exact ⟨fun h => ⟨hwu h, h⟩, And.right⟩
    | inr v =>
      cases v with
      | inl z =>
        rcases z with ⟨e,j⟩
        simp [I, mid]
      | inr a =>
        have ha : (Sum.inr (Sum.inr a) : QVertex F c U d) ∉ Y := by
          intro hh
          have := hY hh
          simpa [QNonroots, nonroots] using this
        simp [I, ha]
  have hcard : I.card = ∑ e : Edge F c,
      (selectedInterior d (pathSelection F c U d Y e)).card := by
    dsimp [I]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e he
    unfold selectedInterior
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j hj
    have hmem : interiorPos j ∈ pathSelection F c U d Y e ↔ mid e j ∈ Y := by
      rw [mem_pathSelection]
      rw [show pathAt (A := Occupied c U) e (interiorPos j) = mid e j from pathAt_mid e j]
      exact interior_mem_active F c U d Y e j
    by_cases hz : mid e j ∈ Y <;> simp [hmem, hz]
  calc
    Y.card = ((oldChoice F c U d Y).disjSum (I.disjSum ∅)).card := congrArg Finset.card hrep
    _ = _ := by rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_empty, add_zero, hcard]

/-- Each labelled segment is active iff its endpoints belong to the selected
path positions. -/
theorem segment_internal_iff (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (Y : Finset (QVertex F c U d)) (e : Edge F c) (i : Fin (d+1)) :
    segment (A := Occupied c U) (e,i) ∈ (activeVertices F c U d Y).sym2 ↔
      i ∈ selectedSegments d (pathSelection F c U d Y e) := by
  simp [segment, Finset.mem_sym2_iff, Sym2.mem_iff, selectedSegments, pathSelection]

/-- An apex edge is active exactly when its old nonroot is selected. -/
theorem apexEdge_internal_iff (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (Y : Finset (QVertex F c U d)) (u : ↥U) :
    apexEdge (d := d) (occupiedApex c U) u ∈ (activeVertices F c U d Y).sym2 ↔
      old u.val ∈ Y := by
  simp only [apexEdge, Finset.mem_sym2_iff, Sym2.mem_iff]
  have ha := apex_mem_active F c U d Y (occupiedApex c U u)
  have ho : old u.val ∈ activeVertices F c U d Y ↔ old u.val ∈ Y := by
    simp [activeVertices, QNonroots, u.property]
  constructor
  · intro h
    exact ho.mp (h _ (Or.inl rfl))
  · intro h v hv
    rcases hv with rfl | rfl
    · exact ho.mpr h
    · exact ha

/-- The active edges consist of active path segments plus exactly one apex
edge for each selected old nonroot. -/
theorem internal_card (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d : ℕ) (Y : Finset (QVertex F c U d)) :
    (internalEdges (Q F c U d) (activeVertices F c U d Y)).card =
      (∑ e : Edge F c, (selectedSegments d (pathSelection F c U d Y e)).card) +
        (oldChoice F c U d Y).card := by
  classical
  have heq : internalEdges (Q F c U d) (activeVertices F c U d Y) =
      ((univ : Finset (Label F c U d)).filter fun z =>
        edgeOf (d := d) (occupiedApex c U) z ∈ (activeVertices F c U d Y).sym2).image
          (edgeOf (d := d) (occupiedApex c U)) := by
    unfold internalEdges Q
    rw [edgeFinset_eq]
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    aesop
  rw [heq, Finset.card_image_of_injective _ (edgeOf_injective (occupiedApex c U)),
    Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hseg : (∑ z : Edge F c, ∑ i : Fin (d+1),
      if edgeOf (d := d) (occupiedApex c U) (.inl (z,i)) ∈
          (activeVertices F c U d Y).sym2 then 1 else 0) =
      ∑ e : Edge F c, (selectedSegments d (pathSelection F c U d Y e)).card := by
    apply Finset.sum_congr rfl
    intro e he
    unfold selectedSegments
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hm := segment_internal_iff F c U d Y e i
    simp only [selectedSegments, mem_filter, mem_univ, true_and] at hm
    simp only [edgeOf, hm]
  have hap : (∑ u : ↥U,
      if edgeOf (d := d) (occupiedApex c U) (.inr u) ∈
          (activeVertices F c U d Y).sym2 then 1 else 0) =
      (oldChoice F c U d Y).card := by
    simp only [edgeOf, apexEdge_internal_iff]
    change (∑ u : ↥U, (fun w : W => if old (F := F) (c := c) (d := d)
      (A := Occupied c U) w ∈ Y then (1 : ℕ) else 0) u.val) = _
    calc
      _ = ∑ w ∈ U, if old (F := F) (c := c) (d := d) (A := Occupied c U) w ∈ Y
          then (1 : ℕ) else 0 := Finset.sum_coe_sort U (fun w => if
            old (F := F) (c := c) (d := d) (A := Occupied c U) w ∈ Y then 1 else 0)
      _ = _ := by
        unfold oldChoice
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro w hw
        by_cases hh : old (F := F) (c := c) (d := d) (A := Occupied c U) w ∈ Y <;>
          simp [hh]
  rw [hseg, hap]


/-- Oriented old edges induced by the old roots and the retained old
nonroots. -/
noncomputable def oldActive (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) : Finset (Edge F c) :=
  univ.filter fun e => left e ∈ Uᶜ ∪ oldChoice F c U d Y ∧
    right e ∈ Uᶜ ∪ oldChoice F c U d Y

@[simp] theorem mem_oldActive (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) (e : Edge F c) :
    e ∈ oldActive F c U d Y ↔
      left e ∈ Uᶜ ∪ oldChoice F c U d Y ∧ right e ∈ Uᶜ ∪ oldChoice F c U d Y := by
  classical
  unfold oldActive
  simp only [mem_filter, mem_univ, true_and]

/-- Restricting the oriented edge labels computes the old induced-edge
count exactly. -/
theorem oldActive_card (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d))
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    (oldActive F c U d Y).card =
      (internalEdges F (Uᶜ ∪ oldChoice F c U d Y)).card := by
  classical
  have hm (e : Edge F c) :
      oldEdge e ∈ (Uᶜ ∪ oldChoice F c U d Y).sym2 ↔ e ∈ oldActive F c U d Y := by
    rw [mem_oldActive]
    simp [oldEdge, Finset.mem_sym2_iff, Sym2.mem_iff]
  have heq : internalEdges F (Uᶜ ∪ oldChoice F c U d Y) =
      (oldActive F c U d Y).image oldEdge := by
    unfold internalEdges
    rw [edgeFinset_eq_labels F c hc]
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨z,rfl⟩, hz⟩
      exact ⟨z, hm z |>.mp hz, rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,rfl⟩, (hm z).mpr hz⟩
  rw [heq, Finset.card_image_of_injective _ (oldEdge_injective F c)]

/-- If every position of a path is active, the corresponding old edge has
both endpoints active. -/
theorem oldActive_of_full_path (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) (e : Edge F c)
    (h : pathSelection F c U d Y e = univ) : e ∈ oldActive F c U d Y := by
  rw [mem_oldActive]
  have h0 : (⟨0, by omega⟩ : Fin (d+2)) ∈ pathSelection F c U d Y e := by rw [h]; simp
  have hl : (⟨d+1, by omega⟩ : Fin (d+2)) ∈ pathSelection F c U d Y e := by rw [h]; simp
  rw [mem_pathSelection, pathAt_zero, old_mem_active_iff] at h0
  rw [mem_pathSelection, pathAt_last, old_mem_active_iff] at hl
  exact ⟨h0,hl⟩

/-- Each private path contributes at least `-a` for an active old edge,
and at least zero for any other old edge. -/
theorem local_slack_lower (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) (e : Edge F c) :
    (if e ∈ oldActive F c U d Y then -(U.card : ℤ) else 0) ≤
      ((U.card+(d+1)*F.edgeFinset.card : ℕ) : ℤ) *
        (selectedInterior d (pathSelection F c U d Y e)).card -
      ((U.card+d*F.edgeFinset.card : ℕ) : ℤ) *
        (selectedSegments d (pathSelection F c U d Y e)).card := by
  have h := path_slack_lower U.card F.edgeFinset.card d (pathSelection F c U d Y e)
  by_cases hfull : pathSelection F c U d Y e = univ
  · have ha := oldActive_of_full_path F c U d Y e hfull
    simpa [hfull, ha] using h
  · simp only [if_neg hfull] at h
    by_cases ha : e ∈ oldActive F c U d Y
    · simp only [if_pos ha]
      exact (neg_nonpos.mpr (show (0 : ℤ) ≤ U.card by positivity)).trans h
    · simpa only [if_neg ha] using h

/-- Exact decomposition of the new integral slack. -/
theorem new_slack_decomposition (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) (hY : Y ⊆ QNonroots F c U d)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    slack (Q F c U d) (QNonroots F c U d) Y =
      (F.edgeFinset.card : ℤ) * (oldChoice F c U d Y).card +
      ∑ e : Edge F c,
        (((U.card+(d+1)*F.edgeFinset.card : ℕ) : ℤ) *
          (selectedInterior d (pathSelection F c U d Y e)).card -
        ((U.card+d*F.edgeFinset.card : ℕ) : ℤ) *
          (selectedSegments d (pathSelection F c U d Y e)).card) := by
  have hc' := Q_counts F c U d hc
  have hactive : (QNonroots F c U d)ᶜ ∪ Y = activeVertices F c U d Y := by
    ext v
    simp [activeVertices]
  unfold slack
  rw [hactive, hc'.2, hc'.1, selection_card F c U d Y hY, internal_card F c U d Y]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Slack cannot fall below the old slack for the same old choices. -/
theorem slack_ge_old (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (Y : Finset (QVertex F c U d)) (hY : Y ⊆ QNonroots F c U d)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    slack F U (oldChoice F c U d Y) ≤ slack (Q F c U d) (QNonroots F c U d) Y := by
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Edge F c)))
    (fun e _ => local_slack_lower F c U d Y e)
  have hleft : (∑ e : Edge F c, if e ∈ oldActive F c U d Y then -(U.card : ℤ) else 0) =
      -(U.card : ℤ) * (internalEdges F (Uᶜ ∪ oldChoice F c U d Y)).card := by
    rw [← Finset.sum_filter]
    have hf : (univ : Finset (Edge F c)).filter (fun e => e ∈ oldActive F c U d Y) =
        oldActive F c U d Y := by ext e; simp
    rw [hf]
    simp [Finset.sum_const, oldActive_card F c U d Y hc, nsmul_eq_mul, mul_comm]
  rw [hleft] at hsum
  rw [new_slack_decomposition F c U d Y hY hc]
  unfold slack
  linarith

/-- Rooted balance is preserved by `Q`, for all positive subdivision
lengths and any proper old bipartition. -/
theorem Q_balanced (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hbalanced : E571Greedy.BalancedDensity F U) :
    E571Greedy.BalancedDensity (Q F c U d) (QNonroots F c U d) := by
  apply (balanced_iff_slack_nonneg _ _).mpr
  intro Y hY
  have hX : oldChoice F c U d Y ⊆ U := Finset.filter_subset _ _
  have hOld := (balanced_iff_slack_nonneg F U).mp hbalanced (oldChoice F c U d Y) hX
  exact hOld.trans (slack_ge_old F c U d Y hY hc)

end E571UniversalSubdivision
