import Mathlib

/-! # Packing two matchings in the same vertex set

The conflict graph of the two matchings has maximum degree two. On equal-size sides,
grow a set `X` on the left with at most `|X|+1` neighbors. If the extra neighbor is
already used, there are more *unselected left* than *uncovered right* vertices, so
some unselected left vertex has at most one uncovered neighbor (by double-counting).
-/

open Finset
namespace E713
namespace MatchPack

variable {ι κ V : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- A sparse side of a degree-at-most-two relation. -/
theorem few_new_neighbors (N : ι → Finset κ) (S : Finset ι) (T : Finset κ)
    (hcard : T.card < S.card) (hdeg : ∀ j ∈ T, (S.filter (fun i ↦ j ∈ N i)).card ≤ 2) :
    ∃ i ∈ S, ((N i) ∩ T).card ≤ 1 := by
  by_contra! ha
  have hc (i : ι) : ((N i) ∩ T).card = ∑ j ∈ T, if j ∈ N i then 1 else 0 := by
    rw [← card_filter]
    congr 1; ext j; simp [and_comm]
  have hcount : 2*S.card ≤ 2*T.card := calc
    2*S.card = ∑ _i ∈ S, 2 := by simp [mul_comm]
    _ ≤ ∑ i ∈ S, ((N i) ∩ T).card := sum_le_sum fun i hi ↦ ha i hi
    _ = ∑ j ∈ T, ∑ i ∈ S, if j ∈ N i then 1 else 0 := by simp_rw [hc]; rw [sum_comm]
    _ ≤ ∑ _j ∈ T, 2 := by
      apply sum_le_sum; intro j hj; rw [← card_filter]; apply hdeg _ hj
    _ = _ := by simp [mul_comm]
  omega

/-- From a relation of maximum degree two on both sides, choose `s` vertices on the
left with neighborhood of size at most `s+1`, when the two sides have equal size. -/
theorem exists_small_neighborhood (N : ι → Finset κ) (L : Finset ι) (R : Finset κ)
    (hsame : L.card = R.card) (hrange : ∀ i ∈ L, N i ⊆ R)
    (hl : ∀ i ∈ L, (N i).card ≤ 2) (hr : ∀ j ∈ R, (L.filter (fun i ↦ j ∈ N i)).card ≤ 2)
    (s : ℕ) (hs : s ≤ L.card) :
    ∃ X ⊆ L, X.card = s ∧ (X.biUnion N).card ≤ s+1 := by
  induction s with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ s ih =>
    obtain ⟨X, hX, hXc, hY⟩ := ih (by omega)
    let Y := X.biUnion N
    have hYR : Y ⊆ R := fun j hj ↦ by
      obtain ⟨i, hi, hij⟩ := mem_biUnion.mp hj; exact hrange i (hX hi) hij
    have hXL : (L \ X).card = L.card - s := by rw [card_sdiff_of_subset hX, hXc]
    have hYR' : (R \ Y).card = R.card - Y.card := card_sdiff_of_subset hYR
    have hstep : ∃ i ∈ L \ X, ((N i) ∪ Y).card ≤ s+2 := by
      by_cases hc : Y.card ≤ s
      · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (L \ X).card)
        exact ⟨i, hi, (card_union_le ..).trans (by have hh := hl i (mem_sdiff.mp hi).1; omega)⟩
      · have hdeg (j : κ) (hj : j ∈ R \ Y) :
            ((L \ X).filter (fun i ↦ j ∈ N i)).card ≤ 2 := by
          refine le_trans (card_le_card ?_) (hr j (mem_sdiff.mp hj).1)
          exact filter_subset_filter _ sdiff_subset
        obtain ⟨i, hi, hi'⟩ := few_new_neighbors N (L \ X) (R \ Y) (by omega) hdeg
        have hrange' := hrange i (mem_sdiff.mp hi).1
        have hcover : (N i) ∪ Y ⊆ ((N i) ∩ (R \ Y)) ∪ Y := by
          intro j hj; rcases mem_union.mp hj with hj | hj
          · by_cases hy : j ∈ Y
            · exact mem_union_right _ hy
            · exact mem_union_left _ (mem_inter.mpr ⟨hj, mem_sdiff.mpr ⟨hrange' hj, hy⟩⟩)
          · exact mem_union_right _ hj
        have hv : Y.card ≤ s + 1 := hY
        exact ⟨i, hi, (card_le_card hcover).trans ((card_union_le ..).trans (by omega))⟩
    obtain ⟨i, hi, hi'⟩ := hstep
    refine ⟨insert i X, insert_subset (mem_sdiff.mp hi).1 hX, ?_, ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hXc]
    · rw [biUnion_insert]; exact hi'

/-- A matching is represented by a finite index set and its disjoint sets of endpoints.
The endpoints on the two sides need not be prepartitioned by orientation. -/
theorem two_matchings [DecidableEq V] (left : ι → Finset V) (right : κ → Finset V)
    (L : Finset ι) (R : Finset κ) (hl : ∀ i ∈ L, (left i).card ≤ 2)
    (hr : ∀ j ∈ R, (right j).card ≤ 2)
    (hld : (L : Set ι).PairwiseDisjoint left) (hrd : (R : Set κ).PairwiseDisjoint right)
    (s : ℕ) (hL : 2*s+1 ≤ L.card) (hR : 2*s+1 ≤ R.card) :
    ∃ X ⊆ L, ∃ Y ⊆ R, X.card = s ∧ Y.card = s ∧
      ∀ i ∈ X, ∀ j ∈ Y, Disjoint (left i) (right j) := by
  classical
  obtain ⟨L', hL', hLc⟩ := exists_subset_card_eq hL
  obtain ⟨R', hR', hRc⟩ := exists_subset_card_eq hR
  let N : ι → Finset κ := fun i ↦ R'.filter fun j ↦ ¬ Disjoint (left i) (right j)
  have hrange (i : ι) (_hi : i ∈ L') : N i ⊆ R' := filter_subset ..
  have hleft (i : ι) (hi : i ∈ L') : (N i).card ≤ 2 := by
    calc
      _ ≤ ((left i).biUnion fun x ↦ R'.filter fun j ↦ x ∈ right j).card := by
        apply card_le_card; intro j hj
        obtain ⟨x, hx0⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hj).2
        obtain ⟨hx, hx'⟩ := mem_inter.mp hx0
        exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨(mem_filter.mp hj).1, hx'⟩⟩
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _x ∈ left i, 1 := by
        apply sum_le_sum; intro x _; apply card_le_one_iff.mpr
        intro a b ha hb; by_contra hab
        exact disjoint_left.mp (hrd (hR' (mem_filter.mp ha).1) (hR' (mem_filter.mp hb).1) hab)
          (mem_filter.mp ha).2 (mem_filter.mp hb).2
      _ ≤ _ := by simpa using hl i (hL' hi)
  have hright (j : κ) (hj : j ∈ R') : (L'.filter fun i ↦ j ∈ N i).card ≤ 2 := by
    calc
      _ ≤ ((right j).biUnion fun x ↦ L'.filter fun i ↦ x ∈ left i).card := by
        apply card_le_card; intro i hi
        obtain ⟨x, hx0⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp (mem_filter.mp hi).2).2
        obtain ⟨hx, hx'⟩ := mem_inter.mp hx0
        exact mem_biUnion.mpr ⟨x, hx', mem_filter.mpr ⟨(mem_filter.mp hi).1, hx⟩⟩
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _x ∈ right j, 1 := by
        apply sum_le_sum; intro x _; apply card_le_one_iff.mpr
        intro a b ha hb; by_contra hab
        exact disjoint_left.mp (hld (hL' (mem_filter.mp ha).1) (hL' (mem_filter.mp hb).1) hab)
          (mem_filter.mp ha).2 (mem_filter.mp hb).2
      _ ≤ _ := by simpa using hr j (hR' hj)
  obtain ⟨X, hX, hXc, hsize⟩ := exists_small_neighborhood N L' R' (by omega) hrange hleft hright s (by omega)
  have subR : X.biUnion N ⊆ R' := by
    intro j hj; obtain ⟨i, hi, hij⟩ := mem_biUnion.mp hj; exact hrange i (hX hi) hij
  have hav : s ≤ (R' \ X.biUnion N).card := by rw [card_sdiff_of_subset subR]; omega
  obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hav
  refine ⟨X, hX.trans hL', Y, hY.trans (sdiff_subset.trans hR'), hXc, hYc, ?_⟩
  intro i hi j hj
  obtain ⟨hjR, hn⟩ := mem_sdiff.mp (hY hj)
  by_contra h
  exact hn <| mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hjR, h⟩⟩

end MatchPack
end E713
