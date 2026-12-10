import Submission.EG.WedgeBatches
import Submission.EG.WedgePowers

/-! # Wedge phase of the dense reduction

Use maximal edge-disjoint pairs at the centres in `Z`. Place the resulting
paths in bounded-width bins, assigning each nonempty bin connector colour `i`.
Only the degree bound on `X ∪ Z` and the size of the edge set enter the bin
count; no bound on the order of `U` or colour restriction on `Z` is needed. -/
namespace EG
open Filter Wedge

/-- For large ambient order, batch the two-edge wedges and leave at most
one edge to `X` at each centre in `Z`. -/
theorem wedge_phase : ∀ᶠ N : ℕ in atTop, ∀ (X Z U : Finset ℕ) (A : Edges ℕ)
    (col : ℕ → Fin 3) (i : Fin 3), (∀ x ∈ X, col x ≠ i) → X ⊆ U → Disjoint U Z →
    Between A X Z → MaxDeg A (X ∪ Z) (2 * pw N 995) → (A.card : ℝ) ≤ pw N 1460 →
    (∀ x ∈ X, ((adjIn A x Z).card : ℝ) ≤ pw N 844) → ∃ B M, WedgeOut N A X Z U col B M := by
  filter_upwards [Wedge.eventually_margins] with N hm
  intro X Z U A col i hcol hX hUZ hbt hdeg hsize hcap
  obtain ⟨P,M,h,hu,hdj,hone⟩ := exists_packing A X Z
  have slots : P.card ≤ degreeCap N * widthCap N := by
    exact_mod_cast (Nat.cast_le.mpr h.card_le).trans (hsize.trans hm.slots)
  have deg (x) (hx : x ∈ X ∪ Z) : (adjIn A x (X ∪ Z)).card ≤ degreeCap N :=
    Nat.le_floor (hdeg x hx)
  obtain ⟨c,hs⟩ := exists_schedule P List.toFinset hm.pos slots (h.conflicts_le deg)
  obtain ⟨B,hB⟩ := group_schedule h hs hcol hX hUZ
  refine ⟨B,M,hB.good,by rw [hB.edges,hu],by rw [hB.edges]; exact hdj,hone,
    (Nat.cast_le.mpr hB.nbat).trans hm.bins,(Nat.cast_le.mpr (hB.calls.trans h.card_le)).trans hsize,
    fun b hb => (Nat.cast_le.mpr (hB.width b hb)).trans hm.width,?_⟩
  intro x
  apply (Nat.cast_le.mpr ((hB.load x).trans (h.ends_le x))).trans
  by_cases hx : x ∈ X
  · exact hcap x hx
  · have he : adjIn A x Z = ∅ := Finset.filter_eq_empty_iff.mpr fun z hz hep =>
        (hbt x z hep).elim (fun h => hx h.1) (fun h => Finset.disjoint_left.mp hUZ (hX h.2) hz)
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end EG
