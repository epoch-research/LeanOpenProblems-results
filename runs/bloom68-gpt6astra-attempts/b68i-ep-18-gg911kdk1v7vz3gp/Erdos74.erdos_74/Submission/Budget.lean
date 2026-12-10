import Submission.Covers
import Submission.Layers

/-!
# A divergent edge-deletion budget forcing four-colorability

The thresholds combine bounded cover extraction with the expanding-layer
coloring theorem. Their inverse tends to infinity, but is slow enough that
local bipartizations produce the global covers required by that theorem.
-/

open Filter SimpleGraph

namespace SlowBipartization

/-- Size sufficient to extract the cover for the `i`th layer scale. -/
def threshold (i : ℕ) : ℕ := coverBound (layerScale i) (i + 1)

private theorem exists_threshold (n : ℕ) : ∃ i, n ≤ i + threshold i :=
  ⟨n, Nat.le_add_right _ _⟩

/-- A slowly increasing budget, defined without reference to any graph. -/
noncomputable def budget (n : ℕ) : ℕ := Nat.find (exists_threshold n)

theorem budget_le {n i : ℕ} (h : n ≤ threshold i) : budget n ≤ i := by
  apply Nat.find_min'
  omega

theorem budget_tendsto : Tendsto budget atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  let M := ∑ i ∈ Finset.range (k + 1), (i + threshold i)
  refine ⟨M + 1, fun n hn => ?_⟩
  by_contra h
  have hmem : budget n ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hbound : budget n + threshold (budget n) ≤ M :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (i + threshold i)) hmem
  have hspec : n ≤ budget n + threshold (budget n) := Nat.find_spec (exists_threshold n)
  omega

/-- Every graph obeying this local edge-deletion budget is four-colorable. -/
theorem colorable_of_local_deletions {V : Type*} (G : SimpleGraph V)
    (hlocal : ∀ U : Finset V, ∃ E : Finset (Sym2 V),
      E.card ≤ budget U.card ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (U : Set V)).IsBipartite) :
    G.Colorable 4 := by
  classical
  have hcover (i : ℕ) : ∃ E : Finset (Sym2 V), E.card ≤ i + 1 ∧
      SmallBipartite (G.deleteEdges (E : Set (Sym2 V))) (layerScale i) := by
    apply exists_smallBipartite_cover G (layerScale i) (i + 1)
    intro U hU
    obtain ⟨E, hE, hb⟩ := hlocal U
    exact ⟨E, hE.trans ((budget_le (show U.card ≤ threshold i from hU)).trans
      (Nat.le_succ i)), hb⟩
  choose C hC hsmall using hcover
  exact colorable_four_of_small_bipartite_deletions G C hC hsmall

end SlowBipartization
