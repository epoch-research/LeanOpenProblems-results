import Submission.CycleSchedule
import Submission.Hereditary

/-! A divergent local deletion bound which forces three-colorability. -/

namespace Erdos74Proof

open Filter SimpleGraph

/-- A slowly growing inverse, with the identity term ensuring the search is nonempty. -/
noncomputable def slowFunction (B : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.find (show ∃ r, n ≤ max (B r) r from ⟨n, le_max_right _ _⟩)

lemma slowFunction_spec (B : ℕ → ℕ) (n : ℕ) :
    n ≤ max (B (slowFunction B n)) (slowFunction B n) := by
  unfold slowFunction
  exact Nat.find_spec (show ∃ r, n ≤ max (B r) r from ⟨n, le_max_right _ _⟩)

lemma slowFunction_le (B : ℕ → ℕ) {n r : ℕ} (h : n ≤ B r) :
    slowFunction B n ≤ r :=
  Nat.find_le (h.trans (le_max_left _ _))

lemma slowFunction_tendsto (B : ℕ → ℕ) : Tendsto (slowFunction B) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  let N := (Finset.range b).sup (fun r => max (B r) r)
  refine ⟨N + 1, ?_⟩
  intro n hn
  by_contra! hlt
  have hmem : slowFunction B n ∈ Finset.range b := Finset.mem_range.mpr hlt
  have hsup : max (B (slowFunction B n)) (slowFunction B n) ≤ N :=
    Finset.le_sup (f := fun r => max (B r) r) hmem
  have hs := slowFunction_spec B n
  omega

/-- The size of a certificate for failure of the `r`th required transversal. -/
def requiredBound (r : ℕ) : ℕ := shortWalkBound (scheduleSize (r + 1)) r

noncomputable def counterexampleFunction : ℕ → ℕ := slowFunction requiredBound

theorem counterexampleFunction_tendsto : Tendsto counterexampleFunction atTop atTop :=
  slowFunction_tendsto requiredBound

universe u

/-- The particular divergent bound already forces three-colorability on finite graphs. -/
theorem finite_colorable_of_localBound {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : LocalBound G counterexampleFunction) : G.Colorable 3 := by
  apply cycleColorable_two_colorable3
  apply finite_cycleColorable_of_transversals G
  intro r
  apply shortWalk_transversal G (scheduleSize (r + 1)) r
  intro A hA hsize
  obtain ⟨E, hE, hb, hc⟩ := h A hA
  refine ⟨E, hE, hb, hc.trans ?_⟩
  exact slowFunction_le requiredBound hsize

/-- Compactness extends the finite conclusion to arbitrary vertex types. -/
theorem colorable_of_localBound {V : Type u} {G : SimpleGraph V}
    (h : LocalBound G counterexampleFunction) : G.Colorable 3 := by
  apply colorable_of_finite_subgraphs
  intro A hA
  let := hA.fintype
  exact finite_colorable_of_localBound (h.subgraph A)

end Erdos74Proof
