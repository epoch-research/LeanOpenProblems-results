import Submission.Radius
import Submission.Certificate
import Submission.Multiscale

/-!
# A divergent forbidden edge-bipartization profile

The inverse of the finite certificate bound supplies a divergent function for
which the hereditary deletion condition forces a five-coloring.
-/

open SimpleGraph Filter

namespace Erdos74Proof

/-- Include the index itself so that the witness bounds are unbounded without
requiring any estimate on their growth. -/
def witnessBound (j : ℕ) : ℕ := certSize (scale j) j + j

private theorem exists_witnessBound (n : ℕ) : ∃ j, n ≤ witnessBound j :=
  ⟨n, by simp [witnessBound]⟩

noncomputable def slowProfile (n : ℕ) : ℕ := Nat.find (exists_witnessBound n)

theorem slowProfile_le {n j : ℕ} (h : n ≤ witnessBound j) : slowProfile n ≤ j :=
  Nat.find_min' (exists_witnessBound n) h

theorem slowProfile_tendsto : Tendsto slowProfile atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  let N := (Finset.range b).sup witnessBound + 1
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra! hlt
  have hmem : slowProfile n ∈ Finset.range b := Finset.mem_range.mpr hlt
  have hsup : witnessBound (slowProfile n) ≤ (Finset.range b).sup witnessBound :=
    Finset.le_sup hmem
  have hspec : n ≤ witnessBound (slowProfile n) := Nat.find_spec (exists_witnessBound n)
  dsimp [N] at hn
  omega

/-- Every finite graph satisfying this one hereditary profile is five-colorable. -/
theorem colorable_of_localBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : LocalBound G slowProfile) : G.Colorable 5 := by
  classical
  apply five_colorable G
  · intro D Z r _hD hlocal
    have hh := neighborhood_delete_bipartite (G.deleteEdges (D : Set (Sym2 V)))
      (∅ : Finset (Sym2 V)) Z r (by simp [endpoints]) (by simpa using hlocal)
    simpa using hh
  · intro j
    apply smallDeletion_of_local G (scale j) j
    intro S hS
    obtain ⟨D, hD, hB⟩ := h S
    refine ⟨D, hD.trans (slowProfile_le ?_), hB⟩
    exact hS.trans (Nat.le_add_right _ _)

end Erdos74Proof
