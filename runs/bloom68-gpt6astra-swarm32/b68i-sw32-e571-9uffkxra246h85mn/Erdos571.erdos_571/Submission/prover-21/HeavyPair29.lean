import Submission.GoodPaths24

/-! A common endpoint-packing interface for local heavy-path forcing. -/

namespace Erdos571.HeavyPair29

open Finset PathPacking24 GoodPaths24

variable {V : Type*} [DecidableEq V]

/-- At least `M` simple paths with fixed endpoints and disjoint interiors.
Unlike an admissibility threshold, this predicate carries no recursive data. -/
def PackedPair (G : SimpleGraph V) (j M : ℕ) (a b : V) : Prop :=
  ∃ P : Finset (Fin (j + 1) → V),
    (∀ p ∈ P, IsPathSeq G p ∧ p 0 = a ∧ p (Fin.last j) = b) ∧
    (P : Set (Fin (j + 1) → V)).PairwiseDisjoint interior ∧ M ≤ P.card

lemma PackedPair.mono {G : SimpleGraph V} {j M N : ℕ} {a b : V}
    (h : PackedPair G j M a b) (hNM : N ≤ M) : PackedPair G j N a b := by
  obtain ⟨P, hP, hdis, hcard⟩ := h
  exact ⟨P, hP, hdis, hNM.trans hcard⟩

lemma PackedPair.ne {G : SimpleGraph V} {j M : ℕ} {a b : V}
    (h : PackedPair G j M a b) (hj : 0 < j) (hM : 0 < M) : a ≠ b := by
  obtain ⟨P, hP, hdis, hcard⟩ := h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (hM.trans_le hcard)
  obtain ⟨hpath, hstart, hend⟩ := hP p hp
  intro hab
  have hi := hpath.1 (hstart.trans (hab.trans hend.symm))
  have := congrArg Fin.val hi
  simp only [Fin.val_zero, Fin.val_last] at this
  omega

lemma packedPair_of_bad_admissible [Fintype V]
    (G : SimpleGraph V) (f : ℕ → ℕ) {j M B : ℕ} (hj : 2 ≤ j)
    {p : Fin (j + 1) → V}
    (hp : p ∈ admissibleSequences G f j) (hbad : p ∉ goodSequences G f j)
    (hprod : ∀ i : Fin (j + 1), i ∈ internalIndices j → f i.val * f (j - i.val) ≤ B)
    (hthreshold : (j - 1) * (M - 1) * ((j - 1) * B) ≤ f j) :
    PackedPair G j M (p 0) (p (Fin.last j)) := by
  obtain ⟨P, hP, hdis, hcard⟩ :=
    bad_admissible_many_internally_disjoint G f hj hp hbad hprod hthreshold
  refine ⟨P, ?_, hdis, hcard⟩
  intro q hq
  obtain ⟨ha, hstart, hend⟩ := mem_between.mp (hP hq)
  exact ⟨admissible_isPathSeq ha, hstart, hend⟩

end Erdos571.HeavyPair29
