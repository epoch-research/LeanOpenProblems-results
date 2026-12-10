import Submission.HeavyPair29
import Submission.HeavyPathFamily30

/-!
# Symmetry and interior avoidance for the canonical packed-pair predicate

These adapters use `HeavyPair29.PackedPair` without introducing another packing
predicate. Reversal preserves the packing size, and fewer than `M` forbidden
vertices leave one path whose interior avoids them. Its endpoints may belong
to the forbidden set.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos571.HeavyPair29

variable {V : Type*} [DecidableEq V]

/-- Reversing every path exchanges the endpoints of a packed pair without
changing its size or its pairwise-disjoint interiors. -/
theorem PackedPair.symm {G : SimpleGraph V} {j M : ℕ} {a b : V}
    (h : PackedPair G j M a b) : PackedPair G j M b a := by
  obtain ⟨P, hP, hdisj, hcard⟩ := h
  obtain ⟨Q, hQcard, hQstart, hQend, hQadj, hQinj, hQdisj, _⟩ :=
    HeavyPathFamily30.exists_reversed_path_family G P a b
      (fun p hp => (hP p hp).2.1)
      (fun p hp => (hP p hp).2.2)
      (fun p hp => (hP p hp).1.2)
      (fun p hp => (hP p hp).1.1)
      (fun p hp q hq hpq => hdisj hp hq hpq)
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨⟨hQinj q hq, hQadj q hq⟩, hQstart q hq, hQend q hq⟩
  · intro p hp q hq hpq
    exact hQdisj p hp q hq hpq
  · exact hQcard.symm ▸ hcard

/-- The canonical packed-pair relation is symmetric in its endpoints. -/
theorem symmetric_packedPair (G : SimpleGraph V) (j M : ℕ) :
    Std.Symm (PackedPair G j M) := ⟨fun _ _ h => h.symm⟩

/-- A packed pair contains a simple adjacent path whose interior avoids any
set of fewer than `M` vertices. Neither endpoint is required to avoid `S`. -/
theorem PackedPair.exists_path_avoiding {G : SimpleGraph V} {j M : ℕ} {a b : V}
    (h : PackedPair G j M a b) (S : Finset V) (hcard : S.card < M) :
    ∃ p : Fin (j + 1) → V,
      GoodPaths24.IsPathSeq G p ∧ p 0 = a ∧ p (Fin.last j) = b ∧
      Disjoint (PathPacking24.interior p) S := by
  obtain ⟨P, hP, hdisj, hPcard⟩ := h
  obtain ⟨p, hp, havoid⟩ :=
    HeavyPathFamily30.exists_interior_avoiding P S
      (fun p hp q hq hpq => hdisj hp hq hpq) (hcard.trans_le hPcard)
  exact ⟨p, (hP p hp).1, (hP p hp).2.1, (hP p hp).2.2, havoid⟩

end Erdos571.HeavyPair29
