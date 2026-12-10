import Submission.FlagComplexMoments
import Submission.FlagTrim

/-! # The ordered square-count interface for flag escape

The two pruning arguments use the same cutoff, both orders of a high pair,
all eight orders of a low/low square, and directed edge mass. In particular,
passing from the extraction bounds to trimming does not change the constant.
-/

namespace FlagEscape
open Filter SimpleGraph

/-- The finite-extraction and trimming estimates use the same units. -/
theorem counts_iff_trim {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℝ) :
    FlagComplex.Counts (Fintype.card V) G c ↔ FlagTrim.Counts G c :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.heavy, h.squares⟩⟩

/-- Specialize an all-graph extraction estimate on `Fin n` to the trimming API. -/
theorem fin_counts_of_complex {k : ℕ} {c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (FlagGraph713.H k).Free G → FlagComplex.Counts n G c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (FlagGraph713.H k).Free G → FlagTrim.Counts G c := by
  filter_upwards [h] with n hn G hfree
  exact (counts_iff_trim G c).1 (by simpa only [Fintype.card_fin] using hn G hfree)

/-- Recompute the bounds in each free spanning subgraph at the original order.
The low/low square count itself need not be monotone. -/
theorem hereditary_of_counts (k : ℕ) (c : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (FlagGraph713.H k).Free G → FlagTrim.Counts G c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (FlagGraph713.H k).Free G → ∀ B ≤ G, FlagTrim.Counts B c := by
  filter_upwards [h] with n hn G hf B hBG
  exact hn B fun hc => hf (hc.trans_le hBG)

/-- Sequence/filter form accepted directly by `FlagInverse.of_counts_edges`. -/
theorem hereditary_along {ι : Type*} {l : Filter ι} {k : ℕ} {c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (FlagGraph713.H k).Free G → FlagTrim.Counts G c)
    (n : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n l atTop) (hf : ∀ᶠ i in l, (FlagGraph713.H k).Free (G i)) :
    ∀ᶠ i in l, ∀ B ≤ G i, FlagTrim.Counts B c := by
  filter_upwards [hn.eventually (hereditary_of_counts k c h), hf] with i hi hi'
  exact hi (G i) hi'

end FlagEscape
