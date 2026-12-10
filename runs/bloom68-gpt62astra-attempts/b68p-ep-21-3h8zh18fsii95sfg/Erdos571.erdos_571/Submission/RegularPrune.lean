import Submission.RegularCount

/-! Pruning a graph of large average degree without introducing isolates. -/
namespace TurEx.Regular
open Finset SimpleGraph
open scoped Classical

/-- Maximize `2e(t) - a*|t|` inside `s`. The maximum is positive, so it
is attained on a nonempty set, and erasing a vertex cannot improve it. -/
lemma prune {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj] (s : Finset W) {a : ℝ}
    (hs : a * s.card < mass G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t, a ≤ 2*(degIn G t v : ℝ) := by
  classical
  let score (t : Finset W) := mass G t t - a*t.card
  obtain ⟨t, ht, hmax⟩ := s.powerset.exists_max_image score s.powerset_nonempty
  have hts : t ⊆ s := mem_powerset.mp ht
  have hpos : 0 < score t := lt_of_lt_of_le (sub_pos.mpr hs) (hmax s (mem_powerset.mpr Subset.rfl))
  have hne : t.Nonempty := by
    by_contra! h
    simp [score, h] at hpos
  refine ⟨t, hts, hne, fun v hv ↦ ?_⟩
  have hdel := mass_delete G (singleton_subset_iff.mpr hv)
  rw [sdiff_singleton_eq_erase, mass_singleton] at hdel
  have hm := hmax (t.erase v) (mem_powerset.mpr ((erase_subset ..).trans hts))
  have hc : ((t.erase v).card : ℝ) + 1 = t.card := by exact_mod_cast card_erase_add_one hv
  dsimp only [score] at hm
  rw [← hc] at hm
  linarith only [hdel, hm]

end TurEx.Regular
