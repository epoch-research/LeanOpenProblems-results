import Submission.Support.TreeEmbedding

/-!
# A loose linear upper bound for forest extremal numbers

For any finite forest `F` on `q` vertices, `extremalNumber n F ≤ (q - 2) * n`.
The subtraction is in the natural numbers. In a nonempty `F`-free host there
must be a vertex of degree at most `q - 2`, since otherwise the greedy-copy
lemma would embed `F`. Removing this vertex proves the bound by induction.
This is the elementary loose bound, not the sharp Erdős–Sós bound.
-/

namespace Erdos713

open SimpleGraph
open scoped Classical

/-- Every nonempty finite host avoiding a `q`-vertex forest has a vertex of
degree at most `q - 2`. -/
theorem exists_degree_le_of_free_forest {V W : Type*}
    [Fintype V] [Fintype W] [Nonempty W]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hfree : F.Free H) : ∃ w : W, H.degree w ≤ Fintype.card V - 2 := by
  have hnot : ¬ ∀ w : W, Fintype.card V - 1 ≤ H.degree w :=
    fun hdeg => hfree (forest_isContained_of_card_sub_one_le_degree F hF H hdeg)
  push Not at hnot
  obtain ⟨w, hw⟩ := hnot
  exact ⟨w, by omega⟩

/-- The elementary linear upper bound for every finite forest. No connectedness
assumption is required, and isolated vertices are allowed. -/
theorem forest_extremalNumber_le {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (n : ℕ) :
    extremalNumber n F ≤ (Fintype.card V - 2) * n := by
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro H _ _
    have hbot : H = ⊥ := Subsingleton.elim _ _
    simp [hbot]
  | succ n ih =>
    rw [← Fintype.card_fin (n + 1), extremalNumber_le_iff]
    intro H _ hfree
    obtain ⟨v, hv⟩ := exists_degree_le_of_free_forest F hF H hfree
    have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree v
    rw [Fintype.card_fin, Nat.add_sub_cancel, card_edgeFinset_deleteIncidenceSet] at hdel
    have hdeg_edges := H.degree_le_card_edgeFinset v
    have hle := hdel.trans ih
    have hcount : H.edgeFinset.card ≤ (Fintype.card V - 2) * n + (Fintype.card V - 2) := by
      omega
    simpa only [Fintype.card_fin, Nat.mul_succ] using hcount

/-- Host-graph form of the loose forest upper bound. -/
theorem card_edgeFinset_le_of_free_forest {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hfree : F.Free H) : H.edgeFinset.card ≤ (Fintype.card V - 2) * Fintype.card W :=
  (card_edgeFinset_le_extremalNumber hfree).trans (forest_extremalNumber_le F hF _)

/-- Real-valued form, ready for the connected linear-asymptotic reduction. -/
theorem forest_extremalNumber_le_real {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (n : ℕ) :
    (extremalNumber n F : ℝ) ≤ (Fintype.card V - 2 : ℕ) * (n : ℝ) := by
  exact_mod_cast forest_extremalNumber_le F hF n

end Erdos713
