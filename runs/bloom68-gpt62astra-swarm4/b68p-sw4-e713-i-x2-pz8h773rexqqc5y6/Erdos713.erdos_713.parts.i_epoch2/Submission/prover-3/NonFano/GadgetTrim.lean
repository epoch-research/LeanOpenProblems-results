import Submission.NonFano.GadgetLift
import Submission.NonFano.TwinQuotExcess

/-! # Trimming a gadget-free clone base

Peel a vertex only when its *current* degree is positive and below the
threshold. Deleting its incidence set isolates it on the original vertex type:
the edge loss is its current degree, and the support drops by at least one.
-/

namespace NonFano.Gadget

open SimpleGraph

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Isolate low-degree vertices, spending at most `d` edges per vertex of the
initial support. `n` is any upper bound on the size of that support. -/
private theorem peel (d n : ℕ) (Q : SimpleGraph V) (hn : Nat.card Q.support ≤ n) :
    ∃ R : SimpleGraph V, R ≤ Q ∧ (∀ v, 0 < R.degree v → d ≤ R.degree v) ∧
      Nat.card Q.edgeSet ≤ Nat.card R.edgeSet + d * n := by
  induction n generalizing Q with
  | zero =>
    refine ⟨Q, le_rfl, ?_, by simp⟩
    intro v hv
    have hpos : 0 < Nat.card Q.support :=
      Finite.card_pos_iff.mpr ⟨⟨v, (Q.degree_pos_iff_mem_support v).mp hv⟩⟩
    omega
  | succ n ih =>
    by_cases h : ∀ v, 0 < Q.degree v → d ≤ Q.degree v
    · exact ⟨Q, le_rfl, h, Nat.le_add_right _ _⟩
    push Not at h
    obtain ⟨v, hv, hvd⟩ := h
    have hs := Q.card_support_deleteIncidenceSet ((Q.degree_pos_iff_mem_support v).mp hv)
    simp only [← Nat.card_eq_fintype_card] at hs
    obtain ⟨R, hR, hdeg, he⟩ := ih (Q.deleteIncidenceSet v) (by omega)
    refine ⟨R, hR.trans (Q.deleteIncidenceSet_le v), hdeg, ?_⟩
    have hdel := Q.card_edgeFinset_deleteIncidenceSet v
    simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hdel
    rw [Nat.mul_succ]
    omega

variable [DecidableEq V]

open scoped Classical in
/-- A gadget-free nine-fold clone has a pattern-free spanning subgraph of its
base, at linear edge cost and without any increase in ordered codegree excess. -/
theorem exists_pattern_free_trim (Q : SimpleGraph V) (hfree : graph.Free (clone Q 9)) :
    ∃ Q' : SimpleGraph V, Q' ≤ Q ∧ pattern.Free Q' ∧
      Q.edgeFinset.card ≤ Q'.edgeFinset.card + 555 * Fintype.card V ∧
      TwinQuotient.excess Q' 1 ≤ TwinQuotient.excess Q 1 := by
  obtain ⟨Q', hle, hdeg, he⟩ := peel 555 (Nat.card V) Q (Finite.card_subtype_le (· ∈ Q.support))
  refine ⟨Q', hle, ?_, ?_, TwinQuotient.excess_le_of_copy (.ofLE _ _ hle) 1⟩
  · have hclone : clone Q' 9 ≤ clone Q 9 := fun _ _ h => hle h
    exact fun h => hfree ((contained_clone_of_pattern Q' hdeg h).trans (.of_le hclone))
  · simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using he

open scoped Classical in
/-- The same trimming estimate with edge counts and vertex count cast to `ℝ`. -/
theorem exists_pattern_free_trim_real (Q : SimpleGraph V) (hfree : graph.Free (clone Q 9)) :
    ∃ Q' : SimpleGraph V, Q' ≤ Q ∧ pattern.Free Q' ∧
      (Q.edgeFinset.card : ℝ) ≤ (Q'.edgeFinset.card : ℝ) + 555 * (Fintype.card V : ℝ) ∧
      TwinQuotient.excess Q' 1 ≤ TwinQuotient.excess Q 1 := by
  obtain ⟨Q', hle, hf, he, hx⟩ := exists_pattern_free_trim Q hfree
  exact ⟨Q', hle, hf, by exact_mod_cast he, hx⟩

end NonFano.Gadget
