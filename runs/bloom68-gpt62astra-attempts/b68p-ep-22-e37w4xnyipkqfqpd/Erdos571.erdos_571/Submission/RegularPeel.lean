import Submission.RegularBase

/-! Delete vertices below a real degree threshold; charge each deletion its degree. -/
namespace E571.Regular
open SimpleGraph

private lemma delete_vertex_count {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (w : W) :
    edges (G.induce ({w} : Set W)ᶜ) + G.degree w = edges G := by
  rw [edges_eq, G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet,
    edges_eq, Nat.sub_add_cancel (G.degree_le_card_edgeFinset w)]

private lemma delete_vertex_size {W : Type} [Fintype W] (w : W) [Fintype (({w} : Set W)ᶜ : Set W)] :
    Fintype.card (({w} : Set W)ᶜ : Set W) + 1 = Fintype.card W := by
  classical
  have : Nonempty W := ⟨w⟩
  rw [Fintype.card_compl_set]
  simp [Nat.sub_add_cancel (Fintype.card_pos (α := W))]

/-- A copy of a graph of minimum degree at least `r`, losing at most `r` times the
initial vertex count in edges. The conclusion also applies to empty graphs. -/
theorem peel (r : ℝ) (hr : 0 ≤ r) (W : Type) [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] : ∃ (U : Type) (_ : Fintype U) (A : SimpleGraph U)
      (_ : DecidableRel A.Adj), Nonempty (Copy A G) ∧ (∀ u, r ≤ (A.degree u : ℝ)) ∧
      (edges G : ℝ) ≤ edges A + r * (Fintype.card W : ℝ) := by
  classical
  by_cases h : ∀ w, r ≤ (G.degree w : ℝ)
  · exact ⟨W, inferInstance, G, inferInstance, ⟨Copy.id G⟩, h, le_add_of_nonneg_right (by positivity)⟩
  · push Not at h
    obtain ⟨w, hw⟩ := h
    let s := ({w} : Set W)ᶜ
    have hn : Fintype.card s + 1 = Fintype.card W := delete_vertex_size w
    have he : edges (G.induce s) + G.degree w = edges G := delete_vertex_count G w
    obtain ⟨U, hU, A, hA, ⟨f⟩, hdeg, hmass⟩ := peel r hr s (G.induce s)
    refine ⟨U, hU, A, hA, ⟨(Copy.induce G s).comp f⟩, hdeg, ?_⟩
    have hn' : (Fintype.card s : ℝ) + 1 = Fintype.card W := by exact_mod_cast hn
    have he' : (edges (G.induce s) : ℝ) + G.degree w = edges G := by exact_mod_cast he
    rw [← hn', mul_add, mul_one]
    linarith
termination_by Fintype.card W
decreasing_by
  classical
  exact Nat.lt_of_succ_le (delete_vertex_size w).le

end E571.Regular
