import Submission.Core

/-! Elementary edge counts and functoriality for color-respecting copies. -/
namespace E571.Regular
open Finset SimpleGraph

lemma edges_eq {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    edges G = G.edgeFinset.card := by
  classical
  unfold Shape.edges
  congr 1
  ext e
  simp

lemma degree_sum {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∑ w, G.degree w = 2 * edges G := by rw [edges_eq, G.sum_degrees_eq_twice_card_edges]

lemma edges_le_sq {W : Type} [Fintype W] (G : SimpleGraph W) :
    edges G ≤ Fintype.card W * Fintype.card W := by
  classical
  have h : ∑ w, G.degree w ≤ Fintype.card W * Fintype.card W := by
    simpa using sum_le_sum fun w (_ : w ∈ univ) => (G.degree_lt_card_verts w).le
  rw [degree_sum] at h
  omega

/-- Restrict the host coloring along an injective graph homomorphism. -/
theorem fits_of_copy {H : Shape} {U W : Type} {A : SimpleGraph U} {G : SimpleGraph W}
    (f : Copy A G) {c : W → Bool} (h : H.Fits A (c ∘ f)) : H.Fits G c := by
  obtain ⟨g,s,hg,hc,he⟩ := h
  exact ⟨f ∘ g,s,f.injective.comp hg,hc,fun e => f.toHom.map_rel (he e)⟩

end E571.Regular
