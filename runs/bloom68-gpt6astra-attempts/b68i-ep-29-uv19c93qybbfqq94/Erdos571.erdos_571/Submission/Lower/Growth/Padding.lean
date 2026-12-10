import Mathlib

/-!
# Safe isolated-vertex padding

Adding isolated vertices preserves `H`-freeness precisely under the hypothesis
used here: every vertex of `H` has a neighbor. In particular, this applies to
the connected nontrivial rooted powers. No unrestricted monotonicity claim is
made for forbidden graphs with isolated vertices.
-/

noncomputable section

namespace Submission.Lower.Growth

open SimpleGraph

/-- A copy of a graph with no isolated vertices cannot use a padded vertex. -/
theorem free_map_of_no_isolated {A V W : Type*} {H : SimpleGraph A} {G : SimpleGraph V}
    (hH : ∀ v, ∃ u, H.Adj v u) (hG : H.Free G) (e : V ↪ W) :
    H.Free (G.map e) := by
  classical
  rintro ⟨f⟩
  have hpre (v : A) : ∃ x : V, e x = f v := by
    obtain ⟨u, hu⟩ := hH v
    obtain ⟨x, y, _, hx, _⟩ := (map_adj e G (f v) (f u)).mp (f.toHom.map_rel hu)
    exact ⟨x, hx⟩
  choose g hg using hpre
  apply hG
  refine ⟨{
    toHom := {
      toFun := g
      map_rel' := ?_ }
    injective' := ?_ }⟩
  · intro v w hvw
    apply (map_adj_apply (f := e)).mp
    rw [hg, hg]
    exact f.toHom.map_rel hvw
  · intro v w h
    change g v = g w at h
    apply f.injective
    change f v = f w
    rw [← hg, ← hg, h]

/-- A finite `H`-free graph can be padded to any larger order without losing
edges, when `H` has no isolated vertices. -/
theorem card_edges_le_extremal_of_le {A V : Type*} {H : SimpleGraph A}
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {n : ℕ}
    (hH : ∀ v, ∃ u, H.Adj v u) (hG : H.Free G) (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have hf := free_map_of_no_isolated hH hG e
  have he := card_edgeFinset_le_extremalNumber hf
  simpa only [card_edgeFinset_map, Fintype.card_fin] using he

/-- Monotonicity in the order, with the necessary restriction on the forbidden
graph made explicit. -/
theorem extremalNumber_mono_of_no_isolated {A : Type*} {H : SimpleGraph A}
    (hH : ∀ v, ∃ u, H.Adj v u) : Monotone (fun n => extremalNumber n H) := by
  intro m n hmn
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG
  exact card_edges_le_extremal_of_le hH hG (by simpa using hmn)

end Submission.Lower.Growth
