import Submission.GlobalWeights
import Submission.Fits

/-!
# Graph reductions used by the global induction

Cycle-edge deletion releases the weights of all distinct vertices of the
cycle. Vertex deletion uses the induced complement, with no new vertex
credits. For the local step we also lift a deletion from a neighborhood
containing all neighbors of the vertices being deleted.
-/

open SimpleGraph Finset

namespace EG184.Global

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open Classical in
/-- Deleting the edges of a cycle decreases the potential by at least its
weight. Using `toFinset` counts the common start/end vertex only once. -/
lemma cycle_releases {v : V} {p : G.Walk v v} (hp : p.IsCycle) (ε : ℝ) :
    potential ε (G \ p.toSubgraph.spanningCoe) + (∑ x ∈ p.support.toFinset, weight ε (G.degree x)) ≤
      potential ε G := by
  classical
  let K := p.toSubgraph.spanningCoe
  let H := G \ K
  let _ : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  let T := p.support.toFinset
  have hle : H ≤ G := sdiff_le
  have hdrop (x : V) (hx : x ∈ T) : H.degree x < G.degree x := by
    have htwo := hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hx)
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (p.toSubgraph.neighborSet x).ncard ≠ 0)
    have hKG := p.toSubgraph.spanningCoe_le
    have hsub : H.neighborFinset x ⊆ G.neighborFinset x := fun z hz =>
      (G.mem_neighborFinset x z).mpr (hle ((H.mem_neighborFinset x z).mp hz))
    apply card_lt_card ((ssubset_iff_of_subset hsub).mpr ?_)
    exact ⟨y, (G.mem_neighborFinset x y).mpr (hKG hy), fun h => ((H.mem_neighborFinset x y).mp h).2 hy⟩
  change potential ε H + (∑ x ∈ T, weight ε (G.degree x)) ≤ potential ε G
  have ht : ∑ x ∈ T, weight ε (G.degree x) = ∑ x, if x ∈ T then weight ε (G.degree x) else 0 := by
    rw [← sum_filter]; simp
  rw [ht, potential, potential, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · exact credit_step ε (hdrop x hx)
  · simpa using credit_mono ε (degree_le_of_le (v := x) hle)

open Classical in
/-- In an induced graph only the remaining vertices require credit, and none
of their degrees have increased. -/
lemma potential_induce_le (G : SimpleGraph V) (ε : ℝ) (X : Finset V) :
    potential ε (G.induce (X : Set V)) ≤ ∑ x ∈ X, credit ε (G.degree x) := by
  rw [sum_subtype X (p := fun x => x ∈ X) (fun _ => Iff.rfl)]
  exact sum_le_sum fun x _ => credit_mono ε ((Copy.induce G (X : Set V)).degree_le x)

open Classical in
/-- The incident edges of one vertex can be paid for at its degree. -/
lemma fits_touch_singleton (G : SimpleGraph V) (v : V) : Fits (touch G {v}) (G.degree v) := by
  classical
  have h : (touch G {v}).edgeFinset = G.incidenceFinset v := by
    ext e
    induction e using Sym2.ind with | h x y =>
      rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_incidenceFinset, mk'_mem_incidenceSet_iff]
      simp [touch, eq_comm]
  simpa only [h, card_incidenceFinset_eq_degree] using fits_singles (touch G {v})

open Classical in
/-- Glue the incident edges back to the graph on the complementary vertex set. -/
lemma fits_glue_vertices {t : Finset V} {b c : ℝ} (h₁ : Fits (touch G t) b)
    (h₂ : Fits (G.induce (↑(tᶜ) : Set V)) c) : Fits G (b + c) := by
  classical
  let H := G \ touch G t
  have hs : H.support ⊆ (↑(tᶜ) : Set V) := by
    rintro x ⟨y, ha⟩
    exact mem_compl.mpr fun hx => ha.2 ⟨ha.1, Or.inl hx⟩
  have heq : H.induce (↑(tᶜ) : Set V) = G.induce (↑(tᶜ) : Set V) := by
    ext x y
    exact ⟨And.left, fun h => ⟨h, fun ht => ht.2.elim (mem_compl.mp x.prop) (mem_compl.mp y.prop)⟩⟩
  have hH : Fits H c := fits_of_induce hs (heq.symm ▸ h₂)
  have hle : touch G t ≤ G := fun _ _ h => h.1
  exact sup_sdiff_cancel_right hle ▸ fits_sup disjoint_sdiff_self_right h₁ hH

/-- Lift a local `touch` decomposition when every neighbor of a selected
vertex is already in the induced ambient set. -/
lemma fits_lift_touch {X : Finset V} (t : Finset X) {b : ℝ}
    (hn : ∀ x ∈ t, G.neighborSet x.val ⊆ (X : Set V)) (hf : Fits (touch (G.induce (X : Set V)) t) b) :
    Fits (touch G (t.map (Function.Embedding.subtype _))) b := by
  classical
  let f : X ↪ V := Function.Embedding.subtype _
  let T := t.map f
  have hs : (touch G T).support ⊆ (X : Set V) := by
    rintro x ⟨y, ha, hx | hy⟩
    · obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact u.prop
    · obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hn v hv ha.symm
  have hmem (x : X) : x.val ∈ T ↔ x ∈ t := mem_map' _
  have heq : (touch G T).induce (X : Set V) = touch (G.induce (X : Set V)) t := by
    ext x y
    change (G.Adj x.val y.val ∧ (x.val ∈ T ∨ y.val ∈ T)) ↔ (G.Adj x.val y.val ∧ (x ∈ t ∨ y ∈ t))
    rw [hmem, hmem]
  exact fits_of_induce hs (heq.symm ▸ hf)

end EG184.Global
