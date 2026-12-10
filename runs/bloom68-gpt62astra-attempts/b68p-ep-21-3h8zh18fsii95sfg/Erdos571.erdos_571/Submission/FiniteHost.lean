import Submission.FiniteHostField
import Submission.FiniteHostCount
import Submission.FiniteHostScale

/-! Finite incidence hosts for the polynomial extremal lower bound. -/
namespace TurEx
open SimpleGraph

namespace FiniteHost

/-- Pad an embedded finite graph by isolated vertices. Choose the new vertices
in the *ambient* graph so even occurrences with isolated pattern vertices would
lift injectively to the ambient graph. -/
theorem pad {P : Pat} {W V : Type} [Fintype W] [Infinite V] (G : SimpleGraph W)
    [DecidableRel G.Adj] {H : SimpleGraph V} (avoid : ¬ P.Occ H) (e : W ↪ V)
    (he : ∀ ⦃u v⦄, G.Adj u v → H.Adj (e u) (e v)) {n : ℕ} (hn : Fintype.card W ≤ n) :
    ∃ G' : SimpleGraph (Fin n), ∃ _ : DecidableRel G'.Adj,
      ¬ P.Occ G' ∧ G'.edgeFinset.card = G.edgeFinset.card := by
  classical
  obtain ⟨s,hs,hsn⟩ := Infinite.exists_superset_card_eq (Finset.univ.map e) n (by simpa using hn)
  let into : W ↪ s := ⟨fun w ↦ ⟨e w, hs (Finset.mem_map.mpr ⟨w, Finset.mem_univ _, rfl⟩)⟩,
    fun _ _ h ↦ e.injective (congrArg Subtype.val h)⟩
  let eqv := Finset.equivFinOfCardEq hsn
  let inc := into.trans eqv.toEmbedding
  let back : Fin n ↪ V := eqv.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hback (w : W) : back (inc w) = e w := by
    change (eqv.symm (eqv (into w))).val = e w
    rw [eqv.symm_apply_apply]
    rfl
  refine ⟨G.map inc, inferInstance, avoids_of_maps_adj avoid back ?_, card_edgeFinset_map inc G⟩
  intro u v huv
  obtain ⟨x,y,h,rfl,rfl⟩ := (map_adj inc G u v).mp huv
  simpa only [hback] using (he h : H.Adj (e x) (e y))

end FiniteHost

/-- Polynomial avoidance gives the ordinary lower bound on every sufficiently
large vertex set, not just along the sequence of finite-field orders. -/
theorem poly_lower (T : Seed) (t : ℕ) (ha : 0 < T.a) (hab : T.a ≤ T.b)
    (f : Polys Over2 T.b T.a) (hf : ¬ (T.power t).Occ (incGraph f)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      ¬ (T.power t).Occ G ∧ c * (n : ℝ) ^ (2 - (T.a : ℝ) / T.b) ≤ G.edgeFinset.card := by
  classical
  obtain ⟨Q,hQ,models⟩ := FiniteHost.field_models f
  obtain ⟨c,hc,N,scales⟩ := FiniteHost.scales ha hab hQ
  refine ⟨c,hc,N,fun n hn ↦ ?_⟩
  obtain ⟨m,hm,hv,he⟩ := scales n hn
  obtain ⟨L,_,_,j,g,hcard,hg⟩ := models m hm
  have : NeZero T.b := ⟨(ha.trans_le hab).ne'⟩
  have hfit : Fintype.card (IncV L T.b T.a) ≤ n := by
    rw [FiniteHost.card_verts hab, hcard]; exact hv
  let emb : IncV L T.b T.a ↪ IncV Over2 T.b T.a := FiniteHost.vertexEmbedding ⟨j, j.injective⟩
  obtain ⟨G,decG,havoid,hedges⟩ :=
    FiniteHost.pad (incGraph g) hf emb (fun ⦃_ _⦄ h ↦ FiniteHost.maps_adj j hg h) hfit
  refine ⟨G,decG,havoid,?_⟩
  rw [hedges, FiniteHost.card_edges, hcard]
  exact he

end TurEx
