import Submission.ProxyBase

/-! # Proxy pieces that are ready without a router -/

namespace EGProxy.Model
open SimpleGraph EGCyclePacking
universe u w
variable {V : Type u} {W : Type w} (M : Model V W)

/-- Edges entirely between survivors are represented just by relabelling their sites. -/
private lemma phys_some_image (S : Set (Sym2 W)) :
    M.phys (Sym2.map (@some W) '' S) = Sym2.map M.site '' S := by
  have hspoke (t : W) : s(none, some t) ∉ Sym2.map (@some W) '' S := by
    rintro ⟨e, _, he⟩
    cases e using Sym2.ind with | _ a b => simp at he
  ext e
  simp [phys, Set.preimage_image_eq S (Sym2.map.injective (Option.some_injective W)), hspoke]

private lemma phys_single_spoke (t : W) :
    M.phys {s(none, some t)} = {s(M.port t, M.site t)} := by
  have hpre : Sym2.map (@some W) ⁻¹' {s(none, some t)} = ∅ := by
    ext e
    cases e using Sym2.ind with | _ a b => simp
  ext e
  simp [phys, hpre]

open scoped Classical in
/-- A single quotient edge represents one physical edge, even if incident to the proxy. -/
lemma blueprint_of_single [Fintype V] [Fintype W] (K : M.Q.Subgraph)
    (hs : K.coe.edgeFinset.card = 1) : Nonempty (M.Blueprint K) := by
  classical
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp ((card_edges_eq K).symm.trans hs)
  have hq : e ∈ M.Q.edgeSet := K.edgeSet_subset (he ▸ Set.mem_singleton _)
  have hex : ∃ x y, M.G.Adj x y ∧ M.repr K = {s(x, y)} := by
    rw [repr, he]
    cases e using Sym2.ind with | _ a b =>
      have h := M.Q.mem_edgeSet.mp hq
      cases a with
      | none =>
        cases b with
        | none => exact (h.ne rfl).elim
        | some b => exact ⟨_, _, M.spoke h, M.phys_single_spoke b⟩
      | some a =>
        cases b with
        | none =>
          rw [Sym2.eq_swap (a := some a) (b := none)]
          exact ⟨_, _, M.spoke h, M.phys_single_spoke a⟩
        | some b => exact ⟨_, _, M.internal h, by simpa using M.phys_some_image {s(a, b)}⟩
  obtain ⟨x, y, hxy, hedges⟩ := hex
  refine ⟨.done (M.G.subgraphOfAdj hxy) (Or.inr ?_) ?_⟩
  · simp [card_edges_eq]
  · rw [edgeSet_subgraphOfAdj, hedges]

/-- A piece avoiding the proxy is copied isomorphically onto its physical sites. -/
lemma blueprint_of_avoids [Fintype V] [Fintype W] (K : M.Q.Subgraph)
    (hv : none ∉ K.verts) (hk : Good K) : Nonempty (M.Blueprint K) := by
  classical
  let un (x : K.verts) : W :=
    x.val.get (Option.isSome_iff_ne_none.mpr fun h ↦ hv (h ▸ x.property))
  have hsome (x : K.verts) : some (un x) = x.val := Option.some_get _
  let f : K.coe.Copy M.G := {
    toHom := ⟨M.site ∘ un, by
      intro x y hxy
      apply M.internal
      apply M.adj_some_some.mp
      rw [hsome, hsome]
      exact K.adj_sub hxy⟩
    injective' := by
      intro x y hxy
      apply Subtype.ext
      exact (hsome x).symm.trans ((congrArg some (M.site.injective hxy)).trans (hsome y)) }
  refine ⟨.done f.toSubgraph ?_ ?_⟩
  · let i := f.isoToSubgraph
    rcases hk with ⟨hc, hr⟩ | hs
    · refine Or.inl ⟨i.connected_iff.mp hc, ?_⟩
      intro y
      obtain ⟨x, rfl⟩ := i.surjective y
      rw [i.degree_eq]
      convert! hr x
    · exact Or.inr (i.card_edgeFinset_eq.symm.trans hs)
  · have he : K.edgeSet = Sym2.map (@some W) '' (Sym2.map un '' K.coe.edgeSet) := by
      have hcoe : (@some W) ∘ un = Subtype.val := funext hsome
      rw [← Set.image_comp, ← Sym2.map_comp, hcoe, K.image_coe_edgeSet_coe]
    rw [repr, he, M.phys_some_image, Subgraph.edgeSet_map, Subgraph.edgeSet_top,
      ← Set.image_comp, ← Sym2.map_comp]
    rfl

end EGProxy.Model
