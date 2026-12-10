import Submission.FrameBasic

namespace TreeFrames548

open SimpleGraph

/-- An outside vertex cannot have two distinct neighbors in a connected part of a tree. -/
private theorem parent_unique {V : Type*} {T : SimpleGraph V} (ht : T.IsTree)
    {t : Set V} (hc : (T.induce t).Connected) {v p i : V} (hv : v ∉ t)
    (hp : p ∈ t) (hi : i ∈ t) (hvp : T.Adj v p) (hvi : T.Adj v i) : i = p := by
  obtain ⟨path, hpath⟩ := hc.exists_isPath ⟨p, hp⟩ ⟨i, hi⟩
  let e : T.induce t ↪g T := Embedding.induce t
  let q : T.Walk p i := path.map e.toHom
  have hq : q.IsPath := hpath.map e.injective
  have hvq : v ∉ q.support := by
    change v ∉ (path.map e.toHom).support
    rw [Walk.support_map]
    intro h
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
    exact hv a.2
  have hfull : (Walk.cons hvp q).IsPath := hq.cons hvq
  exact (ht.isAcyclic.eq_snd_of_adj_start hfull hvi
    (Walk.cons hvp q).end_mem_support).trans (Walk.snd_cons ..)

/-- Continue a chain by crossing the boundary of `t` along a walk inside `s`. -/
private theorem grow_chain {V : Type*} [DecidableEq V] {T : SimpleGraph V} (ht : T.IsTree)
    {s : Finset V} (hs : (T.induce (↑s : Set V)).Connected) {u w : V} (huw : T.Adj u w)
    (t : Finset V) (hts : t ⊆ s) (hu : u ∈ t) (hw : w ∈ t)
    (hc : (T.induce (↑t : Set V)).Connected) (c : Chain T {u, w} t) : Chain T {u, w} s := by
  by_cases heq : t = s
  · exact heq ▸ c
  have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨hts, heq⟩
  obtain ⟨x, hxs, hxt⟩ := Finset.exists_of_ssubset hlt
  obtain ⟨walk⟩ := hs ⟨u, hts hu⟩ ⟨x, hxs⟩
  obtain ⟨⟨⟨p, v⟩, hpv⟩, -, hpt, hvt⟩ :=
    walk.exists_boundary_dart (Subtype.val ⁻¹' (↑t : Set V)) hu hxt
  change (p : V) ∈ t at hpt
  change (v : V) ∉ t at hvt
  change T.Adj (p : V) (v : V) at hpv
  -- The fixed edge witnesses nontriviality, so the parent already has a neighbor in `t`.
  let : Nontrivial (↑t : Set V) :=
    ⟨⟨⟨u, hu⟩, ⟨w, hw⟩, fun h ↦ huw.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨i, hpi⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨p, hpt⟩
  have a : Attach T t v p := ⟨hvt, hpt, hpv.symm,
    fun j hj hvj ↦ parent_unique ht hc hvt hpt hj hpv.symm hvj, ⟨i, i.2, hpi⟩, hc⟩
  have hc' : (T.induce (↑(insert (v : V) t) : Set V)).Connected := by
    rw [Finset.coe_insert, ← Set.singleton_union]
    exact connected_induce_union .of_subsingleton hc.preconnected (Set.mem_singleton _) hpt hpv.symm
  exact grow_chain ht hs huw (insert (v : V) t) (Finset.insert_subset v.2 hts)
    (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hw) hc' (c.step a)
termination_by s.card - t.card
decreasing_by
  have := Finset.card_lt_card hlt
  rw [Finset.card_insert_of_notMem hvt]
  omega

/-- A finite connected induced subtree can be grown from any one of its edges. -/
theorem chain_from_edge {V : Type*} [Finite V] [DecidableEq V] {T : SimpleGraph V}
    (ht : T.IsTree) {s : Finset V} (hs : (T.induce (↑s : Set V)).Connected)
    {u w : V} (hu : u ∈ s) (hw : w ∈ s) (huw : T.Adj u w) : Chain T {u, w} s := by
  refine grow_chain ht hs huw {u, w} ?_ (by simp) (by simp) ?_ .refl
  · exact Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hw)
  · rw [Finset.coe_pair]
    exact induce_pair_connected_of_adj huw

end TreeFrames548
