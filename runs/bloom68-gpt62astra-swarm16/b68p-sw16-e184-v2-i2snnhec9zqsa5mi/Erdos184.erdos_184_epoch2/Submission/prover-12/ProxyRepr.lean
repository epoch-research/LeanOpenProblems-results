import Submission.ProxyBase

/-! # Lifting arcs and their represented edge sets -/

namespace EGProxy.Model
open SimpleGraph EGCyclePacking
universe u w
variable {V : Type u} {W : Type w} (M : Model V W)

/-- A simple route between the ports, avoiding all sites, closes the arc to a physical cycle. -/
theorem arc_lift [Fintype V] {K : M.Q.Subgraph} (d : M.Arc K)
    (r : M.G.Walk (M.port d.b) (M.port d.a)) (hr : r.IsPath)
    (havoid : ∀ x ∈ r.support, x ∉ Set.range M.site) :
    ∃ L : M.G.Subgraph, Good L ∧ L.edgeSet = M.repr K ∪ {e | e ∈ r.edges} := by
  have ha := M.spoke (M.adj_none_some.mp (K.adj_sub d.ha))
  have hb := M.spoke (M.adj_none_some.mp (K.adj_sub d.hb))
  have hab : M.site d.a ≠ M.site d.b := fun h ↦ d.ne (M.site.injective h)
  have hout (t : W) : M.site t ∉ r.support := fun h ↦ havoid _ h ⟨t, rfl⟩
  let q : M.G.Walk (M.site d.b) (M.site d.a) := .cons hb.symm (r.concat ha)
  have hq : q.IsPath := (hr.concat (hout d.a) ha).cons (by simp [Walk.support_concat, hout, hab.symm])
  have hstart : M.site d.a ∉ d.p.support.tail := by
    have h := d.path.support_nodup
    rw [← d.p.cons_tail_support] at h
    exact (List.nodup_cons.mp h).1
  have hd : d.p.support.tail.Disjoint q.support.tail := by
    apply List.disjoint_left.mpr
    intro x hx hy
    change x ∈ (r.concat ha).support at hy
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact havoid x hy (d.support x (List.mem_of_mem_tail hx))
    · exact hstart hx
  have hlen : 1 < q.length := by simp [q, Walk.length_concat]
  refine ⟨_, cycle_good (d.path.isCycle_append hq hd (Or.inr hlen)), ?_⟩
  rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_append, d.edges]
  dsimp only [q]
  rw [Walk.edgeSet_cons, Walk.edgeSet_concat, Sym2.eq_swap (a := M.site d.b) (b := M.port d.b)]
  ext e
  simp only [Walk.mem_edgeSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  tauto

/-- Disjoint sets of quotient edges represent disjoint sets of physical edges. A spoke is
identified by its site endpoint; its port need not be unique among the ports. -/
theorem phys_disjoint {E F : Set (Sym2 (Option W))} (hE : E ⊆ M.Q.edgeSet)
    (hF : F ⊆ M.Q.edgeSet) (hd : Disjoint E F) : Disjoint (M.phys E) (M.phys F) := by
  have hout {t : W} (h : s(none, some t) ∈ M.Q.edgeSet) : M.port t ∉ Set.range M.site :=
    M.outside (M.adj_none_some.mp (M.Q.mem_edgeSet.mp h))
  have hcross (z : Sym2 W) {t : W} (ht : s(none, some t) ∈ M.Q.edgeSet) :
      Sym2.map M.site z ≠ s(M.port t, M.site t) := by
    intro he
    have hm : M.port t ∈ Sym2.map M.site z := by rw [he]; exact Sym2.mem_mk_left _ _
    obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hm
    exact hout ht ⟨w, hw⟩
  apply Set.disjoint_left.mpr
  rintro e (⟨z, hz, rfl⟩ | ⟨t, ht, rfl⟩) he
  · rcases he with ⟨z', hz', h⟩ | ⟨t, ht, h⟩
    · obtain rfl := Sym2.map.injective M.site.injective h
      exact Set.disjoint_left.mp hd hz hz'
    · exact hcross z (hF ht) h
  · rcases he with ⟨z, hz, h⟩ | ⟨t', ht', h⟩
    · exact hcross z (hE ht) h
    · rcases Sym2.eq_iff.mp h with ⟨_, hsite⟩ | ⟨hswap, _⟩
      · obtain rfl := M.site.injective hsite
        exact Set.disjoint_left.mp hd ht ht'
      · exact hout (hE ht) ⟨t', hswap.symm⟩

/-- Taking physical representatives commutes with arbitrary indexed unions. -/
theorem phys_iUnion {ι : Sort*} (E : ι → Set (Sym2 (Option W))) :
    M.phys (⋃ i, E i) = ⋃ i, M.phys (E i) := by
  ext e
  simp only [phys, Set.mem_union, Set.mem_image, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨z, ⟨i, hz⟩, he⟩ | ⟨t, ⟨i, ht⟩, he⟩)
    · exact ⟨i, Or.inl ⟨z, hz, he⟩⟩
    · exact ⟨i, Or.inr ⟨t, ht, he⟩⟩
  · rintro ⟨i, ⟨z, hz, he⟩ | ⟨t, ht, he⟩⟩
    · exact Or.inl ⟨z, ⟨i, hz⟩, he⟩
    · exact Or.inr ⟨t, ⟨i, ht⟩, he⟩

/-- Every physical representative of a quotient edge is an edge of the physical graph. -/
theorem phys_subset_edges {E : Set (Sym2 (Option W))} (hE : E ⊆ M.Q.edgeSet) :
    M.phys E ⊆ M.G.edgeSet := by
  rintro e (⟨z, hz, rfl⟩ | ⟨t, ht, rfl⟩)
  · induction z using Sym2.ind with
    | h a b => exact M.G.mem_edgeSet.mpr (M.internal (M.adj_some_some.mp (M.Q.mem_edgeSet.mp (hE hz))))
  · exact M.G.mem_edgeSet.mpr (M.spoke (M.adj_none_some.mp (M.Q.mem_edgeSet.mp (hE ht))))

end EGProxy.Model
