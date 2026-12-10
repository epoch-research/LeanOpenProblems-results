import Submission.ProxyBase

/-! # Extracting an arc from a 2-regular proxy piece

A covering cycle of the piece, based at the proxy, splits as an initial
proxy edge, an internal site path, and a final proxy edge.
-/

namespace EGProxy
open SimpleGraph
universe u w

open scoped Classical in
/-- A finite connected 2-regular subgraph is the subgraph of one cycle,
which may be based at any specified vertex of the subgraph. -/
theorem exists_covering_cycle {U : Type*} [Fintype U] {G : SimpleGraph U} (K : G.Subgraph)
    (hc : K.coe.Connected) (hr : K.coe.IsRegularOfDegree 2) {v : U} (hv : v ∈ K.verts) :
    ∃ c : G.Walk v v, c.IsCycle ∧ c.toSubgraph = K := by
  classical
  let x : K.verts := ⟨v, hv⟩
  have hdeg (y : K.verts) : (K.coe.neighborSet y).ncard = 2 := by
    rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree, hr]
  have hcycles : K.coe.IsCycles := fun y _ ↦ hdeg y
  have hn : (K.coe.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hdeg]; decide)
  obtain ⟨c, hcy, hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K.coe.connectedComponentMk x) (v := x) rfl hn
  have hall (y : K.verts) : y ∈ c.toSubgraph.verts := by
    rw [hverts]
    exact ConnectedComponent.sound (hc.preconnected y x)
  have htop : c.toSubgraph = ⊤ := by
    apply top_unique
    exact ⟨fun y _ ↦ hall y, fun y z hyz ↦
      (hcy.adj_toSubgraph_iff_of_isCycles hcycles (hall y) z).mpr hyz⟩
  refine ⟨c.map K.hom, hcy.map K.hom_injective, ?_⟩
  change (c.map K.hom).toSubgraph = K
  rw [Walk.toSubgraph_map, htop, K.map_hom_top]

namespace Model
variable {V : Type u} {W : Type w} (M : Model V W)

/-- Put the site graph into the proxy graph without using the proxy. -/
abbrev proxySomeHom : M.J →g M.Q where
  toFun := some
  map_rel' := fun h ↦ h

private lemma unmapWalkAux {x y : Option W} (p : M.Q.Walk x y) (hn : none ∉ p.support) :
    ∀ (a b : W) (hx : x = some a) (hy : y = some b),
      ∃ q : M.J.Walk a b, q.map M.proxySomeHom = p.copy hx hy := by
  induction p with
  | nil =>
    rintro a b rfl h
    cases h
    exact ⟨.nil, rfl⟩
  | @cons x y z h p ih =>
    rintro a b rfl rfl
    cases y with
    | none => exact (hn (.tail _ p.start_mem_support)).elim
    | some t =>
      obtain ⟨q, hq⟩ := ih (fun h' ↦ hn (.tail _ h')) t b rfl rfl
      exact ⟨q.cons (M.adj_some_some.mp h), congrArg (Walk.cons h) hq⟩

/-- A walk avoiding the proxy is already a walk of the site graph. -/
lemma exists_walk_of_avoids_proxy {a b : W} (p : M.Q.Walk (some a) (some b))
    (hn : none ∉ p.support) : ∃ q : M.J.Walk a b, q.map M.proxySomeHom = p :=
  M.unmapWalkAux p hn a b rfl rfl

private abbrev arcSiteHom : M.J →g M.G where
  toFun := M.site
  map_rel' := fun h ↦ M.internal h

/-- Translating the edges of a punctured cycle keeps all the internal edges
and replaces precisely the two proxy edges by spokes. -/
private lemma phys_arc (a b : W) (S : Set (Sym2 W)) :
    M.phys (insert s(none, some a) (insert s(none, some b) (Sym2.map (@some W) '' S))) =
      Sym2.map M.site '' S ∪ {s(M.port a, M.site a), s(M.port b, M.site b)} := by
  have hdiff (e : Sym2 W) (t : W) : Sym2.map (@some W) e ≠ s(none, some t) := by
    induction e using Sym2.ind with
    | h x y => simp
  have hpre : (Sym2.map (@some W)) ⁻¹'
      (insert s(none, some a) (insert s(none, some b) (Sym2.map (@some W) '' S))) = S := by
    ext e
    simp only [Set.mem_preimage, Set.mem_insert_iff, hdiff, false_or]
    exact (Sym2.map.injective (Option.some_injective W)).mem_set_image
  have hspoke (t : W) : s(none, some t) ∉ Sym2.map (@some W) '' S := by
    rintro ⟨e, _, he⟩
    exact hdiff e t he
  have heq (s t : W) : s((none : Option W), some s) = s(none, some t) ↔ s = t := by
    simp
  unfold phys
  rw [hpre]
  apply congrArg (fun T ↦ Sym2.map M.site '' S ∪ T)
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, heq, hspoke, or_false]
  constructor
  · rintro ⟨t, (rfl | rfl), he⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩

private lemma cutCycle {U : Type*} {G : SimpleGraph U} {x : U} {c : G.Walk x x} (hc : c.IsCycle) :
    ∃ (a b : U) (ha : G.Adj x a) (hb : G.Adj b x) (p : G.Walk a b),
      c = .cons ha (p.concat hb) := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons ha p =>
    have hn := Walk.not_nil_of_isCycle_cons hc
    exact ⟨_, _, ha, p.adj_penultimate hn, p.dropLast, by rw [Walk.concat_dropLast]⟩

open scoped Classical in
/-- Punching the proxy out of a connected 2-regular piece gives a single arc. -/
theorem arc_of_regular [Fintype V] [Fintype W] (K : M.Q.Subgraph) (hc : K.coe.Connected)
    (hr : K.coe.IsRegularOfDegree 2) (hv : none ∈ K.verts) : Nonempty (M.Arc K) := by
  classical
  obtain ⟨c, hcy, hK⟩ := exists_covering_cycle K hc hr hv
  obtain ⟨a', b', ha, hb, p, rfl⟩ := cutCycle hcy
  obtain _ | a := a'
  · exact (ha.ne rfl).elim
  obtain _ | b := b'
  · exact (hb.ne rfl).elim
  obtain ⟨hp', hfirst⟩ := (Walk.cons_isCycle_iff _ _).mp hcy
  obtain ⟨hp, havoid⟩ := (Walk.concat_isPath_iff hb).mp hp'
  have hlast : s(none, some b) ∈ (p.concat hb).edgeSet := by
    rw [Walk.edgeSet_concat]
    exact Set.mem_insert_iff.mpr (.inl Sym2.eq_swap)
  have hab : a ≠ b := by rintro rfl; exact hfirst hlast
  obtain ⟨q, hq⟩ := M.exists_walk_of_avoids_proxy p havoid
  have hqpath : q.IsPath := Walk.IsPath.of_map (hq.symm ▸ hp)
  have he : K.edgeSet = insert s(none, some a) (insert s(none, some b)
      (Sym2.map (@some W) '' q.edgeSet)) := by
    rw [← hK, Walk.edgeSet_toSubgraph, Walk.edgeSet_cons, Walk.edgeSet_concat, ← hq,
      Walk.edgeSet_map, Sym2.eq_swap (a := some b) (b := none)]
    rfl
  refine ⟨⟨a, b, ?_, ?_, hab, q.map M.arcSiteHom, hqpath.map M.site.injective, ?_, ?_⟩⟩
  · change s(none, some a) ∈ K.edgeSet
    rw [he]; exact Set.mem_insert _ _
  · change s(none, some b) ∈ K.edgeSet
    rw [he]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · intro x hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hx
    exact ⟨y, hy⟩
  · change M.phys K.edgeSet = (q.map M.arcSiteHom).edgeSet ∪ _
    rw [he, M.phys_arc, Walk.edgeSet_map]
    rfl

end Model
end EGProxy
