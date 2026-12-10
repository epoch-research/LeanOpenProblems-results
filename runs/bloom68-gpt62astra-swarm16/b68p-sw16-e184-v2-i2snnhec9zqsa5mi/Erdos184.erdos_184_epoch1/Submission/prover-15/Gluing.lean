import Submission.Reduction

/-! Closing a path (or a pair of paths) via internally disjoint connector paths,
then retiring a target vertex set by treating unmatched cross edges bipartitely. -/

open SimpleGraph
namespace Erdos184.Gluing
variable {V : Type*} {G : SimpleGraph V} {a b c d : V}

private lemma not_start_tail {p : G.Walk a b} (hp : p.IsPath) : a ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

private lemma append_simple {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ x ∈ p.support, x ∈ q.support → x = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx hx'
  exact not_start_tail hq ((hd x hx (List.mem_of_mem_tail hx')) ▸ hx')

/-- Cycle closure from path and connector, meeting only at the endpoints. -/
theorem join_one {A : Set V} (p : G.Walk a b) (r : G.Walk b a) (hp : p.IsPath) (hr : r.IsPath)
    (hpa : ∀ x ∈ p.support, x ∈ A) (hra : ∀ x ∈ r.support, x ∈ A → x = b ∨ x = a)
    (hne : a ≠ b) (he : Disjoint p.edgeSet r.edgeSet) : (p.append r).IsCycle := by
  apply hp.isCycle_append hr
  · intro x hx hx'
    rcases hra x (List.mem_of_mem_tail hx') (hpa x (List.mem_of_mem_tail hx)) with rfl|rfl
    · exact not_start_tail hr hx'
    · exact not_start_tail hp hx
  · by_contra! h
    have hh : p.length = 1 := by have := p.not_nil_iff_lt_length.mp (hp.nil_iff_eq.not.mpr hne); omega
    have hh' : r.length = 1 := by have := r.not_nil_iff_lt_length.mp (hr.nil_iff_eq.not.mpr hne.symm); omega
    have hh1 : p = (Walk.adj_of_length_eq_one hh).toWalk :=
      Walk.eq_of_length_le_one (le_of_eq hh) (by simp)
    have hh2 : r = (Walk.adj_of_length_eq_one hh').toWalk :=
      Walk.eq_of_length_le_one (le_of_eq hh') (by simp)
    apply (Set.disjoint_left.mp he (show s(a,b) ∈ p.edgeSet from ?_) (show s(a,b) ∈ r.edgeSet from ?_))
    · rw [hh1]; simp
    · rw [hh2, Sym2.eq_swap]; simp

/-- Join two vertex-disjoint paths on `A` by two disjoint connector paths traversing the
complement. The paths on `A` can be arbitrarily long. -/
theorem join_two {A : Set V} (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk b d) (s : G.Walk c a)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath) (hs : s.IsPath)
    (hpA : ∀ x ∈ p.support, x ∈ A) (hqA : ∀ x ∈ q.support, x ∈ A)
    (hrA : ∀ x ∈ r.support, x ∈ A → x = b ∨ x = d)
    (hsA : ∀ x ∈ s.support, x ∈ A → x = c ∨ x = a)
    (hpq : p.support.Disjoint q.support) (hrs : r.support.Disjoint s.support) :
    (((p.append r).append q.reverse).append s).IsCycle := by
  have hbd : b ≠ d := fun h ↦ hpq p.end_mem_support (h ▸ q.end_mem_support)
  have hab : a ≠ b := fun h ↦ hrs r.start_mem_support (h ▸ s.end_mem_support)
  have hpr : (p.append r).IsPath := by
    apply append_simple hp hr
    intro x hxp hxr
    rcases hrA x hxr (hpA x hxp) with h|rfl
    · exact h
    · exact (hpq hxp q.end_mem_support).elim
  have hprq : ((p.append r).append q.reverse).IsPath := by
    apply append_simple hpr hq.reverse
    intro x hxp hxq
    rw [Walk.mem_support_append_iff] at hxp
    simp only [Walk.support_reverse, List.mem_reverse] at hxq
    rcases hxp with hxp|hxr
    · exact (hpq hxp hxq).elim
    · rcases hrA x hxr (hqA x hxq) with rfl|h
      · exact (hpq p.end_mem_support hxq).elim
      · exact h
  apply hprq.isCycle_append hs
  · intro x hx hx'
    have hxs := List.mem_of_mem_tail hx'
    have hxp := List.mem_of_mem_tail hx
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hxp
    have hxA : x ∈ A := by
      rcases hxp with (hp'|hr')|hq'
      · exact hpA _ hp'
      · exact (hrs hr' hxs).elim
      · exact hqA _ hq'
    rcases hsA x hxs hxA with rfl|rfl
    · exact not_start_tail hs hx'
    · exact not_start_tail hprq hx
  · left
    have := p.not_nil_iff_lt_length.mp (hp.nil_iff_eq.not.mpr hab)
    have := r.not_nil_iff_lt_length.mp (hr.nil_iff_eq.not.mpr hbd)
    simp only [Walk.length_append]; omega

open Reduction

/-- A union of edge-disjoint simple cycles costs at most its number of summands. -/
theorem good_cycles [Fintype V] {I : Type*} [Fintype I] {base : I → V}
    (C : ∀ i, G.Walk (base i) (base i)) (hc : ∀ i, (C i).IsCycle)
    (hd : Pairwise (fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet)) :
    Good (⨆ i, (C i).toSubgraph.spanningCoe) (Fintype.card I) := by
  classical
  let H := ⨆ i, (C i).toSubgraph.spanningCoe
  let X (i : I) : H.Subgraph := {
    verts := (C i).toSubgraph.verts
    Adj := (C i).toSubgraph.Adj
    adj_sub := fun h ↦ iSup_adj.mpr ⟨i,h⟩
    edge_vert := (C i).toSubgraph.edge_vert
    symm := (C i).toSubgraph.symm }
  have hx (i : I) : (X i).edgeSet = (C i).edgeSet := (C i).edgeSet_toSubgraph
  let D := Finset.univ.image X
  refine ⟨D, ?_, ⟨?_,?_⟩, ?_⟩
  · intro Y hY
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hY
    left
    change (C i).toSubgraph.coe.Connected ∧ _
    refine ⟨(C i).toSubgraph_connected, ?_⟩
    intro v
    rw [Subgraph.coe_degree, ← Subgraph.finset_card_neighborSet_eq_degree, Set.toFinset_card,
      Set.fintypeCard_eq_ncard]
    exact (hc i).ncard_neighborSet_toSubgraph_eq_two ((C i).mem_verts_toSubgraph.mp v.prop)
  · apply Set.pairwiseDisjoint_iff.mpr
    intro Y hY Z hZ h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hZ
    rcases h with ⟨e,he,hf⟩
    by_cases hij : i = j
    · exact congrArg X hij
    · rw [hx] at he hf
      exact (Set.disjoint_left.mp (hd hij) he hf).elim
  · ext e
    change e ∈ (⋃ Y ∈ D, Y.edgeSet) ↔ e ∈ H.edgeSet
    simp only [Set.mem_iUnion, H, SimpleGraph.edgeSet_iSup, Subgraph.edgeSet_spanningCoe,
      Walk.edgeSet_toSubgraph]
    constructor
    · rintro ⟨Y,hY,he⟩
      rcases Finset.mem_image.mp hY with ⟨i,_,rfl⟩
      exact ⟨i,hx i ▸ he⟩
    · rintro ⟨i,he⟩
      exact ⟨X i,Finset.mem_image_of_mem X (Finset.mem_univ _),(hx i).symm ▸ he⟩
  · exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)

/-- Retire every edge incident to `A`, using a cheap graph `K` plus exceptional edges on `A`
and a bipartite graph across the cut. Extra edges on the complement may also be retired. -/
theorem retire [Fintype V] {K : SimpleGraph V} {A : Set V} {E : Finset (Sym2 V)} {k b : ℕ}
    (hK : K ≤ G) (gK : Good K k)
    (hcov : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → s(u,v) ∈ E ∨ K.Adj u v)
    (hbip : ∀ B : SimpleGraph V, B.IsBipartite → Good B b) :
    ∃ H ≤ G, Good H (k + E.card + b) ∧ ∀ u ∈ A, ∀ v, G.Adj u v → H.Adj u v := by
  classical
  let F := G \ K
  let Inner := F.between A A
  let Cross := F.between A Aᶜ
  have hI : Inner ≤ F := between_le
  have hX : Cross ≤ F := between_le
  have hIK : Disjoint K Inner := (disjoint_sdiff_self_right (x := K) (y := G)).mono_right hI
  have hXK : Disjoint K Cross := (disjoint_sdiff_self_right (x := K) (y := G)).mono_right hX
  have hXI : Disjoint Inner Cross := by
    apply SimpleGraph.disjoint_left.mpr
    intro x y h h'
    simp only [Inner, Cross, between_adj, or_self, Set.mem_compl_iff] at h h'
    grind
  have hE : Inner.edgeFinset ⊆ E := by
    rintro e he
    induction e using Sym2.ind with | _ u v =>
      have h : Inner.Adj u v := mem_edgeFinset.mp he
      simp only [Inner, F, between_adj, sdiff_adj, or_self] at h
      exact (hcov _ h.2.1 _ h.2.2 h.1.1).resolve_right h.1.2
  have hInner : Good Inner E.card := by
    obtain ⟨D,h₁,h₂,h₃⟩ := singleton_pieces Inner
    exact ⟨D, h₁,h₂,h₃.trans (Finset.card_le_card hE)⟩
  have hCross : Good Cross b := hbip _ (between_isBipartite disjoint_compl_right)
  refine ⟨(K ⊔ Inner) ⊔ Cross, sup_le (sup_le hK (hI.trans sdiff_le)) (hX.trans sdiff_le),
    combine (disjoint_sup_left.mpr ⟨hXK,hXI⟩) (combine hIK gK hInner) hCross, ?_⟩
  intro u hu v huv
  by_cases h : K.Adj u v
  · exact Or.inl (Or.inl h)
  by_cases hv : v ∈ A
  · exact Or.inl (Or.inr ⟨⟨huv,h⟩, Or.inl ⟨hu,hv⟩⟩)
  · exact Or.inr ⟨⟨huv,h⟩, Or.inl ⟨hu,hv⟩⟩

/-- Specialize `retire` to edge-disjoint routed cycles. -/
theorem retire_with_cycles [Fintype V] {A : Set V} {E : Finset (Sym2 V)} {b : ℕ}
    {I : Type*} [Fintype I] {base : I → V} (C : ∀ i, G.Walk (base i) (base i))
    (hc : ∀ i, (C i).IsCycle) (hd : Pairwise (fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet))
    (hcov : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → s(u,v) ∈ E ∨ ∃ i, s(u,v) ∈ (C i).edgeSet)
    (hbip : ∀ B : SimpleGraph V, B.IsBipartite → Good B b) :
    ∃ H ≤ G, Good H (Fintype.card I + E.card + b) ∧ ∀ u ∈ A, ∀ v, G.Adj u v → H.Adj u v := by
  apply retire (iSup_le (fun i ↦ (C i).toSubgraph.spanningCoe_le)) (good_cycles C hc hd) _ hbip
  intro u hu v hv huv
  refine (hcov _ hu _ hv huv).imp id ?_
  rintro ⟨i,hi⟩
  apply iSup_adj.mpr
  refine ⟨i, ?_⟩
  change s(u,v) ∈ (C i).toSubgraph.edgeSet
  rwa [Walk.edgeSet_toSubgraph]

end Erdos184.Gluing