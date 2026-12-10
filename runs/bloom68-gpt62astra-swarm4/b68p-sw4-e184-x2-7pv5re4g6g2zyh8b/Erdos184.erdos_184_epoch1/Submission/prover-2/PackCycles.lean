import Submission.PeelDefs

/-! # Packing cycles closed by routed copy chains

For each interior path, concatenate the local links and physical jumps of its chain.
Loop erasure leaves a detour using only the edges allocated to that chain. Its only
vertices in the sample are its terminals, and it uses no edge internal to the sample.
Thus it closes the entire interior path to a cycle, including when there are no jumps.
-/

namespace Erdos184Aux

open Finset SimpleGraph

namespace PackConstruction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {bad : Finset (Sym2 V)} {P : InteriorPaths G A bad}
    {t : ℕ} {C : Fin t → Finset V} {F : Fin t → Fin t → Finset (Sym2 V)}

private abbrev jump (B : CopyChains P C F) (i : Fin P.k) (j : Fin (B.n i)) : Sym2 V :=
  s(B.exitV i j.castSucc, B.entry i j.succ)

variable {B : CopyChains P C F} (R : Routed B)

/-- The complete set of edges allocated to one detour, before loop erasure. -/
private def routeEdges (i : Fin P.k) : Set (Sym2 V) :=
  {e | (∃ j, e ∈ (R.link i j).edgeSet) ∨ ∃ j, e = jump B i j}

private theorem jump_outside (i : Fin P.k) (j : Fin (B.n i)) :
    B.exitV i j.castSucc ∉ A ∧ B.entry i j.succ ∉ A := by
  simpa only [mk_mem_sym2_iff, mem_compl] using (mem_inter.mp (B.copy_mem i j)).2

/-- Both endpoints of every jump lie off the sample. Thus only an initial entry
or a final exit can account for a sampled terminal of a link. -/
private theorem link_sampled_terminals (i : Fin P.k) (j : Fin (B.n i + 1)) :
    (B.entry i j ∈ A → B.entry i j = P.src i) ∧
    (B.exitV i j ∈ A → B.exitV i j = P.dst i) := by
  constructor
  · cases j using Fin.cases with
    | zero => exact fun _ ↦ B.first i
    | succ j => exact fun h ↦ ((jump_outside i j).2 h).elim
  · cases j using Fin.lastCases with
    | last => exact fun _ ↦ B.last i
    | cast j => exact fun h ↦ ((jump_outside i j).1 h).elim

private theorem link_ends {i : Fin P.k} {j : Fin (B.n i + 1)} {v : V}
    (hv : v ∈ (R.link i j).support) (ha : v ∈ A) :
    v = B.entry i j ∨ v = B.exitV i j := by
  rcases R.outside i j v hv with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (h ha).elim

private theorem sampled_vertex_of_route_edge {i : Fin P.k} {e : Sym2 V} {v : V}
    (he : e ∈ routeEdges R i) (hv : v ∈ e) (ha : v ∈ A) : v = P.src i ∨ v = P.dst i := by
  rcases he with ⟨j, hj⟩ | ⟨j, rfl⟩
  · rcases link_ends R (Walk.mem_support_of_mem_edges hj hv) ha with rfl | rfl
    · exact Or.inl ((link_sampled_terminals i j).1 ha)
    · exact Or.inr ((link_sampled_terminals i j).2 ha)
  · exact (mem_compl.mp (mem_sym2_iff.mp (mem_inter.mp (B.copy_mem i j)).2 v hv) ha).elim

/-- Even if both terminals of the *same* link are sampled, the router has
excluded their direct edge. -/
private theorem route_avoids_inside (i : Fin P.k) :
    Disjoint (routeEdges R i) (A.sym2 : Set (Sym2 V)) := by
  apply Set.disjoint_left.mpr
  intro e he ha
  rcases he with ⟨j, hj⟩ | ⟨j, rfl⟩
  · induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp ha
      have hne := ((R.link i j).adj_of_mem_edges hj).ne
      have h₁ := link_ends R ((R.link i j).fst_mem_support_of_mem_edges hj) hx
      have h₂ := link_ends R ((R.link i j).snd_mem_support_of_mem_edges hj) hy
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact hne rfl
      · exact R.indirect i j hj
      · exact R.indirect i j (Sym2.eq_swap ▸ hj)
      · exact hne rfl
  · exact (jump_outside i j).1 (mk_mem_sym2_iff.mp ha).1

/-- Build a walk through the visited slots in order, then erase loops. The edge
containment survives the erasure and supplies the support constraint as well. -/
private theorem detour (i : Fin P.k) :
    ∃ d : G.Walk (P.src i) (P.dst i), d.IsPath ∧ d.edgeSet ⊆ routeEdges R i ∧
      ∀ v ∈ d.support, v ∈ A → v = P.src i ∨ v = P.dst i := by
  have walkTo (j : Fin (B.n i + 1)) :
      ∃ w : G.Walk (B.entry i 0) (B.exitV i j), w.edgeSet ⊆ routeEdges R i := by
    induction j using Fin.induction with
    | zero => exact ⟨R.link i 0, fun _ he ↦ Or.inl ⟨0, he⟩⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨(w.concat (B.copy_adj i j)).append (R.link i j.succ), ?_⟩
      rw [Walk.edgeSet_append, Walk.edgeSet_concat]
      exact Set.union_subset (Set.insert_subset (Or.inr ⟨j, rfl⟩) hw)
        (fun _ he ↦ Or.inl ⟨j.succ, he⟩)
  obtain ⟨w, hw⟩ := walkTo (Fin.last _)
  let u := w.copy (B.first i) (B.last i)
  have hu : u.edgeSet ⊆ routeEdges R i := by simpa only [u, Walk.edgeSet_copy] using hw
  have hd : u.toPath.val.edgeSet ⊆ routeEdges R i := fun _ he ↦ hu (u.edges_toPath_subset_edges he)
  refine ⟨u.toPath.val, u.toPath.property, hd, ?_⟩
  intro v hv ha
  rcases Walk.mem_support_iff_exists_mem_edges.mp hv with h | ⟨e, he, hve⟩
  · exact Or.inr h
  · exact sampled_vertex_of_route_edge R (hd he) hve ha

/-- A jump crosses two distinct parts, whereas a link is contained in one part. -/
private theorem jump_not_link (hc : Pairwise fun c c' ↦ Disjoint (C c) (C c'))
    (i : Fin P.k) (j : Fin (B.n i)) (k : Fin P.k) (l : Fin (B.n k + 1)) :
    jump B i j ∉ (R.link k l).edgeSet := by
  have unique_part {a b : Fin t} {x : V} (ha : x ∈ C a) (hb : x ∈ C b) : a = b := by
    by_contra h
    exact disjoint_left.mp (hc h) ha hb
  intro he
  have h₁ := unique_part (B.inPart i j.castSucc).2
    (R.supp k l _ ((R.link k l).fst_mem_support_of_mem_edges he))
  have h₂ := unique_part (B.inPart i j.succ).1
    (R.supp k l _ ((R.link k l).snd_mem_support_of_mem_edges he))
  exact (Nat.lt_succ_self j.val).ne (congrArg Fin.val (B.cluster_inj i (h₁.trans h₂.symm)))

private theorem routes_disjoint (hc : Pairwise fun c c' ↦ Disjoint (C c) (C c')) :
    Pairwise fun i k ↦ Disjoint (routeEdges R i) (routeEdges R k) := by
  intro i k hik
  apply Set.disjoint_left.mpr
  intro e hi hk
  rcases hi with ⟨j, hj⟩ | ⟨j, rfl⟩
  · rcases hk with ⟨l, hl⟩ | ⟨l, rfl⟩
    · have hn : (⟨i, j⟩ : Σ i, Fin (B.n i + 1)) ≠ ⟨k, l⟩ := fun h ↦ hik (congrArg Sigma.fst h)
      exact Set.disjoint_left.mp (R.disjoint hn) hj hl
    · exact jump_not_link R hc k l i j hj
  · rcases hk with ⟨l, hl⟩ | ⟨l, he⟩
    · exact jump_not_link R hc i j k l hl
    · have h : (⟨i, j⟩ : Σ i, Fin (B.n i)) = ⟨k, l⟩ := B.copy_inj he
      exact hik (congrArg Sigma.fst h)

private theorem path_route_disjoint (i k : Fin P.k) :
    Disjoint (P.path i).edgeSet (routeEdges R k) := by
  apply (route_avoids_inside R k).symm.mono_left
  exact fun _ he ↦ mem_sym2_iff.mpr fun v hv ↦ P.supp i v (Walk.mem_support_of_mem_edges he hv)

omit [Fintype V] [DecidableEq V] in
private theorem start_not_in_tail {u v : V} {w : G.Walk u v} (hp : w.IsPath) :
    u ∉ w.support.tail := by
  have h := hp.support_nodup
  rw [← w.cons_tail_support, List.nodup_cons] at h
  exact h.1

/-- Keep the whole original path and close it with the reversed simple detour.
The two support tails share no vertex: their common vertices could only be the
terminals, and each tail omits its own start. -/
private theorem cycle_part (i : Fin P.k) :
    ∃ H : G.Subgraph, Allowed H ∧ (P.path i).edgeSet ⊆ H.edgeSet ∧
      H.edgeSet ⊆ (P.path i).edgeSet ∪ routeEdges R i := by
  obtain ⟨d, hd, he, hv⟩ := detour R i
  let p := P.path i
  let r := d.reverse
  have hp : p.IsPath := P.simple i
  have hr : r.IsPath := d.isPath_reverse_iff.mpr hd
  have hre : r.edgeSet ⊆ routeEdges R i := by simpa only [r, Walk.edgeSet_reverse] using he
  have hed : Disjoint p.edgeSet r.edgeSet := (path_route_disjoint R i i).mono_right hre
  have htail : p.support.tail.Disjoint r.support.tail := by
    apply List.disjoint_left.mpr
    intro x hxp hxr
    have hx := List.mem_of_mem_tail hxr
    have hxd : x ∈ d.support := by simpa only [r, Walk.support_reverse, List.mem_reverse] using hx
    rcases hv x hxd (P.supp i x (List.mem_of_mem_tail hxp)) with rfl | rfl
    · exact start_not_in_tail hp hxp
    · exact start_not_in_tail hr hxr
  have hcycle : (p.append r).IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_append, Walk.tail_support_append, List.nodup_append']
    refine ⟨⟨hp.isTrail, hr.isTrail, ?_⟩, ?_, hp.support_nodup.tail, hr.support_nodup.tail, htail⟩
    · exact List.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp hed h₁ h₂
    · exact fun h ↦ P.ne i (Walk.nil_append_iff.mp (Walk.eq_nil_iff_nil.mp h)).1.eq
  refine ⟨(p.append r).toSubgraph, allowed_walk _ hcycle, ?_⟩
  rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_append]
  exact ⟨Set.subset_union_left, Set.union_subset_union_right _ hre⟩

include R in
private theorem cycle_parts (hc : Pairwise fun c c' ↦ Disjoint (C c) (C c'))
    (hb : (bad : Set (Sym2 V)) ⊆ A.sym2) :
    ∃ H : Fin P.k → G.Subgraph, (∀ i, Allowed (H i)) ∧
      (Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧
      (∀ i, (P.path i).edgeSet ⊆ (H i).edgeSet) ∧
      ∀ i, Disjoint (H i).edgeSet (bad : Set (Sym2 V)) := by
  choose H ha hsub hsup using cycle_part R
  refine ⟨H, ha, ?_, hsub, ?_⟩
  · intro i j hij
    apply Disjoint.mono (hsup i) (hsup j)
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    exact ⟨⟨P.disjoint hij, (path_route_disjoint R j i).symm⟩,
      path_route_disjoint R i j, routes_disjoint R hc hij⟩
  · intro i
    apply Disjoint.mono_left (hsup i)
    exact Set.disjoint_union_left.mpr ⟨P.avoid i, (route_avoids_inside R i).mono_right hb⟩

omit [Fintype V] in
private theorem small_edge [DecidableRel G.Adj] {q : ℕ} {e : Sym2 V}
    (he : e ∈ coarseSmallEdges G q C F A) : e ∈ G.edgeSet ∧ e ∈ A.sym2 := by
  obtain ⟨c, _, h⟩ := mem_biUnion.mp he
  obtain ⟨hcut, ha⟩ := mem_inter.mp h
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hcut
  exact ⟨(G.mk_mem_interedges_iff.mp hxy).2.2, ha⟩

end PackConstruction

open PackConstruction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S U : Finset V} {q : ℕ}

/-- Close every interior path to a cycle and add the small edges individually.
The parts cover all edges inside `D.A`; edges outside the sample need not be
covered. No scale bound on `q` is needed once `D`, the chains and the links are given. -/
theorem pack_cycles (D : Ready G S U q) (hSU : S ⊆ U)
    (P : InteriorPaths G D.A (coarseSmallEdges G q D.C D.F D.A))
    (B : CopyChains P D.C D.F) (R : Routed B) :
    ∃ Dparts : Finset G.Subgraph, (∀ H ∈ Dparts, Allowed H) ∧
      Set.PairwiseDisjoint (Dparts : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
      (∀ e ∈ G.edgeSet, e ∈ D.A.sym2 → ∃ H ∈ Dparts, e ∈ H.edgeSet) ∧
      Dparts.card ≤ 5 * U.card := by
  classical
  let bad := coarseSmallEdges G q D.C D.F D.A
  have hb (e : ↥bad) : e.val ∈ G.edgeSet ∧ e.val ∈ D.A.sym2 := small_edge e.property
  obtain ⟨H, ha, hd, hsub, hav⟩ := cycle_parts R D.part_disj (fun _ he ↦ (small_edge he).2)
  choose Q hQ hQa using fun e : ↥bad ↦ exists_single (G := G) ⟨e.val, (hb e).1⟩
  let L : Fin P.k ⊕ ↥bad → G.Subgraph := Sum.elim H Q
  have cross (i : Fin P.k) (e : ↥bad) : Disjoint (H i).edgeSet (Q e).edgeSet := by
    rw [hQ, Set.disjoint_singleton_right]
    exact fun h ↦ Set.disjoint_left.mp (hav i) h e.property
  have pd : Pairwise fun i j ↦ Disjoint (L i).edgeSet (L j).edgeSet := by
    rintro (i | e) (j | f) hij
    · exact hd (fun h ↦ hij (congrArg Sum.inl h))
    · exact cross i f
    · exact (cross j e).symm
    · change Disjoint (Q e).edgeSet (Q f).edgeSet
      simp only [hQ, Set.disjoint_singleton_right, Set.mem_singleton_iff]
      exact fun h ↦ hij (congrArg Sum.inr (Subtype.ext h.symm))
  refine ⟨univ.image L, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨i | e, _, rfl⟩ := mem_image.mp hK
    · exact ha i
    · exact hQa e
  · intro K hK K' hK' hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hK
    obtain ⟨j, _, rfl⟩ := mem_image.mp hK'
    exact pd (fun h ↦ hne (congrArg L h))
  · intro e he hin
    by_cases h : e ∈ bad
    · let f : ↥bad := ⟨e, h⟩
      refine ⟨Q f, mem_image.mpr ⟨Sum.inr f, mem_univ _, rfl⟩, ?_⟩
      rw [hQ]; rfl
    · obtain ⟨i, hi⟩ := P.covers e he hin h
      exact ⟨H i, mem_image.mpr ⟨Sum.inl i, mem_univ _, rfl⟩, hsub i hi⟩
  · calc
      _ ≤ Fintype.card (Fin P.k ⊕ ↥bad) := card_image_le.trans_eq card_univ
      _ = P.k + bad.card := by simp
      _ ≤ 5 * U.card := by
        have hk := P.card_le
        have hA := card_le_card (D.subset_S.trans hSU)
        have hbad : bad.card ≤ U.card := (D.caps.small D.avoid).trans D.caps.small_budget
        omega

end Erdos184Aux
