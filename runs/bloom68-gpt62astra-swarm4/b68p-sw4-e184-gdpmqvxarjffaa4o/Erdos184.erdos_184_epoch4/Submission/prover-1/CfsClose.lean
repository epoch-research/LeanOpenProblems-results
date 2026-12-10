import Submission.CfsLocalAPI

/-!
# Closing a bounded-load path family through a routable pool

We use `FewPaths` on the complement of the pool. When routing an additional pair,
only earlier connector edges are forbidden. At any vertex outside the pool, the number
of such edges incident there is at most the number of earlier requests ending there.
Each completed request yields one simple cycle, and together the cycles cover every
edge with both endpoints outside the pool.
-/

namespace EGApprox
open SimpleGraph Finset Erdos184
universe u
variable {V : Type u}

open scoped Classical in
private theorem incident_le_endpoint {G : SimpleGraph V} {x y z : V} {U : Finset V}
    (q : G.Walk x y) (hq : q.IsPath)
    (hint : ∀ w ∈ q.support, w ≠ x → w ≠ y → w ∈ U) (hz : z ∉ U) :
    (q.edges.toFinset.filter (fun e ↦ z ∈ e)).card ≤ if x = z ∨ y = z then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨a, ha⟩ : ∃ a : V, ∀ w, s(z,w) ∈ q.edges → w = a := by
      rcases h with hx | hy
      · subst z
        exact ⟨q.snd, fun _ he ↦ hq.eq_snd_of_mem_edges he⟩
      · subst z
        exact ⟨q.penultimate, fun _ he ↦ hq.eq_penultimate_of_mem_edges he⟩
    have hs : q.edges.toFinset.filter (fun e ↦ z ∈ e) ⊆ {s(z,a)} := by
      intro e he
      obtain ⟨he, w, rfl⟩ := mem_filter.mp he
      rw [ha w (List.mem_toFinset.mp he)]
      exact mem_singleton_self _
    simpa only [card_singleton] using card_le_card hs
  · rw [Nat.le_zero, card_filter_eq_zero_iff]
    intro e he hze
    exact hz (hint z (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he) hze)
      (fun hzx ↦ h (Or.inl hzx.symm)) (fun hzy ↦ h (Or.inr hzy.symm)))

open scoped Classical in
private theorem used_incident_le {ι : Type*} {G : SimpleGraph V} {x y : ι → V}
    {U : Finset V} (I : Finset ι) (q : (i : ι) → G.Walk (x i) (y i))
    (hp : ∀ i ∈ I, (q i).IsPath)
    (hint : ∀ i ∈ I, ∀ w ∈ (q i).support, w ≠ x i → w ≠ y i → w ∈ U)
    (z : V) (hz : z ∉ U) :
    ((I.biUnion (fun i ↦ (q i).edges.toFinset)).filter (fun e ↦ z ∈ e)).card ≤
      (I.filter (fun i ↦ x i = z ∨ y i = z)).card := by
  classical
  rw [filter_biUnion]
  calc
    _ ≤ ∑ i ∈ I, ((q i).edges.toFinset.filter (fun e ↦ z ∈ e)).card := card_biUnion_le
    _ ≤ ∑ i ∈ I, if x i = z ∨ y i = z then 1 else 0 :=
      sum_le_sum fun i hi ↦ incident_le_endpoint (q i) (hp i hi) (hint i hi) hz
    _ = _ := by simp

private theorem connector_budget {m k : ℕ} (hk : 1000 ≤ k) (hm : m ≤ k^100) :
    m * (2 + k^10) ≤ 8*k^110 := by
  have hp : 0 < k^10 := pow_pos (by omega) _
  calc
    _ ≤ k^100 * (8*k^10) := Nat.mul_le_mul hm (by omega)
    _ = _ := by rw [show 110 = 100 + 10 by decide, pow_add]; ac_rfl

open scoped Classical in
private theorem route_clients [Fintype V] {G : SimpleGraph V} {U : Finset V} {m k : ℕ}
    (hk : 1000 ≤ k) (hm : m ≤ k^100) (p : Fin m → ClientPath G)
    (hends : ∀ i, (p i).x ∈ univ \ U ∧ (p i).y ∈ univ \ U)
    (hload : ∀ v, (univ.filter (fun i ↦ (p i).x = v ∨ (p i).y = v)).card ≤ 2)
    (hr : CfsRoutable G univ U k) :
    ∃ q : (i : Fin m) → G.Walk (p i).x (p i).y,
      (∀ i, (q i).IsPath ∧ 2 ≤ (q i).length ∧ (q i).length ≤ 2 + k^10 ∧
        ∀ z ∈ (q i).support, z ≠ (p i).x → z ≠ (p i).y → z ∈ U) ∧
      (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (q i).edges.toFinset) := by
  classical
  let Routed {x y : V} (q : G.Walk x y) : Prop := q.IsPath ∧ 2 ≤ q.length ∧
    q.length ≤ 2 + k^10 ∧ ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ U
  have build (I : Finset (Fin m)) : ∃ q : (i : Fin m) → G.Walk (p i).x (p i).y,
      (∀ i ∈ I, Routed (q i)) ∧
      (I : Set (Fin m)).PairwiseDisjoint (fun i ↦ (q i).edges.toFinset) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun i ↦ (p i).walk, by simp, by simp⟩
    | @insert i I hi ih =>
      obtain ⟨q, hq, hd⟩ := ih
      let A := I.biUnion (fun j ↦ (q j).edges.toFinset)
      have hI : I.card ≤ m := by simpa only [Fintype.card_fin] using I.card_le_univ
      have hA : A.card ≤ 8*k^110 := calc
        _ ≤ I.card * (2 + k^10) := card_biUnion_le_card_mul I _ _ fun j hj ↦
          ((q j).edges.toFinset_card_le.trans_eq (q j).length_edges).trans (hq j hj).2.2.1
        _ ≤ m * (2 + k^10) := Nat.mul_le_mul_right _ hI
        _ ≤ _ := connector_budget hk hm
      have hdeg (z : V) (hz : z ∉ U) : (A.filter (fun e ↦ z ∈ e)).card ≤ 2 := calc
        _ ≤ (I.filter (fun j ↦ (p j).x = z ∨ (p j).y = z)).card :=
          used_incident_le I q (fun j hj ↦ (hq j hj).1) (fun j hj ↦ (hq j hj).2.2.2) z hz
        _ ≤ _ := (card_le_card (filter_subset_filter _ (subset_univ I))).trans (hload z)
      obtain ⟨r, hrp, hrlo, hrhi, hrint, hrdis⟩ := hr _ (hends i).1 _ (hends i).2 (p i).ne A hA
        (hdeg _ (mem_sdiff.mp (hends i).1).2) (hdeg _ (mem_sdiff.mp (hends i).2).2)
      have hold (j : Fin m) (hj : j ∈ I) : Function.update q i r j = q j :=
        Function.update_of_ne (fun (h : j = i) ↦ hi (h ▸ hj)) r q
      refine ⟨Function.update q i r, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with hji | hj
        · subst j
          rw [Function.update_self]
          exact ⟨hrp, hrlo, hrhi, hrint⟩
        · rw [hold j hj]
          exact hq j hj
      · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (show i ∉ (I : Set (Fin m)) from hi)]
        constructor
        · exact hd.mono_on fun j hj ↦ by rw [hold j hj]
        · intro j hj
          rw [Function.update_self, hold j hj]
          exact hrdis.mono_right (subset_biUnion_of_mem (fun l ↦ (q l).edges.toFinset) hj)
  obtain ⟨q, hq, hd⟩ := build univ
  exact ⟨q, fun i ↦ hq i (mem_univ i), by simpa only [coe_univ] using hd⟩

private theorem start_not_in_tail {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) : x ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

/-- In the two tails that must be disjoint, neither the client's start nor the
reversed connector's start can be a common vertex. -/
private theorem close_is_cycle {G : SimpleGraph V} {x y : V} {U : Finset V}
    (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath) (hlen : 2 ≤ q.length)
    (havoid : ∀ z ∈ p.support, z ∉ U)
    (hint : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ U) : (p.append q.reverse).IsCycle := by
  have hqr := q.isPath_reverse_iff.mpr hq
  apply hp.isCycle_append hqr _ (.inr (by rw [Walk.length_reverse]; omega))
  refine List.disjoint_left.mpr ?_
  intro z hzp hzq
  apply havoid z (List.mem_of_mem_tail hzp)
  apply hint z _ (fun he ↦ start_not_in_tail hp (he ▸ hzp))
    (fun he ↦ start_not_in_tail hqr (he ▸ hzq))
  simpa only [Walk.support_reverse, List.mem_reverse] using List.mem_of_mem_tail hzq

/-- A connector edge between its two terminals would force it to be a one-edge path. -/
private theorem connector_touches_pool {G : SimpleGraph V} {x y : V} {U : Finset V}
    (q : G.Walk x y) (hq : q.IsPath) (hlen : 2 ≤ q.length)
    (hint : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ U) {e : Sym2 V} (he : e ∈ q.edges) :
    ∃ z ∈ U, z ∈ e := by
  obtain ⟨a,b⟩ := e
  by_cases ha : a ∈ U
  · exact ⟨a, ha, Sym2.mem_mk_left ..⟩
  by_cases hb : b ∈ U
  · exact ⟨b, hb, Sym2.mem_mk_right ..⟩
  have ends (z : V) (hz : z ∈ q.support) (hzU : z ∉ U) : z = x ∨ z = y := by
    by_contra! h
    exact hzU (hint z hz h.1 h.2)
  have ha' := ends a (q.fst_mem_support_of_mem_edges he) ha
  have hb' := ends b (q.snd_mem_support_of_mem_edges he) hb
  have hab := (q.adj_of_mem_edges he).ne
  have heq : s(a,b) = s(x,y) := Sym2.eq_iff.mpr (by grind)
  have := hq.length_eq_one_of_mem_edges (heq ▸ he)
  omega

private theorem cost_one_cycle [Fintype V] {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) : CostLE c.toSubgraph.spanningCoe 1 := by
  classical
  -- Use the cycle's actual vertex set for the piece; isolated ambient vertices are not included.
  let H : c.toSubgraph.spanningCoe.Subgraph := { c.toSubgraph with adj_sub := fun h ↦ h }
  refine ⟨{H}, ?_, ?_, by simp⟩
  · intro J hJ
    obtain rfl := Finset.mem_singleton.mp hJ
    change Good c.toSubgraph.coe
    refine Or.inl ⟨c.toSubgraph_connected.coe, fun x ↦ ?_⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp x.property)
  · constructor
    · simp
    · simpa using (show H.edgeSet = c.toSubgraph.spanningCoe.edgeSet from rfl)

private theorem cost_sup_pieces {ι : Type*} [Fintype V] (C : ι → SimpleGraph V)
    (hc : ∀ i, CostLE (C i) 1) (hd : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (I : Finset ι) : CostLE (I.sup C) I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (CostLE.bot (V := V))
  | @insert i I hi ih =>
    rw [sup_insert, card_insert_of_notMem hi, Nat.add_comm I.card]
    exact (hc i).sup ih (Finset.disjoint_sup_right.mpr fun _ hj ↦ hd (fun e ↦ hi (e ▸ hj)))

open scoped Classical in
private theorem pack_routes [Fintype V] {G : SimpleGraph V} {U : Finset V} {m : ℕ}
    (p : Fin m → ClientPath G) (q : (i : Fin m) → G.Walk (p i).x (p i).y)
    (havoid : ∀ i, ∀ z ∈ (p i).walk.support, z ∉ U)
    (hpd : (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (p i).walk.edges.toFinset))
    (hpath : ∀ i, (q i).IsPath) (hlen : ∀ i, 2 ≤ (q i).length)
    (hint : ∀ i, ∀ z ∈ (q i).support, z ≠ (p i).x → z ≠ (p i).y → z ∈ U)
    (hqd : (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (q i).edges.toFinset)) :
    ∃ P : SimpleGraph V, P ≤ G ∧ CostLE P m ∧ ∀ i, (p i).walk.edgeSet ⊆ P.edgeSet := by
  classical
  let c (i : Fin m) := (p i).walk.append (q i).reverse
  let C (i : Fin m) := (c i).toSubgraph.spanningCoe
  have hc (i) : (c i).IsCycle :=
    close_is_cycle _ _ (p i).simple (hpath i) (hlen i) (havoid i) (hint i)
  have hC (i) {e : Sym2 V} : e ∈ (C i).edgeSet ↔
      e ∈ (p i).walk.edges.toFinset ∪ (q i).edges.toFinset := by
    change e ∈ (c i).toSubgraph.edgeSet ↔ _
    rw [(c i).mem_edges_toSubgraph]
    simp only [c, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse,
      mem_union, List.mem_toFinset]
  have mixed (i j) : Disjoint (p i).walk.edges.toFinset (q j).edges.toFinset := by
    refine Finset.disjoint_left.mpr (fun {e} he₁ he₂ ↦ ?_)
    obtain ⟨z, hz, hze⟩ := connector_touches_pool (q j) (hpath j) (hlen j) (hint j)
      (List.mem_toFinset.mp he₂)
    exact havoid i z (Walk.mem_support_of_mem_edges (List.mem_toFinset.mp he₁) hze) hz
  have hd : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j hij
    have hdis : Disjoint ((p i).walk.edges.toFinset ∪ (q i).edges.toFinset)
        ((p j).walk.edges.toFinset ∪ (q j).edges.toFinset) := disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hpd (Set.mem_univ _) (Set.mem_univ _) hij, mixed i j⟩,
       disjoint_union_right.mpr ⟨(mixed j i).symm, hqd (Set.mem_univ _) (Set.mem_univ _) hij⟩⟩
    exact disjoint_edgeSet.mp (Set.disjoint_left.mpr fun {_} h₁ h₂ ↦
      Finset.disjoint_left.mp hdis ((hC i).mp h₁) ((hC j).mp h₂))
  refine ⟨univ.sup C, Finset.sup_le (fun i _ ↦ (c i).toSubgraph.spanningCoe_le), ?_, ?_⟩
  · simpa only [card_univ, Fintype.card_fin] using cost_sup_pieces C (fun i ↦ cost_one_cycle (hc i)) hd univ
  · intro i e he
    exact edgeSet_mono (Finset.le_sup (f := C) (mem_univ i))
      ((hC i).mpr (mem_union_left _ (List.mem_toFinset.mpr he)))

open scoped Classical in
private theorem residual_card_le [Fintype V] (G P : SimpleGraph V) (U : Finset V)
    (hcover : ∀ x ∉ U, ∀ y ∉ U, G.Adj x y → P.Adj x y) :
    (G \ P).edgeFinset.card ≤ U.card * Fintype.card V := by
  classical
  let R := G \ P
  have hsub : R.edgeFinset ⊆ U.biUnion (fun z ↦ R.incidenceFinset z) := by
    rintro ⟨x,y⟩ he
    have hxy : R.Adj x y := mem_edgeFinset.mp he
    have htouch : x ∈ U ∨ y ∈ U := by
      by_contra! h
      exact hxy.2 (hcover x h.1 y h.2 hxy.1)
    apply mem_biUnion.mpr
    rcases htouch with hx | hy
    · exact ⟨x, hx, (R.mem_incidenceFinset x _).mpr (R.mk'_mem_incidenceSet_left_iff.mpr hxy)⟩
    · exact ⟨y, hy, (R.mem_incidenceFinset y _).mpr (R.mk'_mem_incidenceSet_right_iff.mpr hxy)⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun z _ ↦ by
    rw [card_incidenceFinset_eq_degree]
    exact (R.degree_lt_card_verts z).le)

open scoped Classical in
/-- A small routable pool allows the bounded-load client paths to be closed into a
cycle packing of cost at most one per vertex; only edges incident to the pool can remain. -/
theorem cfs_close (h : FewPaths.{u}) [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : 1000 ≤ k) (hn : Fintype.card V ≤ k^100) (U : Finset V) (hU : U.card ≤ k^76)
    (hr : CfsRoutable G univ U k) :
    ∃ P : SimpleGraph V, P ≤ G ∧ CostLE P (Fintype.card V) ∧
      (G \ P).edgeFinset.card ≤ k^76 * Fintype.card V := by
  classical
  let S := univ \ U
  obtain ⟨m, p, hm, hps, hpd, he, hload⟩ := h G S
  have hmV := hm.trans S.card_le_univ
  have hends (i : Fin m) : (p i).x ∈ S ∧ (p i).y ∈ S :=
    ⟨hps i (List.mem_toFinset.mpr (p i).walk.start_mem_support),
     hps i (List.mem_toFinset.mpr (p i).walk.end_mem_support)⟩
  obtain ⟨q, hq, hqd⟩ := route_clients hk (hmV.trans hn) p hends hload hr
  have havoid (i : Fin m) (z : V) (hz : z ∈ (p i).walk.support) : z ∉ U :=
    (mem_sdiff.mp (hps i (List.mem_toFinset.mpr hz))).2
  obtain ⟨P, hPG, hc, hcov⟩ := pack_routes p q havoid hpd (fun i ↦ (hq i).1)
    (fun i ↦ (hq i).2.1) (fun i ↦ (hq i).2.2.2) hqd
  refine ⟨P, hPG, hc.mono hmV, (residual_card_le G P U ?_).trans (Nat.mul_le_mul_right _ hU)⟩
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := he x (mem_sdiff.mpr ⟨mem_univ x, hx⟩) y (mem_sdiff.mpr ⟨mem_univ y, hy⟩) hxy
  exact P.mem_edgeSet.mp (hcov i hi)

end EGApprox

#print axioms EGApprox.cfs_close
