import Submission.EG184.BulkJob

/-!
# The global connector ledger

The degree invariant reserves one incidence for every *remaining* endpoint. Committing
a path exchanges those reservations for real edges, and charges two incidences per
interior use. The second invariant reserves `M` units of interior mass for each
remaining request. Neither invariant requires disjointness between different jobs.
-/

open SimpleGraph

namespace EG184.Bulk

variable {V : Type*} [Fintype V]

open Classical in
structure Ledger (G : SimpleGraph V) (L : Finset V) (T M N k : ℕ) (e : Multiset V) where
  used : SimpleGraph V
  load : Multiset V
  sub : used ≤ G
  inside : ∀ x y, used.Adj x y → x ∈ L ∧ y ∈ L
  cap : ∀ v, load.count v ≤ T
  mass : load.card + k*M ≤ N*M
  deg : ∀ v, used.degree v + e.count v ≤ 2*T + 2*load.count v

variable {G : SimpleGraph V} {L : Finset V} {T M N k : ℕ} {e : Multiset V}

open Classical in
noncomputable def Ledger.initial (G : SimpleGraph V) (L : Finset V) (T M N : ℕ) (e : Multiset V)
    (he : ∀ v, e.count v ≤ 2*T) : Ledger G L T M N N e where
  used := ⊥
  load := 0
  sub := bot_le
  inside := fun _ _ h ↦ h.elim
  cap := by simp
  mass := by simp
  deg := by simpa using he

open Classical in
theorem Ledger.maxDeg (s : Ledger G L T M N k e) : s.used.maxDegree ≤ 4*T := by
  classical
  apply s.used.maxDegree_le_of_forall_degree_le
  intro v
  have hd := s.deg v
  have hc := s.cap v
  omega

noncomputable def saturated (load : Multiset V) (T : ℕ) : Finset V :=
  open Classical in Finset.univ.filter (fun v ↦ T ≤ load.count v)

open Classical in
@[simp] theorem mem_saturated {load : Multiset V} {v : V} : v ∈ saturated load T ↔ T ≤ load.count v := by
  classical
  simp [saturated]

/-- Counting with multiplicities, not just cardinality of the support. -/
theorem saturated_mass (load : Multiset V) (T : ℕ) : (saturated load T).card*T ≤ load.card := by
  classical
  calc
    _ = ∑ _v ∈ saturated load T, T := by simp
    _ ≤ ∑ v ∈ saturated load T, load.count v := Finset.sum_le_sum fun _ h ↦ mem_saturated.mp h
    _ ≤ ∑ v : V, load.count v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := Multiset.sum_count_eq_card (fun _ _ ↦ Finset.mem_univ _)

open Classical in
private theorem path_degree {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hxy : x ≠ y) (v : V) :
    p.toSubgraph.spanningCoe.degree v = (ends x y).count v + 2*(inner p).val.count v := by
  classical
  rw [Subgraph.degree_spanningCoe, Multiset.count_eq_of_nodup (inner p).nodup]
  simp only [ends, Multiset.count_add, Multiset.count_singleton, Finset.mem_val, mem_inner]
  have hn : ¬p.Nil := Walk.not_nil_of_ne hxy
  by_cases hx : v = x
  · subst v
    simp [hxy, Subgraph.degree, hp.neighborSet_toSubgraph_startpoint hn]
  by_cases hy : v = y
  · subst v
    simp [hx, Subgraph.degree, hp.neighborSet_toSubgraph_endpoint hn]
  by_cases hm : v ∈ p.support
  · obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have h0 : i ≠ 0 := by rintro rfl; exact hx (by simpa using hi.symm)
    have he : i < p.length := lt_of_le_of_ne hle (by rintro rfl; exact hy (by simpa using hi.symm))
    simp [hx, hy, hm]
    rw [Subgraph.degree, Set.fintypeCard_eq_ncard, ← hi,
        hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 he]
  · rw [Subgraph.degree_of_notMem_verts (fun hv ↦ hm (p.mem_verts_toSubgraph.mp hv))]
    simp [hx, hy, hm]

open Classical in
private theorem degree_join_le (U H : SimpleGraph V) (v : V) :
    (U ⊔ H).degree v ≤ U.degree v + H.degree v := by
  classical
  simpa only [← card_neighborFinset_eq_degree, neighborFinset_sup] using
    Finset.card_union_le (U.neighborFinset v) (H.neighborFinset v)

omit [Fintype V] in
theorem edgeFinset_irrel (H : SimpleGraph V) (i j : Fintype H.edgeSet) :
    @edgeFinset _ H i = @edgeFinset _ H j := by
  rw [Subsingleton.elim i j]

open Classical in
private theorem join_edges {x y : V} {p : G.Walk x y} (hp : p.IsPath) {U : SimpleGraph V}
    (hf : ∀ e ∈ p.edges, e ∉ U.edgeSet) :
    (U ⊔ p.toSubgraph.spanningCoe).edgeFinset.val = U.edgeFinset.val + p.edges := by
  classical
  let K : Finset (Sym2 V) := ⟨p.edges, hp.isTrail.edges_nodup⟩
  have hK : p.toSubgraph.spanningCoe.edgeFinset = K := by
    ext e
    exact mem_edgeFinset.trans (p.mem_edges_toSubgraph (e := e))
  have hd : Disjoint U.edgeFinset K := Finset.disjoint_left.mpr fun e hu hk ↦ hf e hk (mem_edgeFinset.mp hu)
  rw [edgeFinset_sup, hK, ← Finset.disjUnion_eq_union _ _ hd, Finset.disjUnion_val]

open Classical in
/-- Commit one unused simple path, updating both the graph and the two ledgers.
The last equality is multiset addition, not merely equality of edge sets. -/
theorem Ledger.commit (s : Ledger G L T M N k e) {x y : V} {p : G.Walk x y} (hp : p.IsPath)
    (hxy : x ≠ y) (hl : p.length ≤ M) (hL : ∀ v ∈ p.support, v ∈ L)
    (hf : ∀ z ∈ p.edges, z ∉ s.used.edgeSet) (room : ∀ v ∈ inner p, s.load.count v < T)
    {k' : ℕ} {e' : Multiset V} (hk : k'+1 = k) (he : e' + ends x y = e) :
    ∃ s' : Ledger G L T M N k' e', s'.used.edgeFinset.val = s.used.edgeFinset.val + p.edges := by
  classical
  let H := p.toSubgraph.spanningCoe
  refine ⟨{
    used := s.used ⊔ H
    load := s.load + (inner p).val
    sub := sup_le s.sub p.toSubgraph.spanningCoe_le
    inside := ?_
    cap := ?_
    mass := ?_
    deg := ?_ }, ?_⟩
  · intro v w hvw
    rcases hvw with h | h
    · exact s.inside v w h
    · change p.toSubgraph.Adj v w at h
      exact ⟨hL _ (Walk.mem_support_of_adj_toSubgraph h), hL _ (Walk.mem_support_of_adj_toSubgraph h.symm)⟩
  · intro v
    rw [Multiset.count_add, Multiset.count_eq_of_nodup (inner p).nodup]
    by_cases hm : v ∈ inner p
    · simpa only [Finset.mem_val, hm, if_true] using (Nat.succ_le_of_lt (room v hm))
    · simpa only [Finset.mem_val, hm, if_false, add_zero] using s.cap v
  · have h₁ := s.mass
    have hkM := congrArg (fun i ↦ i*M) hk
    simp only [Nat.succ_mul] at hkM
    have h₂ := (inner_card_le p).trans hl
    rw [Multiset.card_add, Finset.card_val]; omega
  · intro v
    have h₁ := degree_join_le s.used H v
    have h₂ : H.degree v = _ := path_degree hp hxy v
    have h₃ := s.deg v
    have h₄ := congrArg (Multiset.count v) he
    rw [Multiset.count_add] at h₄ ⊢
    simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at h₁ h₂ h₃ ⊢
    omega
  · exact (congrArg Finset.val (edgeFinset_irrel _ _ _)).trans (join_edges hp hf)

end EG184.Bulk
