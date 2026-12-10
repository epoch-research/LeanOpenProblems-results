import Submission.ReservoirDef

/-! # Closing monochromatic paths through reserved networks -/

namespace Erdos184

open SimpleGraph

variable {V : Type*}

/-- The end vertex is needed separately when the walk is empty. -/
private theorem network_support {H : SimpleGraph V} (P : V → Prop)
    (h : ∀ {a b}, H.Adj a b → P a) {u v : V} (q : H.Walk u v) :
    P v → ∀ x ∈ q.support, P x := by
  induction q with
  | nil =>
    intro hv x hx
    exact (Walk.mem_support_nil_iff.mp hx) ▸ hv
  | cons ha q ih =>
    intro hv x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h ha
    · exact ih hv x hx

open scoped Classical in
/-- Join two vertex-disjoint simple paths by distinct edges at their ends. The second
path may be empty: its lone vertex is then shared by the two joining edges. -/
private theorem cycle_of_linked_paths [Fintype V] {G : SimpleGraph V} {a b x y : V}
    (p : G.Walk a b) (q : G.Walk y x) (hp : p.IsPath) (hq : q.IsPath)
    (ha : G.Adj a x) (hb : G.Adj b y) (hd : p.support.Disjoint q.support)
    (hne : s(a,x) ≠ s(b,y)) :
    ∃ C : G.Subgraph, C.coe.Connected ∧ C.coe.IsRegularOfDegree 2 ∧
      C.edgeSet = insert s(a,x) (p.edgeSet ∪ insert s(b,y) q.edgeSet) := by
  classical
  let r := p.append (q.cons hb)
  let c := r.cons ha.symm
  have hr : r.IsPath := by
    apply Walk.IsPath.mk'
    rw [show r.support = p.support ++ q.support by simp [r, Walk.support_append]]
    exact List.nodup_append'.mpr ⟨hp.support_nodup, hq.support_nodup, hd⟩
  have hc : c.IsCycle := by
    apply (Walk.cons_isCycle_iff r ha.symm).mpr
    refine ⟨hr, ?_⟩
    intro he
    simp only [r, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he
    rcases he with he | he | he
    · exact hd (p.fst_mem_support_of_mem_edges he) q.end_mem_support
    · exact hne (Sym2.eq_swap.trans he)
    · exact hd p.start_mem_support (q.snd_mem_support_of_mem_edges he)
  refine ⟨c.toSubgraph, c.toSubgraph_connected.coe, ?_, ?_⟩
  · intro v
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp v.property)
  · simp only [c, r, Walk.edgeSet_toSubgraph, Walk.edgeSet_cons, Walk.edgeSet_append,
      (show s(x,a) = s(a,x) from Sym2.eq_swap)]

open scoped Classical in
/-- Select a simple return path in one reserved network, and keep track of the only
three possible sources of edges in the closed cycle. -/
private theorem close_one_network [Fintype V] {G : SimpleGraph V} {col : V → Cell} {n : ℕ}
    (F : MonoFamily G col n) (proxy : Fin n × Bool → V)
    (hadj : ∀ z, G.Adj (EndPort F z) (proxy z))
    (hcol : ∀ z, col (proxy z) = spokeCell (col (EndPort F z)))
    (hinj : Function.Injective (fun z ↦ s(EndPort F z, proxy z)))
    (i : Fin n) (R : SimpleGraph V) (hle : R ≤ G)
    (hhalf : ∀ x y, R.Adj x y → (col x).1 = !(col (F.p i).src).1)
    (hreach : R.Reachable (proxy (i,false)) (proxy (i,true))) :
    ∃ C : G.Subgraph, C.coe.Connected ∧ C.coe.IsRegularOfDegree 2 ∧
      (F.p i).walk.edgeSet ⊆ C.edgeSet ∧
      ∀ e ∈ C.edgeSet, e ∈ (F.p i).walk.edgeSet ∨ e ∈ R.edgeSet ∨
        ∃ b : Bool, e = s(EndPort F (i,b), proxy (i,b)) := by
  classical
  obtain ⟨q, hq⟩ := hreach.symm.exists_isPath
  have hleft : (col (proxy (i,false))).1 = !(col (F.p i).src).1 :=
    congrArg Prod.fst (hcol (i,false))
  have opposite := network_support (fun v ↦ (col v).1 = !(col (F.p i).src).1)
    (fun h ↦ hhalf _ _ h) q hleft
  have hd : (F.p i).walk.support.Disjoint (q.mapLe hle).support := by
    rw [Walk.support_mapLe_eq_support]
    intro v hpv hqv
    exact (Bool.eq_not_self _).mp ((congrArg Prod.fst (F.mono i v hpv)).symm.trans (opposite v hqv))
  have hne : s((F.p i).src, proxy (i,false)) ≠ s((F.p i).dst, proxy (i,true)) := by
    intro he
    have h : (i,false) = (i,true) := hinj he
    exact Bool.false_ne_true (congrArg Prod.snd h)
  obtain ⟨C, hc, hreg, heq⟩ := cycle_of_linked_paths (F.p i).walk (q.mapLe hle) (F.p i).path
    ((Walk.isPath_mapLe hle).mpr hq) (hadj (i,false)) (hadj (i,true)) hd hne
  rw [Walk.edgeSet_mapLe_eq_edgeSet] at heq
  refine ⟨C, hc, hreg, ?_, ?_⟩
  · intro e he
    rw [heq]
    exact Set.mem_insert_iff.mpr (Or.inr (Or.inl he))
  · intro e he
    simp only [heq, Set.mem_insert_iff, Set.mem_union] at he
    rcases he with he | he | he | he
    · exact Or.inr (Or.inr ⟨false, he⟩)
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨true, he⟩)
    · exact Or.inr (Or.inl (q.edges_subset_edgeSet he))

open scoped Classical in
/-- Close each original path into a connected 2-regular subgraph, using its own
reserved network and endpoint spokes. The resulting cycles are edge-disjoint;
there is no requirement that the original paths cover the ambient graph. -/
theorem close_networks [Fintype V] (G : SimpleGraph V) (col : V → Cell) {n : ℕ}
    (F : MonoFamily G col n) (proxy : Fin n × Bool → V)
    (hadj : ∀ z, G.Adj (EndPort F z) (proxy z))
    (hcol : ∀ z, col (proxy z) = spokeCell (col (EndPort F z)))
    (hinj : Function.Injective (fun z ↦ s(EndPort F z, proxy z)))
    (R : Fin n → SimpleGraph V) (hle : ∀ i, R i ≤ G)
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (htype : ∀ i x y, (R i).Adj x y → (col x).1 = !(col (F.p i).src).1 ∧
      (col y).1 = !(col (F.p i).src).1 ∧ (col x).2 ≠ (col y).2)
    (hreach : ∀ i, (R i).Reachable (proxy (i,false)) (proxy (i,true))) :
    ∃ C : Fin n → G.Subgraph, (∀ i, (C i).coe.Connected ∧ (C i).coe.IsRegularOfDegree 2) ∧
      (Pairwise fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet) ∧
      ∀ i, (F.p i).walk.edgeSet ⊆ (C i).edgeSet := by
  classical
  choose C hconn hreg hsub hcov using fun i ↦ close_one_network F proxy hadj hcol hinj i (R i)
    (hle i) (fun x y h ↦ (htype i x y h).1) (hreach i)
  -- Original edges preserve the whole cell; reserved edges preserve the half but
  -- change the index; spokes change the half.
  have monoEdge (i : Fin n) {x y : V} (h : s(x,y) ∈ (F.p i).walk.edgeSet) : col x = col y :=
    (F.mono i x ((F.p i).walk.fst_mem_support_of_mem_edges h)).trans
      (F.mono i y ((F.p i).walk.snd_mem_support_of_mem_edges h)).symm
  have spokeDiff (z : Fin n × Bool) : (col (EndPort F z)).1 ≠ (col (proxy z)).1 :=
    fun he ↦ (Bool.eq_not_self _).mp (he.trans (congrArg Prod.fst (hcol z)))
  have spokeNotOriginal (z : Fin n × Bool) (i : Fin n) :
      s(EndPort F z, proxy z) ∉ (F.p i).walk.edgeSet :=
    fun h ↦ spokeDiff z (congrArg Prod.fst (monoEdge i h))
  have spokeNotReserved (z : Fin n × Bool) (i : Fin n) :
      s(EndPort F z, proxy z) ∉ (R i).edgeSet := by
    intro h
    obtain ⟨h₁, h₂, _⟩ := htype i _ _ h
    exact spokeDiff z (h₁.trans h₂.symm)
  have pathReserve (i j : Fin n) : Disjoint (F.p i).walk.edgeSet (R j).edgeSet := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ hp hr
    exact (htype j x y hr).2.2 (congrArg Prod.snd (monoEdge i hp))
  refine ⟨C, fun i ↦ ⟨hconn i, hreg i⟩, ?_, hsub⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hi hj
  rcases hcov i e hi with hi | hi | ⟨b, hi⟩ <;> rcases hcov j e hj with hj | hj | ⟨d, hj⟩
  · exact Set.disjoint_left.mp (F.disj hij) hi hj
  · exact Set.disjoint_left.mp (pathReserve i j) hi hj
  · exact spokeNotOriginal (j,d) i (hj ▸ hi)
  · exact Set.disjoint_left.mp (pathReserve j i) hj hi
  · exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (hdisj hij)) hi hj
  · exact spokeNotReserved (j,d) i (hj ▸ hi)
  · exact spokeNotOriginal (i,b) j (hi ▸ hj)
  · exact spokeNotReserved (i,b) j (hi ▸ hj)
  · exact hij (congrArg Prod.fst (hinj (hi.symm.trans hj)))

end Erdos184
