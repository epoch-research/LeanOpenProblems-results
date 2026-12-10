import Submission.Proof.UnbalancedCycle.LayerCore

/-! Actual breadth-first levels of the original finite graph. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype
namespace UnbalancedCycle
universe u
variable {V : Type u}

lemma exists_parent (G : SimpleGraph V) (r x : V) (hx : 0 < G.dist r x) :
    ∃ y, G.Adj x y ∧ G.dist r y + 1 = G.dist r x ∧ (G.dist r x = 1 → y = r) := by
  have hr : G.Reachable x r := (SimpleGraph.Reachable.of_dist_ne_zero (Nat.ne_of_gt hx)).symm
  obtain ⟨p, hlen⟩ := hr.exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm] at hlen
  cases p with
  | nil => simp at hx
  | @cons x y r hxy p =>
    have ht : p.length = G.dist r y := by
      have hshort : (p.cons hxy).length = G.dist x r := by
        simpa only [SimpleGraph.dist_comm] using hlen
      have := SimpleGraph.length_eq_dist_of_subwalk hshort (p.isSubwalk_cons hxy)
      simpa only [SimpleGraph.dist_comm] using this
    refine ⟨y, hxy, ?_, ?_⟩
    · simpa only [Walk.length_cons, ht] using hlen
    · intro hd
      have : p.length = 0 := by simp only [Walk.length_cons] at hlen; omega
      exact p.eq_of_length_eq_zero this

noncomputable def bfsParents (G : SimpleGraph V) (r : V) : RootedLevels G where
  root := r
  depth := G.dist r
  parent x := if hx : 0 < G.dist r x then Classical.choose (exists_parent G r x hx) else r
  root_depth := G.dist_self
  down x hx := by
    simpa only [dif_pos hx] using And.intro (Classical.choose_spec (exists_parent G r x hx)).1
      (Classical.choose_spec (exists_parent G r x hx)).2.1
  first x hx := by
    have hpos : 0 < G.dist r x := by omega
    simpa only [dif_pos hpos] using (Classical.choose_spec (exists_parent G r x hpos)).2.2 hx

lemma bool_other_unique {a b c : Bool} (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Equal-length walks start in the same color iff they end in the same color.
Only the forward implication is needed to rule out edges within a BFS level. -/
lemma walk_color_eq_of_length_eq {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y)
    {x y x' y' : V} (p : G.Walk x y) (q : G.Walk x' y')
    (hstart : c x = c x') (hlen : p.length = q.length) : c y = c y' := by
  induction p generalizing x' y' with
  | nil =>
    have hq : q.Nil := Walk.length_eq_zero_iff.mp (by simpa using hlen.symm)
    exact hq.eq ▸ hstart
  | @cons x z y hxz p ih =>
    cases q with
    | nil => simp at hlen
    | @cons x' z' y' hx'z' q =>
      apply ih q ?_ (by simpa using hlen)
      apply bool_other_unique (hc hxz)
      simpa only [hstart] using hc hx'z'

lemma adj_dist_ne {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y) {r x y : V}
    (hx : G.Reachable r x) (hxy : G.Adj x y) : G.dist r x ≠ G.dist r y := by
  intro heq
  have hy : G.Reachable r y := hx.trans hxy.reachable
  obtain ⟨p, hp⟩ := hx.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hy.exists_walk_length_eq_dist
  exact hc hxy (walk_color_eq_of_length_eq c hc p q rfl (by omega))

noncomputable section
open scoped Classical
variable [Fintype V]

/-- A BFS level includes only vertices reachable from its root. In particular,
unreachable vertices at natural-valued distance zero are not accidentally added. -/
def bfsLevel (G : SimpleGraph V) (r : V) (i : ℕ) : Finset V :=
  univ.filter (fun v => G.Reachable r v ∧ G.dist r v = i)

@[simp] lemma mem_bfsLevel {G : SimpleGraph V} {r v : V} {i : ℕ} :
    v ∈ bfsLevel G r i ↔ G.Reachable r v ∧ G.dist r v = i := by simp [bfsLevel]

lemma bfsLevel_zero (G : SimpleGraph V) (r : V) : bfsLevel G r 0 = {r} := by
  ext v
  simp only [mem_bfsLevel, mem_singleton]
  constructor
  · rintro ⟨hr, hd⟩
    exact (hr.dist_eq_zero_iff.mp hd).symm
  · intro h
    subst v
    exact ⟨SimpleGraph.Reachable.refl r, G.dist_self⟩

lemma bfsLevel_one (G : SimpleGraph V) (r : V) : bfsLevel G r 1 = G.neighborFinset r := by
  ext v
  simp only [mem_bfsLevel, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => SimpleGraph.dist_eq_one_iff_adj.mp h.2,
    fun h => ⟨h.reachable, SimpleGraph.dist_eq_one_iff_adj.mpr h⟩⟩

lemma bfsLevel_disjoint (G : SimpleGraph V) (r : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (bfsLevel G r i) (bfsLevel G r j) := by
  rw [Finset.disjoint_left]
  intro v hi hj
  exact hij ((mem_bfsLevel.mp hi).2.symm.trans (mem_bfsLevel.mp hj).2)

/-- The actual spanning graph of edges between consecutive levels. -/
def bfsLayerGraph (G : SimpleGraph V) (r : V) (i : ℕ) : SimpleGraph V :=
  G.between (bfsLevel G r i) (bfsLevel G r (i + 1))

lemma bfsLayerGraph_le (G : SimpleGraph V) (r : V) (i : ℕ) : bfsLayerGraph G r i ≤ G :=
  SimpleGraph.between_le

lemma bfsLayerGraph_layered (G : SimpleGraph V) (r : V) (i : ℕ) :
    Layered (bfsLayerGraph G r i) (G.dist r) i := by
  intro x y h
  rcases h.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨(mem_bfsLevel.mp hx).2, (mem_bfsLevel.mp hy).2⟩
  · exact Or.inr ⟨(mem_bfsLevel.mp hx).2, (mem_bfsLevel.mp hy).2⟩

lemma bfsLayerGraph_bipartite (G : SimpleGraph V) (r : V) (i : ℕ) :
    (bfsLayerGraph G r i).IsBipartiteWith (bfsLevel G r i) (bfsLevel G r (i + 1)) :=
  SimpleGraph.between_isBipartiteWith (Finset.disjoint_coe.mpr (bfsLevel_disjoint G r (by omega)))

lemma bfsLayer_edges_le (G : SimpleGraph V) (r : V) (hfree : (cycleGraph 8).Free G)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) :
    (bfsLayerGraph G r i).edgeFinset.card ≤
      7 * ((bfsLevel G r i).card + (bfsLevel G r (i + 1)).card) := by
  have hbound := layer_edges_le_support (bfsParents G r) hi hi'
    (bfsLayerGraph_le G r i) (bfsLayerGraph_layered G r i) hfree
  have hsub : (bfsLayerGraph G r i).support.toFinset ⊆
      bfsLevel G r i ∪ bfsLevel G r (i + 1) := by
    intro v hv
    have h := SimpleGraph.isBipartiteWith_support_subset (bfsLayerGraph_bipartite G r i)
    simpa only [Set.mem_toFinset, mem_union, Set.mem_union, mem_coe] using h (Set.mem_toFinset.mp hv)
  exact hbound.trans (Nat.mul_le_mul_left 7 ((card_le_card hsub).trans (card_union_le _ _)))

end
end UnbalancedCycle
