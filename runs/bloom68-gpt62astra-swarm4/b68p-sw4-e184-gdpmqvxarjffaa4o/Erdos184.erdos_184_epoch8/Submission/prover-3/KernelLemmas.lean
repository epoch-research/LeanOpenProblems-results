import Submission.Kernel

/-!
# Elementary partitions and their realization in a simple graph

This file does not import `Submission.Spec`. The graph predicate in the bridge theorems is
written out, so a downstream definition of “cycle or edge” can use the theorems by reduction.
-/

namespace EG

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v}

@[simp] theorem links_nil : links ([] : List V) = [] := rfl

@[simp] theorem links_singleton (x : V) : links [x] = [] := rfl

@[simp] theorem links_cons_cons (x y : V) (l : List V) :
    links (x :: y :: l) = s(x, y) :: links (y :: l) := rfl

/-- Applying a vertex map takes successive edges to their images. -/
theorem links_map (f : V → W) (l : List V) :
    links (l.map f) = (links l).map (Sym2.map f) := by
  simp [links, ← List.map_tail]

/-- Relabelling preserves a simple cycle when the vertex map is injective. -/
theorem CycleSeq.map {l : List V} (h : CycleSeq l) (f : V ↪ W) : CycleSeq (l.map f) := by
  obtain ⟨x, t, rfl, hn, ht⟩ := h
  refine ⟨f x, t.map f, by simp, ?_, by simpa using ht⟩
  exact hn.map f.injective

/-- Relabelling preserves legal pieces. -/
theorem Legal.map {l : List V} (h : Legal l) (f : V ↪ W) : Legal (l.map f) := by
  rcases h with ⟨x, y, rfl, hxy⟩ | hc
  · exact Or.inl ⟨f x, f y, rfl, f.injective.ne hxy⟩
  · exact Or.inr (hc.map f)

namespace Part

variable {E F : Multiset (Sym2 V)} {k m : ℕ}

/-- No edges need no pieces. -/
theorem zero : Part (0 : Multiset (Sym2 V)) 0 := ⟨[], by simp, rfl, le_rfl⟩

/-- Increase the budget without changing the partition. -/
theorem mono (h : Part E k) (hkm : k ≤ m) : Part E m := by
  obtain ⟨P, hP, hE, hk⟩ := h
  exact ⟨P, hP, hE, hk.trans hkm⟩

/-- Juxtapose two partitions. No disjointness premise is needed for multiset addition. -/
theorem add (h : Part E k) (h' : Part F m) : Part (E + F) (k + m) := by
  obtain ⟨P, hP, rfl, hk⟩ := h
  obtain ⟨Q, hQ, rfl, hm⟩ := h'
  refine ⟨P ++ Q, ?_, by rw [List.flatMap_append, Multiset.coe_add], ?_⟩
  · simpa only [List.forall_mem_append] using And.intro hP hQ
  · simpa only [List.length_append] using Nat.add_le_add hk hm

/-- A single legal vertex list is a one-piece partition of its successive edges. -/
theorem ofLegal {p : List V} (hp : Legal p) : Part (links p : Multiset (Sym2 V)) 1 :=
  ⟨[p], by simpa using hp, by simp, le_rfl⟩

/-- The single edge between two different vertices is one piece. -/
theorem ofNe {x y : V} (hxy : x ≠ y) : Part ({s(x, y)} : Multiset (Sym2 V)) 1 := by
  exact ofLegal (p := [x, y]) (Or.inl ⟨x, y, rfl, hxy⟩)

/-- A singleton multiset containing a non-loop edge is already partitioned. -/
theorem singleton {e : Sym2 V} (he : ¬e.IsDiag) : Part ({e} : Multiset (Sym2 V)) 1 := by
  induction e using Sym2.ind with
  | h x y => exact ofNe (fun hxy ↦ he (Sym2.mk_isDiag_iff.mpr hxy))

/-- Count each edge as a separate piece. Works even when edges repeat. -/
theorem allSinglesMultiset (E : Multiset (Sym2 V)) (h : ∀ e ∈ E, ¬e.IsDiag) : Part E E.card := by
  induction E using Multiset.induction_on with
  | empty => exact zero
  | cons e E ih =>
    have h₁ := singleton (h e (Multiset.mem_cons_self e E))
    have h₂ := ih (fun f hf ↦ h f (Multiset.mem_cons_of_mem hf))
    simpa [Nat.add_comm] using h₁.add h₂

/-- Partition any finite set of non-loop edges into its individual edges. -/
theorem allSingles (E : Finset (Sym2 V)) (h : ∀ e ∈ E, ¬e.IsDiag) : Part E.val E.card :=
  allSinglesMultiset E.val h

/-- A sum of finitely indexed partitions, with the sum of their individual budgets. -/
theorem sum {ι : Type v} (I : Finset ι) (E : ι → Multiset (Sym2 V)) (k : ι → ℕ)
    (h : ∀ i ∈ I, Part (E i) (k i)) : Part (∑ i ∈ I, E i) (∑ i ∈ I, k i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero (V := V))
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- List-indexed version of `Part.sum`; the index list is allowed to contain repetitions. -/
theorem flatten {ι : Type v} (I : List ι) (E : ι → Multiset (Sym2 V)) (k : ι → ℕ)
    (h : ∀ i ∈ I, Part (E i) (k i)) : Part (I.map E).sum (I.map k).sum := by
  induction I with
  | nil => exact zero
  | cons i I ih =>
    exact (h i (.head I)).add (ih fun j hj ↦ h j (.tail _ hj))

/-- Transport the entire partition along a vertex embedding, preserving its budget. -/
theorem map (h : Part E k) (f : V ↪ W) : Part (E.map (Sym2.map f)) k := by
  obtain ⟨P, hP, rfl, hk⟩ := h
  refine ⟨P.map (List.map f), ?_, ?_, by simpa only [List.length_map] using hk⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (hP p hp).map f
  · simp only [List.flatMap_map, links_map, Multiset.map_coe, List.map_flatMap]

end Part

/-- Mathlib's list of walk edges agrees with `links` on the support, in the same order. -/
theorem links_support {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    links w.support = w.edges := Walk.edges_eq_zipWith_support.symm

/-- Edge membership of all consecutive links is exactly what is needed to build a walk. -/
theorem isChain_of_links (G : SimpleGraph V) : ∀ l : List V,
    (∀ e ∈ links l, e ∈ G.edgeSet) → l.IsChain G.Adj
  | [], _ => .nil
  | [x], _ => .singleton x
  | _ :: y :: t, h => List.isChain_cons_cons.mpr
      ⟨G.mem_edgeSet.mp (h _ (.head _)), isChain_of_links G (y :: t) fun e he ↦ h e (.tail _ he)⟩

/-- Realize a simple circuit as a Mathlib cycle with exactly the specified support. -/
theorem CycleSeq.exists_isCycle {G : SimpleGraph V} {l : List V} (hc : CycleSeq l)
    (he : ∀ e ∈ links l, e ∈ G.edgeSet) : ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ w.support = l := by
  obtain ⟨x, t, rfl, hn, ht⟩ := hc
  let l := x :: (t ++ [x])
  have hne : l ≠ [] := List.cons_ne_nil _ _
  let w : G.Walk x x := (Walk.ofSupport l hne (isChain_of_links G l he)).copy rfl
    (List.getLast_concat (l := x :: t))
  have hs : w.support = l := (Walk.support_copy _ _ _).trans (Walk.support_ofSupport hne _)
  have hl : 3 ≤ w.length := by
    have hlength := w.length_support
    rw [hs] at hlength
    simp [l] at hlength
    omega
  refine ⟨x, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hl⟩, hs⟩
  rw [w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), hs]
  exact (List.nodup_append_comm (l₁ := t) (l₂ := [x])).mpr hn

open scoped Classical in
/-- The literal graph predicate from Erdős 184, without an import of the problem. Elaborating
it on an arbitrary vertex type (before specializing to subgraph vertices) also fixes the
same finite-neighborhood instances as in `Erdos184.IsCycleOrEdge`. -/
abbrev CycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

section Realize

open scoped Classical

variable [Fintype V] {G : SimpleGraph V}

/-- Compare the generic graph predicate to the same formula elaborated directly at a
subgraph. The two elaborations can choose different (subsingleton) `Fintype` instances. -/
theorem cycleOrEdge_coe_iff (H : G.Subgraph) : CycleOrEdge H.coe ↔
    (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1 := by
  unfold CycleOrEdge
  congr!

/-- For a cycle, all vertices of its walk subgraph have degree two *on the subgraph itself*. -/
theorem cycle_regular_on_verts {x : V} {w : G.Walk x x} (hc : w.IsCycle) :
    w.toSubgraph.coe.IsRegularOfDegree 2 := by
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hc.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp v.property)

/-- Coercing a subgraph to the simple graph on its own vertices does not change its edge count. -/
private theorem card_coe_edges (H : G.Subgraph) : H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc
    H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (Sym2.map ((↑) : H.verts → V) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = _ := by rw [H.image_coe_edgeSet_coe]

/-- A legal piece yields an actual subgraph. Its ambient edge set is exactly the prescribed links;
in particular a chord of the ambient graph is not silently added to a cycle. -/
theorem Legal.exists_subgraph {p : List V} (hp : Legal p) (he : ∀ e ∈ links p, e ∈ G.edgeSet) :
    ∃ H : G.Subgraph,
      ((H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      ∀ e, e ∈ H.edgeSet ↔ e ∈ links p := by
  rcases hp with ⟨x, y, rfl, _⟩ | hc
  · have hxy : G.Adj x y := G.mem_edgeSet.mp (he _ (by simp))
    refine ⟨G.subgraphOfAdj hxy, Or.inr ?_, fun e ↦ by simp⟩
    rw [card_coe_edges, edgeSet_subgraphOfAdj, Set.ncard_singleton]
  · obtain ⟨x, w, hw, rfl⟩ := hc.exists_isCycle he
    exact ⟨w.toSubgraph, Or.inl ⟨w.toSubgraph_connected.coe, cycle_regular_on_verts hw⟩,
      fun _ ↦ (links_support w).symm ▸ w.mem_edges_toSubgraph⟩

omit [Fintype V] in
/-- Assemble piece witnesses. The disjointness needed on insertion is precisely the
cross-disjointness in the `Nodup` statement for a list append. -/
private theorem realizeList (Q : G.Subgraph → Prop) (P : List (List V))
    (hp : ∀ p ∈ P, ∃ H : G.Subgraph, Q H ∧ ∀ e, e ∈ H.edgeSet ↔ e ∈ links p)
    (hn : (P.flatMap links).Nodup) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Q H) ∧
      (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (∀ e, (∃ H ∈ D, e ∈ H.edgeSet) ↔ e ∈ P.flatMap links) ∧ D.card ≤ P.length := by
  induction P with
  | nil => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | cons p P ih =>
    obtain ⟨_, hnP, hdj⟩ := List.nodup_append'.mp hn
    obtain ⟨H, hQ, hH⟩ := hp p (.head _)
    obtain ⟨D, hD, hdD, hmD, hcard⟩ := ih (fun q hq ↦ hp q (.tail _ hq)) hnP
    refine ⟨insert H D, (Finset.forall_mem_insert ..).mpr ⟨hQ, hD⟩, ?_, ?_,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)⟩
    · rw [Finset.coe_insert]
      refine hdD.insert fun K hK _ ↦ Set.disjoint_left.mpr ?_
      intro e heH heK
      exact List.disjoint_left.mp hdj ((hH _).mp heH) ((hmD _).mp ⟨K, hK, heK⟩)
    · intro e
      rw [Finset.exists_mem_insert, List.flatMap_cons, List.mem_append, hH, hmD]

/-- Realize a partition of **any** finite subset of `G.edgeSet`, preserving its budget.
Simplicity of `E` turns the multiset equality in `Part` into edge-disjointness. -/
theorem Part.toSubgraphs {E : Finset (Sym2 V)} {k : ℕ} (h : Part E.val k)
    (hsub : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ H ∈ D, H.edgeSet) = (E : Set (Sym2 V)) ∧ D.card ≤ k := by
  obtain ⟨P, hP, hE, hk⟩ := h
  have hmem (e : Sym2 V) : e ∈ P.flatMap links ↔ e ∈ E := by
    rw [← Multiset.mem_coe, hE, Finset.mem_val]
  have hn : (P.flatMap links).Nodup := Multiset.coe_nodup.mp (hE.symm ▸ E.nodup)
  obtain ⟨D, hs, hd, hm, hb⟩ := realizeList _ P (fun p hp ↦ (hP p hp).exists_subgraph
    (fun e he ↦ hsub ((hmem e).mp (List.mem_flatMap_of_mem hp he)))) hn
  refine ⟨D, hs, hd, ?_, hb.trans hk⟩
  ext e
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe]
  exact (hm e).trans (hmem e)

/-- The partition-to-decomposition bridge. The displayed graph predicate is definitionally
`Erdos184.IsCycleOrEdge H.coe` when imported from the problem statement. -/
theorem Part.toDecomposition (G : SimpleGraph V) {k : ℕ} (h : Part G.edgeFinset.val k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, CycleOrEdge H.coe) ∧
      G.IsDecomposition D ∧ D.card ≤ k := by
  obtain ⟨D, hs, hd, he, hb⟩ := h.toSubgraphs (G := G) (by simp)
  exact ⟨D, fun H hH ↦ (cycleOrEdge_coe_iff H).mpr (hs H hH), ⟨hd, by simpa using he⟩, hb⟩

/-- The full edge set of a simple graph satisfies the row theorem's support hypothesis. -/
theorem on_edgeFinset_univ (G : SimpleGraph V) : On Finset.univ G.edgeFinset :=
  fun _ he ↦ ⟨G.not_isDiag_of_mem_edgeFinset he, fun v _ ↦ Finset.mem_univ v⟩

end Realize

open Filter
open scoped Classical in
/-- Apply a uniform row bound with `S = univ`. The Big-O witness is explicitly `n ↦ K*n`.
This conclusion can be used directly as the body of the Erdős 184 theorem without importing
that theorem (or the scratch helpers) here. -/
theorem erdosBound_of_row (K : ℕ)
    (row : ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V) (E : Finset (Sym2 V)),
      On S E → Part E.val (K * S.card)) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, CycleOrEdge H.coe) ∧
        G.IsDecomposition D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  refine ⟨fun n ↦ (K : ℝ) * n, Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  have h := row Finset.univ G.edgeFinset (on_edgeFinset_univ G)
  rw [Finset.card_univ] at h
  obtain ⟨D, hs, hd, hb⟩ := h.toDecomposition G
  refine ⟨D, hs, hd, ?_⟩
  change (D.card : ℝ) ≤ (K : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hb

end EG
