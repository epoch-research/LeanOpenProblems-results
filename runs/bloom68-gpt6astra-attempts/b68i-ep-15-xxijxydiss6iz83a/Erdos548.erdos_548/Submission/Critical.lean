import FormalConjecturesUtil

/-!
# Density-critical induced subgraphs

A finite graph with `e(G) > a * |V|` has a nonempty induced subgraph minimal
with respect to this strict inequality. Every proper vertex subset of that
subgraph has at most `a` times as many edges as vertices. Deleting any nonempty
set of vertices consequently removes more than `a` times its size in edges;
in particular every degree exceeds `a`. The critical subgraph is connected.

All density arithmetic is in `ℚ`, while edge counts are `edgeSet.ncard`.
The results work for every rational `a`, in particular for `a ≥ 0` and for
`a = ((k : ℚ) - 1) / 2`, without truncated natural subtraction.

This is only a supporting reduction for Erdős–Sós, not a tree-embedding result
or a proof of that conjecture. It is independent of the submission and of
`MinDegree.lean`.
-/

set_option autoImplicit false

universe u

namespace SimpleGraph

variable {V : Type u} [Fintype V]

/-- Edges of `G` having both endpoints in `S`, as unordered pairs in the
ambient vertex type. -/
noncomputable def inducedEdgeFinset (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S

/-- Edges of `G` with at least one endpoint in `A`. Each edge is counted once,
including edges with both endpoints in `A`. -/
noncomputable def incidentEdges (G : SimpleGraph V) (A : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ ∃ v ∈ A, v ∈ e

@[simp]
theorem mem_inducedEdgeFinset_mk (G : SimpleGraph V) (S : Finset V) (v w : V) :
    s(v, w) ∈ G.inducedEdgeFinset S ↔ G.Adj v w ∧ v ∈ S ∧ w ∈ S := by
  classical
  simp [inducedEdgeFinset, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

@[simp]
theorem mem_incidentEdges_mk (G : SimpleGraph V) (A : Finset V) (v w : V) :
    s(v, w) ∈ G.incidentEdges A ↔ G.Adj v w ∧ (v ∈ A ∨ w ∈ A) := by
  classical
  simp [incidentEdges, Sym2.mem_iff, and_or_left, exists_or]

/-- Ambient unordered-edge counting agrees exactly with the induced graph. -/
theorem card_inducedEdgeFinset (G : SimpleGraph V) (S : Finset V) :
    (G.inducedEdgeFinset S).card = (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  rw [inducedEdgeFinset, G.card_filter_edgeFinset_toFinset_subset]
  exact (Set.ncard_eq_toFinset_card' _).symm

@[simp]
theorem inducedEdgeFinset_empty (G : SimpleGraph V) :
    G.inducedEdgeFinset ∅ = ∅ := by
  classical
  rw [inducedEdgeFinset, G.filter_edgeFinset_toFinset_subset]
  simp

@[simp]
theorem card_inducedEdgeFinset_univ (G : SimpleGraph V) :
    (G.inducedEdgeFinset Finset.univ).card = G.edgeSet.ncard := by
  classical
  simp only [inducedEdgeFinset, Finset.subset_univ, Finset.filter_true]
  exact (Set.ncard_eq_toFinset_card' _).symm

/-- Exact edge partition on deleting `A`: surviving edges plus edges incident
to `A` give all edges. There is no subtraction or multiplicity. -/
theorem ncard_induce_compl_add_card_incidentEdges (G : SimpleGraph V) (A : Finset V) :
    (G.induce (A : Set V)ᶜ).edgeSet.ncard + (G.incidentEdges A).card =
      G.edgeSet.ncard := by
  classical
  have hfilter : G.incidentEdges A =
      G.edgeFinset.filter (fun e ↦ ¬ e.toFinset ⊆ Aᶜ) := by
    ext e
    simp [incidentEdges, Finset.subset_iff, and_comm]
  rw [← Finset.coe_compl, ← card_inducedEdgeFinset, inducedEdgeFinset, hfilter,
    Finset.card_filter_add_card_filter_not]
  exact (Set.ncard_eq_toFinset_card' _).symm

/-- A singleton's incident-edge count is its degree, not twice its degree. -/
theorem card_incidentEdges_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.incidentEdges {v}).card = G.degree v := by
  classical
  have h : G.incidentEdges {v} = G.incidenceFinset v := by
    ext e
    simp [incidentEdges, G.incidenceFinset_eq_filter]
  rw [h, G.card_incidenceFinset_eq_degree]

/-- A finite density-critical graph is nonempty and strictly above the
threshold, while every proper induced subgraph is at or below it. -/
structure IsDensityCritical (G : SimpleGraph V) (a : ℚ) : Prop where
  nonempty : Nonempty V
  density : a * Fintype.card V < (G.edgeSet.ncard : ℚ)
  proper : ∀ X : Finset V, X ⊂ Finset.univ →
    ((G.induce (X : Set V)).edgeSet.ncard : ℚ) ≤ a * X.card

/-- Choose a smallest dense finite vertex subset. Minimality is among all
finite subsets, not just those obtained by successively deleting a vertex. -/
theorem exists_minimal_dense_finset (G : SimpleGraph V) (a : ℚ)
    (hdensity : a * Fintype.card V < (G.edgeSet.ncard : ℚ)) :
    ∃ S : Finset V, S.Nonempty ∧
      a * S.card < ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ∧
      ∀ X : Finset V, X ⊂ S →
        ((G.induce (X : Set V)).edgeSet.ncard : ℚ) ≤ a * X.card := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter fun (S : Finset V) ↦
    a * S.card < ((G.induce (S : Set V)).edgeSet.ncard : ℚ)
  have huniv : Finset.univ ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (by rfl), ?_⟩
    rw [← G.card_inducedEdgeFinset Finset.univ, G.card_inducedEdgeFinset_univ,
      Finset.card_univ]
    exact hdensity
  obtain ⟨S, hS, hmin⟩ := candidates.exists_min_image Finset.card ⟨_, huniv⟩
  have hd : a * S.card < ((G.induce (S : Set V)).edgeSet.ncard : ℚ) :=
    (Finset.mem_filter.mp hS).2
  refine ⟨S, ?_, hd, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    intro hzero
    subst S
    rw [← G.card_inducedEdgeFinset ∅, G.inducedEdgeFinset_empty] at hd
    simp at hd
  · intro X hX
    by_contra! hXden
    have hmem : X ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hXden⟩
    have hle := hmin X hmem
    have hlt := Finset.card_lt_card hX
    omega

omit [Fintype V] in
/-- Nested induction has the same edge count as induction on the image of
the smaller finite vertex set in the original vertex type. -/
theorem ncard_edgeSet_induce_finset_image [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (T : Finset (S : Set V)) :
    ((G.induce (S : Set V)).induce (T : Set (S : Set V))).edgeSet.ncard =
      (G.induce (↑(T.image (fun v : (S : Set V) ↦ (v : V))) : Set V)).edgeSet.ncard := by
  classical
  let f : ↥(T : Set (S : Set V)) → ↥(↑(T.image (fun v : (S : Set V) ↦ (v : V))) : Set V) :=
    fun x ↦ ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : (↑(T.image (fun v : (S : Set V) ↦ (v : V))) : Set V) ↦ z.val) hxy
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : (G.induce (S : Set V)).induce (T : Set (S : Set V)) ≃g
      G.induce (↑(T.image (fun v : (S : Set V) ↦ (v : V))) : Set V) :=
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := by intro x y; rfl }
  exact Nat.card_congr e.mapEdgeSet

omit [Fintype V] in
/-- Convert the ambient minimal-subset property to criticality of the actual
induced graph, including all proper subsets of its subtype of vertices. -/
theorem isDensityCritical_induce_of_minimal (G : SimpleGraph V) (a : ℚ)
    {S : Finset V} (hS : S.Nonempty)
    (hd : a * S.card < ((G.induce (S : Set V)).edgeSet.ncard : ℚ))
    (hproper : ∀ X : Finset V, X ⊂ S →
      ((G.induce (X : Set V)).edgeSet.ncard : ℚ) ≤ a * X.card) :
    (G.induce (S : Set V)).IsDensityCritical a := by
  classical
  refine ⟨hS.to_subtype, by simpa using hd, ?_⟩
  intro T hT
  have hcard : (T.image (fun v : (S : Set V) ↦ (v : V))).card = T.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have himage : T.image (fun v : (S : Set V) ↦ (v : V)) ⊂ S := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact x.property
    · intro heq
      have hlt : T.card < S.card := by simpa using Finset.card_lt_card hT
      rw [heq] at hcard
      omega
  have hbound := hproper _ himage
  rw [G.ncard_edgeSet_induce_finset_image S T]
  simpa only [hcard] using hbound

/-- Every strictly dense finite graph has a nonempty density-critical induced
subgraph. No nonemptiness or sign assumption needs to be supplied separately. -/
theorem exists_densityCritical_induce (G : SimpleGraph V) (a : ℚ)
    (hdensity : a * Fintype.card V < (G.edgeSet.ncard : ℚ)) :
    ∃ S : Finset V, S.Nonempty ∧ (G.induce (S : Set V)).IsDensityCritical a := by
  obtain ⟨S, hS, hd, hproper⟩ := G.exists_minimal_dense_finset a hdensity
  exact ⟨S, hS, G.isDensityCritical_induce_of_minimal a hS hd hproper⟩

namespace IsDensityCritical

variable {G : SimpleGraph V} {a : ℚ} (h : G.IsDensityCritical a)

include h

/-- Removing any nonempty vertex subset removes strictly more than `a`
times its cardinality in edges. Internal edges are counted only once. -/
theorem incident_bound (A : Finset V) (hA : A.Nonempty) :
    a * A.card < ((G.incidentEdges A).card : ℚ) := by
  classical
  have hproper : Aᶜ ⊂ (Finset.univ : Finset V) := by
    apply Finset.ssubset_univ_iff.mpr
    intro heq
    obtain ⟨v, hv⟩ := hA
    have hc : v ∈ Aᶜ := heq ▸ Finset.mem_univ v
    exact (Finset.mem_compl.mp hc) hv
  have hp := h.proper Aᶜ hproper
  have he : ((G.induce (A : Set V)ᶜ).edgeSet.ncard : ℚ) +
      (G.incidentEdges A).card = G.edgeSet.ncard := by
    exact_mod_cast G.ncard_induce_compl_add_card_incidentEdges A
  have hc : ((Aᶜ).card : ℚ) + A.card = Fintype.card V := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  have hd := h.density
  rw [← hc, mul_add] at hd
  rw [Finset.coe_compl] at hp
  linarith

/-- The same incident-edge inequality as an exact rational difference of
edge counts before and after deletion. -/
theorem deleted_edges_gt (A : Finset V) (hA : A.Nonempty) :
    a * A.card < (G.edgeSet.ncard : ℚ) -
      ((G.induce (A : Set V)ᶜ).edgeSet.ncard : ℚ) := by
  have he : ((G.induce (A : Set V)ᶜ).edgeSet.ncard : ℚ) +
      (G.incidentEdges A).card = G.edgeSet.ncard := by
    exact_mod_cast G.ncard_induce_compl_add_card_incidentEdges A
  have hi := h.incident_bound A hA
  linarith

/-- In particular every vertex has degree strictly greater than `a`. -/
theorem degree_gt [DecidableRel G.Adj] (v : V) : a < (G.degree v : ℚ) := by
  simpa only [Finset.card_singleton, Nat.cast_one, mul_one,
    G.card_incidentEdges_singleton] using h.incident_bound {v} (Finset.singleton_nonempty v)

/-- The strict rational lower bound also holds for the actual minimum degree. -/
theorem minDegree_gt [DecidableRel G.Adj] : a < (G.minDegree : ℚ) := by
  let : Nonempty V := h.nonempty
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact h.degree_gt v

/-- A proper nonempty union of components would have all its incident edges
internal, contradicting the proper-subset and incident-edge inequalities. -/
theorem connected : G.Connected := by
  classical
  refine { preconnected := ?_, nonempty := h.nonempty }
  intro u v
  by_contra huv
  let A := (Finset.univ : Finset V).filter (G.Reachable u)
  have hu : u ∈ A := by simp [A]
  have hv : v ∉ A := by simpa [A] using huv
  have hA : A ⊂ (Finset.univ : Finset V) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro heq
    exact hv (heq ▸ Finset.mem_univ v)
  have hinc : G.incidentEdges A ⊆ G.inducedEdgeFinset A := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, hx | hy⟩ := (G.mem_incidentEdges_mk A x y).mp he
      · have hux : G.Reachable u x := (Finset.mem_filter.mp hx).2
        exact (G.mem_inducedEdgeFinset_mk A x y).mpr
          ⟨hxy, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux.trans hxy.reachable⟩⟩
      · have huy : G.Reachable u y := (Finset.mem_filter.mp hy).2
        exact (G.mem_inducedEdgeFinset_mk A x y).mpr
          ⟨hxy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy.trans hxy.symm.reachable⟩, hy⟩
  have hle : ((G.incidentEdges A).card : ℚ) ≤ (G.induce (A : Set V)).edgeSet.ncard := by
    rw [← G.card_inducedEdgeFinset A]
    exact_mod_cast Finset.card_le_card hinc
  have hp := h.proper A hA
  have hi := h.incident_bound A ⟨u, hu⟩
  linarith

end IsDensityCritical

open scoped Classical in
/-- An unpacked form of the reduction. Proper subsets are stated in the
original vertex type, while degrees and incident edges are those of `H = G[S]`.
The empty proper subset and the full nonempty incident subset are both allowed. -/
theorem exists_densityCritical_induce_spec (G : SimpleGraph V) (a : ℚ)
    (hdensity : a * Fintype.card V < (G.edgeSet.ncard : ℚ)) :
    ∃ S : Finset V, S.Nonempty ∧
      a * S.card < ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ∧
      (∀ X : Finset V, X ⊂ S →
        ((G.induce (X : Set V)).edgeSet.ncard : ℚ) ≤ a * X.card) ∧
      (∀ v : (S : Set V), a < ((G.induce (S : Set V)).degree v : ℚ)) ∧
      a < ((G.induce (S : Set V)).minDegree : ℚ) ∧
      (G.induce (S : Set V)).Connected ∧
      ∀ A : Finset (S : Set V), A.Nonempty →
        a * A.card < (((G.induce (S : Set V)).incidentEdges A).card : ℚ) := by
  classical
  obtain ⟨S, hS, hd, hproper⟩ := G.exists_minimal_dense_finset a hdensity
  have hc := G.isDensityCritical_induce_of_minimal a hS hd hproper
  exact ⟨S, hS, hd, hproper, hc.degree_gt, hc.minDegree_gt, hc.connected, hc.incident_bound⟩

end SimpleGraph

namespace Erdos548

variable {V : Type u} [Fintype V]

/-- The Erdős–Sós strict edge bound yields a density-critical induced graph.
The subtraction in `((k : ℚ) - 1)` is rational, including when `k = 0`. -/
theorem exists_densityCritical (G : SimpleGraph V) (k : ℕ)
    (hdensity : ((k : ℚ) - 1) * Fintype.card V < 2 * (G.edgeSet.ncard : ℚ)) :
    ∃ S : Finset V, S.Nonempty ∧
      (G.induce (S : Set V)).IsDensityCritical (((k : ℚ) - 1) / 2) := by
  apply G.exists_densityCritical_induce
  linarith

open scoped Classical in
/-- Explicit density-critical reduction for Erdős–Sós. This proves only the
reduction: the degree bound is `> (k - 1) / 2`, not the degree-`k` hypothesis
of a general greedy tree-embedding theorem. -/
theorem density_critical_reduction (G : SimpleGraph V) (k : ℕ)
    (hdensity : ((k : ℚ) - 1) * Fintype.card V < 2 * (G.edgeSet.ncard : ℚ)) :
    ∃ S : Finset V, S.Nonempty ∧
      ((k : ℚ) - 1) * S.card < 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) ∧
      (∀ X : Finset V, X ⊂ S →
        2 * ((G.induce (X : Set V)).edgeSet.ncard : ℚ) ≤ ((k : ℚ) - 1) * X.card) ∧
      (∀ v : (S : Set V), ((k : ℚ) - 1) / 2 <
        ((G.induce (S : Set V)).degree v : ℚ)) ∧
      ((k : ℚ) - 1) / 2 < ((G.induce (S : Set V)).minDegree : ℚ) ∧
      (G.induce (S : Set V)).Connected ∧
      ∀ A : Finset (S : Set V), A.Nonempty →
        ((k : ℚ) - 1) / 2 * A.card <
          (((G.induce (S : Set V)).incidentEdges A).card : ℚ) := by
  classical
  have hd : ((k : ℚ) - 1) / 2 * Fintype.card V < (G.edgeSet.ncard : ℚ) := by
    linarith
  obtain ⟨S, hS, hden, hproper, hdeg, hmin, hconn, hinc⟩ :=
    G.exists_densityCritical_induce_spec (((k : ℚ) - 1) / 2) hd
  refine ⟨S, hS, ?_, ?_, hdeg, hmin, hconn, hinc⟩
  · linarith
  · intro X hX
    have h := hproper X hX
    linarith

/-- Adapter from the original rational edge bound with a margin of one.
No assertion about embedding the target tree is made. -/
theorem exists_densityCritical_of_original_bound (n k : ℕ) (G : SimpleGraph (Fin n))
    (hdensity : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ)) :
    ∃ S : Finset (Fin n), S.Nonempty ∧
      (G.induce (S : Set (Fin n))).IsDensityCritical (((k : ℚ) - 1) / 2) := by
  apply G.exists_densityCritical_induce
  simp only [Fintype.card_fin]
  linarith

end Erdos548

