import Submission.FormalSplit
import FormalConjecturesUtil

/-!
# From edge-successor orbits to a graph cycle decomposition

The edges of a simple graph `G` are elements of the subtype `G.edgeSet`.
`orbitSubgraph G τ q` uses precisely the edges in the orbit `q` of `τ` and
only their endpoints. The construction does not need a vertex coloring.

* `exists_decomposition` uses an orientation and injectivity of sources within
  each orbit; `exists_decomposition_of_dst` uses targets instead.
* `exists_decomposition_of_formalSplit` takes the `Follows` and `Simple`
  proofs returned by `FormalSplit` directly.
* In fact the witness `orbitFamily G τ` has cardinality exactly `orbitCount τ`.

The extraction theorems take finiteness of the edge type and local-finiteness
instances for subgraphs. Both are inferred on a `Fintype V` with `classical`.
This way the degree statement uses the caller's neighbor-set instances.
-/

namespace FormalOrbitGraph

open Equiv Equiv.Perm SimpleGraph FormalSplit

variable {E V : Type*}

/-- The quotient class of an edge under the successor permutation. -/
abbrev orbitOf (τ : Perm E) (e : E) : Orbits τ := Quotient.mk (SameCycle.setoid τ) e

@[simp] theorem orbitOf_apply (τ : Perm E) (e : E) : orbitOf τ (τ e) = orbitOf τ e :=
  Quotient.sound (s := SameCycle.setoid τ) (SameCycle.rfl.apply_left)

@[simp] theorem orbitOf_symm_apply (τ : Perm E) (e : E) : orbitOf τ (τ.symm e) = orbitOf τ e :=
  Quotient.sound (s := SameCycle.setoid τ) (SameCycle.rfl.symm_apply_left)

/-- The subgraph consisting of the edges of `q` together with their endpoints. -/
def orbitSubgraph (G : SimpleGraph V) (τ : Perm G.edgeSet) (q : Orbits τ) : G.Subgraph where
  verts := {v | ∃ e : G.edgeSet, orbitOf τ e = q ∧ v ∈ e.val}
  Adj v w := ∃ e : G.edgeSet, orbitOf τ e = q ∧ e.val = s(v, w)
  adj_sub := by
    rintro v w ⟨e, _, h⟩
    exact G.mem_edgeSet.mp (h ▸ e.property)
  edge_vert := by
    rintro v w ⟨e, he, h⟩
    exact ⟨e, he, h ▸ Sym2.mem_mk_left v w⟩
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.trans Sym2.eq_swap⟩⟩

section Orbit

variable {G : SimpleGraph V} {τ : Perm G.edgeSet} {q : Orbits τ}

/-- Edge-set membership does not depend on an orientation or orbit representative. -/
theorem mem_orbitSubgraph_edgeSet {a : Sym2 V} :
    a ∈ (orbitSubgraph G τ q).edgeSet ↔ ∃ e : G.edgeSet, orbitOf τ e = q ∧ e.val = a := by
  induction a using Sym2.ind with | h v w => rfl

@[simp] theorem coe_mem_orbitSubgraph_edgeSet (e : G.edgeSet) :
    e.val ∈ (orbitSubgraph G τ q).edgeSet ↔ orbitOf τ e = q := by
  rw [mem_orbitSubgraph_edgeSet]
  exact ⟨fun ⟨i, hi, he⟩ => (Subtype.ext he : i = e) ▸ hi, fun h => ⟨e, h, rfl⟩⟩

variable {src dst : G.edgeSet → V}
variable (hEdge : ∀ e : G.edgeSet, s(src e, dst e) = e.val)
variable (hFollow : ∀ e, src (τ e) = dst e)

include hEdge

private theorem oriented_adj (e : G.edgeSet) (he : orbitOf τ e = q) :
    (orbitSubgraph G τ q).Adj (src e) (dst e) := ⟨e, he, (hEdge e).symm⟩

include hFollow

/-- Each incident vertex is the source of some edge of this orbit. -/
theorem exists_src_of_mem_verts {v : V} (hv : v ∈ (orbitSubgraph G τ q).verts) :
    ∃ e : G.edgeSet, orbitOf τ e = q ∧ src e = v := by
  obtain ⟨i, hi, h⟩ := hv
  rw [← hEdge i, Sym2.mem_iff] at h
  rcases h with h | h
  · exact ⟨i, hi, h.symm⟩
  · exact ⟨τ i, (orbitOf_apply τ i).trans hi, (hFollow i).trans h.symm⟩

/-- Following the successor from any edge reaches the whole finite orbit. -/
theorem orbitSubgraph_connected [Finite G.edgeSet] (q : Orbits τ) :
    (orbitSubgraph G τ q).coe.Connected := by
  let H := orbitSubgraph G τ q
  let vert (e : G.edgeSet) (he : orbitOf τ e = q) : H.verts :=
    ⟨src e, (oriented_adj hEdge e he).fst_mem⟩
  obtain ⟨i, hi⟩ := Quotient.mk_surjective (s := SameCycle.setoid τ) q
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨vert i hi, fun v => ?_⟩
  obtain ⟨j, hj, hjv⟩ := exists_src_of_mem_verts hEdge hFollow v.property
  let p (e : G.edgeSet) := ∀ he : orbitOf τ e = q, H.coe.Reachable (vert i hi) (vert e he)
  have step (e : G.edgeSet) (h : p e) : p (τ e) := by
    intro he'
    have he := (orbitOf_apply τ e).symm.trans he'
    apply (h he).trans
    apply SimpleGraph.Adj.reachable
    change H.Adj (src e) (src (τ e))
    rw [hFollow]
    exact oriented_adj hEdge e he
  have hcycle : τ.SameCycle i j := Quotient.exact (s := SameCycle.setoid τ) (hi.trans hj.symm)
  have hr := of_forward_closed (p := p) step hcycle (fun _ => .rfl) hj
  exact (Subtype.ext hjv : vert j hj = v) ▸ hr

variable (hSrc : ∀ ⦃i j : G.edgeSet⦄, τ.SameCycle i j → src i = src j → i = j)

private theorem pred_ne (e : G.edgeSet) : e.val ≠ (τ.symm e).val := by
  intro he
  have hp : dst (τ.symm e) = src e := by simpa using (hFollow (τ.symm e)).symm
  have hloop := (congrArg dst (Subtype.ext he : e = τ.symm e)).trans hp
  exact (oriented_adj (τ := τ) hEdge e rfl).ne hloop.symm

include hSrc

/-- At the source of `e`, the only incident orbit edges are `e` and its predecessor. -/
theorem orbitSubgraph_incidenceSet (e : G.edgeSet) (he : orbitOf τ e = q) :
    (orbitSubgraph G τ q).spanningCoe.incidenceSet (src e) = {e.val, (τ.symm e).val} := by
  ext a
  change (a ∈ (orbitSubgraph G τ q).edgeSet ∧ src e ∈ a) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, hv⟩
    obtain ⟨i, hi, rfl⟩ := mem_orbitSubgraph_edgeSet.mp ha
    have hc : τ.SameCycle i e := Quotient.exact (s := SameCycle.setoid τ) (hi.trans he.symm)
    rw [← hEdge i, Sym2.mem_iff] at hv
    rcases hv with hs | hd
    · exact Or.inl (congrArg Subtype.val (hSrc hc hs.symm))
    · have hj : τ i = e := hSrc hc.apply_left ((hFollow i).trans hd.symm)
      exact Or.inr (congrArg Subtype.val (by simpa using congrArg τ.symm hj : i = τ.symm e))
  · rintro (rfl | rfl)
    · refine ⟨(coe_mem_orbitSubgraph_edgeSet e).mpr he, ?_⟩
      rw [← hEdge e]
      exact Sym2.mem_mk_left ..
    · refine ⟨(coe_mem_orbitSubgraph_edgeSet _).mpr ((orbitOf_symm_apply τ e).trans he), ?_⟩
      rw [← hEdge (τ.symm e), ← hFollow (τ.symm e), apply_symm_apply]
      exact Sym2.mem_mk_right ..

/-- Counting the two distinct incident undirected edges gives degree two. -/
theorem orbitSubgraph_regular (q : Orbits τ) [(orbitSubgraph G τ q).coe.LocallyFinite] :
    (orbitSubgraph G τ q).coe.IsRegularOfDegree 2 := by
  classical
  let H := orbitSubgraph G τ q
  intro v
  obtain ⟨e, he, hv⟩ := exists_src_of_mem_verts hEdge hFollow v.property
  calc
    H.coe.degree v = Nat.card (H.coe.neighborSet v) := by
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    _ = Nat.card (H.spanningCoe.incidenceSet v) := Nat.card_congr
      ((Subgraph.coeNeighborSetEquiv v).trans (H.spanningCoe.incidenceSetEquivNeighborSet v).symm)
    _ = (H.spanningCoe.incidenceSet v).ncard := Nat.card_coe_set_eq _
    _ = 2 := by
      rw [← hv, orbitSubgraph_incidenceSet hEdge hFollow hSrc e he,
        Set.ncard_pair (pred_ne hEdge hFollow e)]

end Orbit

/-- Different edge orbits define different subgraphs: any representative edge
recovers the index of the subgraph containing it. -/
theorem orbitSubgraph_injective (G : SimpleGraph V) (τ : Perm G.edgeSet) :
    Function.Injective (orbitSubgraph G τ) := by
  intro q r h
  obtain ⟨e, he⟩ := Quotient.mk_surjective (s := SameCycle.setoid τ) q
  have hx : e.val ∈ (orbitSubgraph G τ q).edgeSet := (coe_mem_orbitSubgraph_edgeSet e).2 he
  rw [h] at hx
  exact he.symm.trans ((coe_mem_orbitSubgraph_edgeSet e).1 hx)

/-- The finite family containing one subgraph for each orbit, including no
subgraphs at all when the edge type is empty. -/
noncomputable def orbitFamily (G : SimpleGraph V) (τ : Perm G.edgeSet) [Finite G.edgeSet] :
    Finset G.Subgraph := by
  letI := Fintype.ofFinite (Orbits τ)
  exact Finset.univ.map ⟨orbitSubgraph G τ, orbitSubgraph_injective G τ⟩

section Family

variable {G : SimpleGraph V} {τ : Perm G.edgeSet} [Finite G.edgeSet]

theorem mem_orbitFamily {H : G.Subgraph} :
    H ∈ orbitFamily G τ ↔ ∃ q, orbitSubgraph G τ q = H := by
  simp [orbitFamily]

/-- No orbit is lost in passing to a `Finset` of undirected subgraphs. -/
@[simp] theorem card_orbitFamily (G : SimpleGraph V) (τ : Perm G.edgeSet) [Finite G.edgeSet] :
    (orbitFamily G τ).card = orbitCount τ := by
  let := Fintype.ofFinite (Orbits τ)
  simp [orbitFamily, orbitCount, Nat.card_eq_fintype_card]

/-- For any permutation, the orbit subgraphs partition the graph's edge set.
It is their *cycle* properties that require a suitable directed threading. -/
theorem isDecomposition_orbitFamily (G : SimpleGraph V) (τ : Perm G.edgeSet) [Finite G.edgeSet] :
    G.IsDecomposition (orbitFamily G τ) := by
  constructor
  · intro H hH K hK hne
    obtain ⟨q, rfl⟩ := mem_orbitFamily.mp hH
    obtain ⟨r, rfl⟩ := mem_orbitFamily.mp hK
    apply Set.disjoint_left.mpr
    intro a hq hr
    let e : G.edgeSet := ⟨a, (orbitSubgraph G τ q).edgeSet_subset hq⟩
    have h₁ := (coe_mem_orbitSubgraph_edgeSet e).1 hq
    have h₂ := (coe_mem_orbitSubgraph_edgeSet e).1 hr
    exact hne (congrArg (orbitSubgraph G τ) (h₁.symm.trans h₂))
  · ext a
    constructor
    · intro h
      obtain ⟨H, _, hH⟩ := Set.mem_iUnion₂.mp h
      exact H.edgeSet_subset hH
    · intro ha
      let e : G.edgeSet := ⟨a, ha⟩
      exact Set.mem_iUnion₂.mpr ⟨orbitSubgraph G τ (orbitOf τ e), mem_orbitFamily.mpr ⟨_, rfl⟩,
        (coe_mem_orbitSubgraph_edgeSet e).2 rfl⟩

end Family

/-- Transport a degree-regularity proof between two ways of enumerating the
same finite neighbor sets (for example after unfolding a cycle predicate). -/
theorem isRegularOfDegree_changeInstance {G : SimpleGraph V} {i j : G.LocallyFinite} {d : ℕ}
    (h : @SimpleGraph.IsRegularOfDegree _ G i d) : @SimpleGraph.IsRegularOfDegree _ G j d :=
  Subsingleton.elim i j ▸ h

section Extraction

variable (G : SimpleGraph V) [Finite G.edgeSet] [∀ H : G.Subgraph, H.coe.LocallyFinite]
variable (src dst : G.edgeSet → V) (τ : Perm G.edgeSet)

/-- An endpoint-preserving successor that is vertex-simple on each orbit gives
a decomposition into connected, 2-regular subgraphs. No bipartition is used. -/
theorem exists_decomposition (hEdge : ∀ e : G.edgeSet, s(src e, dst e) = e.val)
    (hFollow : ∀ e, src (τ e) = dst e)
    (hSrc : ∀ ⦃i j : G.edgeSet⦄, τ.SameCycle i j → src i = src j → i = j) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition D ∧ D.card ≤ orbitCount τ := by
  refine ⟨orbitFamily G τ, ?_, isDecomposition_orbitFamily G τ, (card_orbitFamily G τ).le⟩
  intro H hH
  obtain ⟨q, rfl⟩ := mem_orbitFamily.mp hH
  exact ⟨orbitSubgraph_connected hEdge hFollow q, orbitSubgraph_regular hEdge hFollow hSrc q⟩

/-- Target simplicity is an equivalent input: predecessors turn equal sources
into equal targets in the same orbit. -/
theorem exists_decomposition_of_dst (hEdge : ∀ e : G.edgeSet, s(src e, dst e) = e.val)
    (hFollow : ∀ e, src (τ e) = dst e)
    (hDst : ∀ ⦃i j : G.edgeSet⦄, τ.SameCycle i j → dst i = dst j → i = j) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition D ∧ D.card ≤ orbitCount τ := by
  apply exists_decomposition G src dst τ hEdge hFollow
  intro i j hc h
  apply τ.symm.injective
  apply hDst hc.symm_apply_left.symm_apply_right
  rwa [← hFollow (τ.symm i), ← hFollow (τ.symm j), apply_symm_apply, apply_symm_apply]

/-- Direct interface for the final permutation returned by
`FormalSplit.Edges.exists_simple_of_budgets` or `FormalSplit.Edges.exists_simple_le_twice`. -/
theorem exists_decomposition_of_formalSplit (X : FormalSplit.Edges G.edgeSet V)
    (hEdge : ∀ e : G.edgeSet, s(X.src e, X.dst e) = e.val)
    (hf : X.Follows τ) (hs : X.Simple τ) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition D ∧ D.card ≤ orbitCount τ :=
  exists_decomposition_of_dst G X.src X.dst τ hEdge hf hs

end Extraction

end FormalOrbitGraph
