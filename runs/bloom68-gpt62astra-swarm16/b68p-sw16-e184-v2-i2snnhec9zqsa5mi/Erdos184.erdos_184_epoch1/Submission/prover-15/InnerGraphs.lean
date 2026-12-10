import Submission.Bridges
import Submission.PackedPath

/-! # Splitting the edges inside a target set

On the target set `A`, split the edges of `G` according to whether their
endpoint labels lie in the same connected component of the strong bridge graph.
The graphs keep the vertex type `V`; all vertices outside `A` are isolated.
-/

namespace Erdos184.Inner
open SimpleGraph

variable {V I : Type*} (G : SimpleGraph V) (U : Finset V) (label : V → I) (T : ℕ) (A : Finset V)

/-- Edges inside `A` whose endpoint labels are in the same strong component. -/
def strongInside : SimpleGraph V where
  Adj x y := x ∈ A ∧ y ∈ A ∧ G.Adj x y ∧ (Bridge.strong G U label T).Reachable (label x) (label y)
  symm.symm {_ _} h := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  loopless.irrefl _ h := h.2.2.1.ne rfl

/-- Edges inside `A` crossing between different strong components. -/
def weakInside : SimpleGraph V where
  Adj x y := x ∈ A ∧ y ∈ A ∧ G.Adj x y ∧ ¬(Bridge.strong G U label T).Reachable (label x) (label y)
  symm.symm {_ _} h := ⟨h.2.1, h.1, h.2.2.1.symm, fun hr ↦ h.2.2.2 hr.symm⟩
  loopless.irrefl _ h := h.2.2.1.ne rfl

variable {G U label T A} in
@[simp] lemma strongInside_adj {x y : V} : (strongInside G U label T A).Adj x y ↔
    x ∈ A ∧ y ∈ A ∧ G.Adj x y ∧ (Bridge.strong G U label T).Reachable (label x) (label y) :=
  Iff.rfl

variable {G U label T A} in
@[simp] lemma weakInside_adj {x y : V} : (weakInside G U label T A).Adj x y ↔
    x ∈ A ∧ y ∈ A ∧ G.Adj x y ∧ ¬(Bridge.strong G U label T).Reachable (label x) (label y) :=
  Iff.rfl

lemma strongInside_le : strongInside G U label T A ≤ G := fun _ _ h ↦ h.2.2.1

lemma weakInside_le : weakInside G U label T A ≤ G := fun _ _ h ↦ h.2.2.1

lemma inside_disjoint : Disjoint (strongInside G U label T A).edgeSet (weakInside G U label T A).edgeSet :=
  disjoint_edgeSet.mpr <| SimpleGraph.disjoint_left.mpr fun _ _ hs hw ↦ hw.2.2.2 hs.2.2.2

lemma inside_cover {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : G.Adj x y) :
    (strongInside G U label T A).Adj x y ∨ (weakInside G U label T A).Adj x y := by
  by_cases hr : (Bridge.strong G U label T).Reachable (label x) (label y)
  · exact Or.inl ⟨hx, hy, hxy, hr⟩
  · exact Or.inr ⟨hx, hy, hxy, hr⟩

lemma weakInside_le_weak (hAU : A ⊆ U) : weakInside G U label T A ≤ Bridge.weak G U label T :=
  fun _ _ h ↦ ⟨hAU h.1, hAU h.2.1, h.2.2⟩

open scoped Classical in
lemma weakInside_card [Fintype V] [Fintype I] (hAU : A ⊆ U) :
    (weakInside G U label T A).edgeFinset.card ≤ Fintype.card I ^ 2 * T := by
  have hcard := Finset.card_le_card (edgeFinset_mono (weakInside_le_weak G U label T A hAU))
  have hbound := Bridge.twice_card_weak_le G U label T
  omega

open scoped Classical in
lemma weakInside_degree [Fintype V] (hAU : A ⊆ U) {Δ : ℕ}
    (hΔ : ∀ v ∈ A, (Bridge.weak G U label T).degree v < Δ) (v : V) :
    (weakInside G U label T A).degree v ≤ Δ := by
  by_cases hv : v ∈ A
  · exact (degree_le_of_le (weakInside_le_weak G U label T A hAU)).trans (hΔ v hv).le
  · have hz : (weakInside G U label T A).IsIsolated v := fun _ h ↦ hv h.1
    rw [hz.degree_eq_zero]
    exact Nat.zero_le _

variable {G U label T A}

/-- The positive length in `PackedPath` ensures even its endpoints are incident
with edges: this rules out trivial paths at isolated vertices outside `A`. -/
private lemma packed_support_of_adj_mem {H : SimpleGraph V} (p : PackedPath H)
    (ha : ∀ {x y}, H.Adj x y → x ∈ A) (v : V) (hv : v ∈ p.walk.support) : v ∈ A := by
  obtain ⟨e, he, hve⟩ :=
    (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_iff_lt_length.mpr p.pos)).mp hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact ha (p.walk.adj_of_mem_edges he)

lemma strongInside_support (p : PackedPath (strongInside G U label T A)) :
    ∀ v ∈ p.walk.support, v ∈ A := packed_support_of_adj_mem p (fun h ↦ h.1)

lemma weakInside_support (p : PackedPath (weakInside G U label T A)) :
    ∀ v ∈ p.walk.support, v ∈ A := packed_support_of_adj_mem p (fun h ↦ h.1)

lemma strongInside_walk_reachable {x y : V} (w : (strongInside G U label T A).Walk x y) :
    (Bridge.strong G U label T).Reachable (label x) (label y) := by
  induction w with
  | nil => exact Reachable.rfl
  | cons h _ ih => exact h.2.2.2.trans ih

lemma strongInside_reachable (p : PackedPath (strongInside G U label T A)) :
    (Bridge.strong G U label T).Reachable (label p.src) (label p.dst) :=
  strongInside_walk_reachable p.walk

variable {H : SimpleGraph V}

/-- Transport a packed path along graph inclusion, with unchanged endpoints. -/
def promote (h : H ≤ G) (p : PackedPath H) : PackedPath G where
  src := p.src
  dst := p.dst
  walk := p.walk.mapLe h
  isPath := (Walk.isPath_mapLe h).mpr p.isPath
  pos := by rw [Walk.length_mapLe]; exact p.pos

@[simp] lemma promote_src (h : H ≤ G) (p : PackedPath H) : (promote h p).src = p.src := rfl
@[simp] lemma promote_dst (h : H ≤ G) (p : PackedPath H) : (promote h p).dst = p.dst := rfl
@[simp] lemma promote_walk (h : H ≤ G) (p : PackedPath H) :
    (promote h p).walk = p.walk.mapLe h := rfl

@[simp] lemma promote_support (h : H ≤ G) (p : PackedPath H) :
    (promote h p).walk.support = p.walk.support := Walk.support_mapLe_eq_support h p.walk

@[simp] lemma promote_edgeSet (h : H ≤ G) (p : PackedPath H) :
    (promote h p).walk.edgeSet = p.walk.edgeSet := Walk.edgeSet_mapLe_eq_edgeSet h p.walk

@[simp] lemma promote_edges (h : H ≤ G) (p : PackedPath H) :
    (promote h p).walk.edges = p.walk.edges := Walk.edges_mapLe_eq_edges h p.walk

@[simp] lemma promote_length (h : H ≤ G) (p : PackedPath H) :
    (promote h p).walk.length = p.walk.length := Walk.length_mapLe h p.walk

end Erdos184.Inner
