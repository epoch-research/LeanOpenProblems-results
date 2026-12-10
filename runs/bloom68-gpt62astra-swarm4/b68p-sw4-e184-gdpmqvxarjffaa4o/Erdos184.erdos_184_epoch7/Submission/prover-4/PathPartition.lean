import Submission.PLSchedule
import Submission.PLSwitch
import Submission.PLTransfer
import Submission.Packet

/-!
# A path partition with at most three ends at each vertex

`EG.OpPath.ofWord` turns a scheduler word into a simple path in the complete graph,
preserving the ordered vertex list. `EG.pathPartition` discards the singleton words:
they contribute no edges but would otherwise be counted as paths.
-/

open SimpleGraph
open scoped BigOperators

universe u

namespace Erdos184.PL

variable {V : Type u} {G : SimpleGraph V} {x y : V}

/-- Reading the support of a walk as a word counts precisely its edges with multiplicity. -/
theorem ledges_support (w : G.Walk x y) : ledges w.support = (w.edges : Multiset (Sym2 V)) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [Walk.edges_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ← ih,
      Walk.support_cons, ← w.cons_tail_support]
    rfl

/-- The ends of a support word count the initial and final vertex, including both for a nil walk. -/
theorem lends_support (w : G.Walk x y) : lends w.support = {x} + {y} := by
  rw [lends, List.head?_eq_some_head w.support_ne_nil, List.getLast?_eq_some_getLast w.support_ne_nil,
    w.head_support, w.getLast_support]
  rfl

end Erdos184.PL

namespace EG

open Erdos184

namespace OpPath

variable {V : Type u}

/-- Read a nonempty nodup word as an oriented simple path, allowing singleton words. -/
def ofWord (p : List V) (hp : PL.valid p) : OpPath V where
  start := p.head hp.1
  stop := p.getLast hp.1
  walk := Walk.ofSupport p hp.1 (List.Pairwise.isChain hp.2)
  isPath := Walk.IsPath.mk' (by simpa only [Walk.support_ofSupport] using hp.2)

@[simp] theorem ofWord_start (p : List V) (hp : PL.valid p) :
    (ofWord p hp).start = p.head hp.1 := rfl

@[simp] theorem ofWord_stop (p : List V) (hp : PL.valid p) :
    (ofWord p hp).stop = p.getLast hp.1 := rfl

/-- The conversion preserves the vertex list in order, not just its multiset. -/
@[simp] theorem ofWord_support (p : List V) (hp : PL.valid p) :
    (ofWord p hp).walk.support = p := Walk.support_ofSupport ..

theorem ofWord_ledges (p : List V) (hp : PL.valid p) :
    PL.ledges p = ((ofWord p hp).walk.edges : Multiset (Sym2 V)) := by
  simpa only [ofWord_support] using PL.ledges_support (ofWord p hp).walk

theorem ofWord_lends (p : List V) (hp : PL.valid p) :
    PL.lends p = {(ofWord p hp).start} + {(ofWord p hp).stop} := by
  simpa only [ofWord_support] using PL.lends_support (ofWord p hp).walk

/-- A path containing an edge cannot have coincident ends. -/
theorem start_ne_stop_of_mem_edges (p : OpPath V) {e : Sym2 V} (he : e ∈ p.walk.edges) :
    p.start ≠ p.stop := fun h =>
  List.ne_nil_of_mem he (Walk.edges_eq_nil.mpr (p.isPath.nil_iff_eq.mpr h))

end OpPath

open scoped Classical in
/-- An edge partition into nontrivial oriented simple paths, with bounded endpoint incidence. -/
structure PathPartition {V : Type u} [Fintype V] (G : SimpleGraph V) where
  n : ℕ
  path : Fin n → OpPath V
  nontrivial : ∀ i, (path i).start ≠ (path i).stop
  count_le : n ≤ 2 * Fintype.card V
  edge_mem : ∀ e, e ∈ G.edgeSet ↔ ∃ i, e ∈ (path i).walk.edges
  edge_unique : ∀ {e i j}, e ∈ (path i).walk.edges → e ∈ (path j).walk.edges → i = j
  ends_le : ∀ v, (Finset.univ.filter (fun i : Fin n => (path i).start = v ∨ (path i).stop = v)).card ≤ 3

namespace PathPartition

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Each complete-graph path uses only edges of the graph being partitioned. -/
theorem edgeSubset (D : PathPartition G) (i : Fin D.n) : (D.path i).walk.edgeSet ⊆ G.edgeSet :=
  fun e he => (D.edge_mem e).2 ⟨i, he⟩

/-- A graph edge has a unique path index. -/
theorem existsUnique_path_of_mem (D : PathPartition G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! i, e ∈ (D.path i).walk.edges := by
  obtain ⟨i, hi⟩ := (D.edge_mem e).1 he
  exact ⟨i, hi, fun _ hj => D.edge_unique hj hi⟩

/-- The endpoint bound using a caller's own decision procedure for vertex equality. -/
theorem ends_le_of_decidableEq [DecidableEq V] (D : PathPartition G) (v : V) :
    (Finset.univ.filter (fun i : Fin D.n => (D.path i).start = v ∨ (D.path i).stop = v)).card ≤ 3 := by
  convert D.ends_le v using 2
  ext i
  simp

/-- If each selected index contributes at least one `a`, their number is bounded by the
multiplicity of `a` in the full family. The embedding accounts for any reindexing. -/
private theorem card_le_count_sum {I J A : Type*} [Fintype J] [DecidableEq A]
    (idx : I ↪ J) (s : Finset I) (f : J → Multiset A) (a : A)
    (h : ∀ i ∈ s, a ∈ f (idx i)) : s.card ≤ (∑ j, f j).count a := by
  calc
    s.card = ∑ _j ∈ s.map idx, 1 := by simp
    _ ≤ ∑ j ∈ s.map idx, (f j).count a := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact Multiset.count_pos.mpr (h i hi)
    _ ≤ (∑ j, f j).count a := by
      rw [Multiset.count_sum']
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

open scoped Classical in
/-- Package a scheduled family of words as a path partition. Only the indices of
nontrivial paths survive; the multiset hypotheses still refer to the original indices. -/
noncomputable def ofWords (G : SimpleGraph V) {n : ℕ} (F : Fin n → List V)
    (hF : ∀ i, PL.valid (F i)) (he : PL.sumEdges F = G.edgeFinset.val)
    (hc : ∀ v, (PL.sumEnds F).count v ≤ 3) : PathPartition G := by
  let p (i : Fin n) := OpPath.ofWord (F i) (hF i)
  have edges (i) : PL.ledges (F i) = ((p i).walk.edges : Multiset (Sym2 V)) :=
    OpPath.ofWord_ledges _ _
  have hE : (∑ i, ((p i).walk.edges : Multiset (Sym2 V))) = G.edgeFinset.val := by
    simpa only [PL.sumEdges, edges] using he
  have ends (i) : PL.lends (F i) = {(p i).start} + {(p i).stop} := OpPath.ofWord_lends _ _
  let I := {i : Fin n // (p i).start ≠ (p i).stop}
  let r := (Fintype.equivFin I).symm
  let idx : Fin (Fintype.card I) ↪ Fin n := r.toEmbedding.trans (Function.Embedding.subtype _)
  refine
    { n := Fintype.card I
      path := fun j => p (idx j)
      nontrivial := fun j => (r j).property
      count_le := ?_
      edge_mem := ?_
      edge_unique := ?_
      ends_le := ?_ }
  · -- Every original word, even a singleton, contributes exactly two ends.
    have h : n * 2 ≤ Fintype.card V * 3 := calc
      n * 2 = (PL.sumEnds F).card := by simp [PL.sumEnds, ends]
      _ = ∑ v : V, (PL.sumEnds F).count v :=
        (Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _).symm
      _ ≤ ∑ _v : V, 3 := Finset.sum_le_sum fun v _ => hc v
      _ = _ := by simp
    have hI : Fintype.card I ≤ n := by simpa using Fintype.card_le_of_embedding idx
    omega
  · intro e
    have hall : e ∈ G.edgeSet ↔ ∃ i, e ∈ (p i).walk.edges := by
      rw [← mem_edgeFinset, ← Finset.mem_val, ← hE]
      simp
    rw [hall]
    constructor
    · rintro ⟨i, hi⟩
      let a : I := ⟨i, (p i).start_ne_stop_of_mem_edges hi⟩
      refine ⟨r.symm a, ?_⟩
      change e ∈ (p (r (r.symm a)).val).walk.edges
      rw [r.apply_symm_apply a]
      exact hi
    · rintro ⟨j, hj⟩
      exact ⟨idx j, hj⟩
  · intro e j k hj hk
    let s := Finset.univ.filter (fun i => e ∈ (p (idx i)).walk.edges)
    have h := card_le_count_sum idx s (fun i => ((p i).walk.edges : Multiset (Sym2 V))) e
      (fun _ hi => (Finset.mem_filter.mp hi).2)
    rw [hE] at h
    apply Finset.card_le_one_iff.mp (h.trans (Multiset.nodup_iff_count_le_one.mp G.edgeFinset.nodup e))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  · intro v
    refine (card_le_count_sum idx _ (fun i => PL.lends (F i)) v ?_).trans (hc v)
    intro j hj
    simpa only [ends, Multiset.mem_add, Multiset.mem_singleton, eq_comm] using
      (Finset.mem_filter.mp hj).2

end PathPartition

variable {V : Type u} [Fintype V]

/-- Every finite simple graph admits a path partition with at most three ends per vertex. -/
theorem nonempty_pathPartition (G : SimpleGraph V) : Nonempty (PathPartition G) := by
  obtain ⟨n, F, hF, he, hc⟩ :=
    PL.exists_family_of_transfer (PL.transferProperty_of_hasSwitch PL.hasSwitch) G
  exact ⟨PathPartition.ofWords G F hF he hc⟩

/-- A bounded-end path partition of the given finite simple graph. -/
noncomputable def pathPartition (G : SimpleGraph V) : PathPartition G :=
  Classical.choice (nonempty_pathPartition G)

end EG

-- Transitive axiom audit, including the word conversion and switch/transfer/schedule proofs.
/-- info: 'EG.pathPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.pathPartition
