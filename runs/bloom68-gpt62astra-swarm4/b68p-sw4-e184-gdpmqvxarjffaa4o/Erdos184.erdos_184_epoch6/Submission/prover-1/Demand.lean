import Submission.Piece

/-! # Nonempty simple path demands for cycle assembly -/

namespace EG184

open SimpleGraph
open scoped Classical

/-- A simple path with two distinct named ports. -/
structure Demand {V : Type*} (G : SimpleGraph V) where
  a : V
  b : V
  walk : G.Walk a b
  simple : walk.IsPath
  ne : a ≠ b

namespace Demand

variable {V : Type*} {G : SimpleGraph V}

noncomputable def edges (p : Demand G) : Finset (Sym2 V) := p.walk.edges.toFinset
noncomputable def verts (p : Demand G) : Finset V := p.walk.support.toFinset

def rev (p : Demand G) : Demand G :=
  ⟨p.b, p.a, p.walk.reverse, p.simple.reverse, p.ne.symm⟩

def single {a b : V} (h : G.Adj a b) : Demand G := ⟨a, b, h.toWalk, h.isPath_toWalk, h.ne⟩

@[simp] theorem edges_single {a b : V} (h : G.Adj a b) : (single h).edges = {s(a,b)} := by
  ext; simp [single, edges]
@[simp] theorem verts_single {a b : V} (h : G.Adj a b) : (single h).verts = {a,b} := by
  ext; simp [single, verts]
@[simp] theorem edges_rev (p : Demand G) : p.rev.edges = p.edges := by ext; simp [rev, edges]
@[simp] theorem verts_rev (p : Demand G) : p.rev.verts = p.verts := by ext; simp [rev, verts]
@[simp] theorem mem_verts (p : Demand G) {x : V} : x ∈ p.verts ↔ x ∈ p.walk.support := by
  simp [verts]
@[simp] theorem mem_edges (p : Demand G) {x : Sym2 V} : x ∈ p.edges ↔ x ∈ p.walk.edges := by
  simp [edges]

theorem mem_verts_iff (p : Demand G) {x : V} : x ∈ p.verts ↔ ∃ e ∈ p.edges, x ∈ e := by
  simpa using Walk.mem_support_iff_exists_mem_edges_of_not_nil (p := p.walk) (Walk.not_nil_of_ne p.ne) (w := x)

end Demand

variable {V : Type*} {G : SimpleGraph V}

/-- Exact edge coverage of a list of demand paths. -/
noncomputable def demandCover (P : List (Demand G)) : Finset (Sym2 V) := P.toFinset.biUnion Demand.edges

def DemandPack (P : List (Demand G)) : Prop := P.Pairwise (fun p q => Disjoint p.edges q.edges)

def DisjointBatch (P : List (Demand G)) : Prop := P.Pairwise (fun p q => Disjoint p.verts q.verts)

@[simp] theorem mem_demandCover {P : List (Demand G)} {e : Sym2 V} :
    e ∈ demandCover P ↔ ∃ p ∈ P, e ∈ p.edges := by simp [demandCover]
@[simp] theorem demandCover_nil : demandCover ([] : List (Demand G)) = ∅ := by ext; simp
@[simp] theorem demandCover_cons (p : Demand G) (P : List (Demand G)) :
    demandCover (p :: P) = p.edges ∪ demandCover P := by ext; simp
@[simp] theorem demandCover_append (P Q : List (Demand G)) :
    demandCover (P ++ Q) = demandCover P ∪ demandCover Q := by ext; simp; grind
@[simp] theorem demandPack_nil : DemandPack ([] : List (Demand G)) := .nil
@[simp] theorem demandPack_cons {p : Demand G} {P : List (Demand G)} :
    DemandPack (p :: P) ↔ Disjoint p.edges (demandCover P) ∧ DemandPack P := by
  simp only [DemandPack, List.pairwise_cons, Finset.disjoint_left, mem_demandCover]; grind
@[simp] theorem demandPack_append {P Q : List (Demand G)} :
    DemandPack (P ++ Q) ↔ DemandPack P ∧ DemandPack Q ∧ Disjoint (demandCover P) (demandCover Q) := by
  simp only [DemandPack, List.pairwise_append, Finset.disjoint_left, mem_demandCover]; grind

/-- Break a cycle at its first edge, representing it by two simple, nonempty paths. -/
theorem Piece.exists_demands (p : Piece G) : ∃ P : List (Demand G),
    DemandPack P ∧ demandCover P = p.edges ∧ P.length ≤ 2 := by
  cases p with
  | single h => exact ⟨[Demand.single h], by simp, by simp, by simp⟩
  | cycle w hc =>
    cases w with
    | nil => exact (Walk.not_isCycle_nil hc).elim
    | @cons a b _ h w =>
      obtain ⟨hw, he⟩ := (Walk.cons_isCycle_iff w h).mp hc
      let q : Demand G := ⟨_,_,w,hw,h.ne.symm⟩
      refine ⟨[Demand.single h,q], ?_, ?_, by simp⟩
      · simpa [q] using he
      · simp only [demandCover_cons, demandCover_nil, Finset.union_empty, Demand.edges_single,
          Piece.edges_cycle, Walk.edges_cons, List.toFinset_cons, Finset.singleton_union]
        rfl

theorem pack_to_demands (L : List (Piece G)) (hp : IsPack L) : ∃ P : List (Demand G),
    DemandPack P ∧ demandCover P = covered L ∧ P.length ≤ 2*L.length := by
  induction L with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons p L ih =>
    obtain ⟨hd,hL⟩ := isPack_cons.mp hp
    obtain ⟨A, ha, he, hn⟩ := p.exists_demands
    obtain ⟨B, hb, hf, hm⟩ := ih hL
    refine ⟨A ++ B, demandPack_append.mpr ⟨ha,hb, by simpa [he,hf] using hd⟩,
      by simp [he,hf], ?_⟩
    simpa only [List.length_append, List.length_cons] using (by omega : A.length+B.length ≤2*(L.length+1))

end EG184
