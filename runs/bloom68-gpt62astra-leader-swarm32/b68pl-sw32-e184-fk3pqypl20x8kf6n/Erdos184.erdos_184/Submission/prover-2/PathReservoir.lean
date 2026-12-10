import Submission.NestedPathPartition

/-! # Closing the paths complementary to a vertex reservoir -/

open SimpleGraph
namespace Erdos184.PathTools
open scoped Classical

universe u v
variable {V : Type u} {V' : Type v} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Forget a vertex restriction while preserving path simplicity. -/
def PathPiece.map (p : PathPiece G) (f : G ↪g G') : PathPiece G' :=
  ⟨f p.st,f p.en,p.walk.map f.toHom,p.simple.map f.injective,
    fun h => p.nonnil (by simpa using h)⟩

theorem PathPiece.ne (p : PathPiece G) : p.st ≠ p.en := fun h => p.nonnil (p.simple.nil_iff_eq.mpr h)

/-- The paths demanding routers for a single reservoir `U`. -/
structure OutsidePaths [Fintype V] (G : SimpleGraph V) (U : Finset V) where
  N : ℕ
  P : Fin N → PathPiece G
  size_le : N ≤ 3 * Fintype.card V
  avoids : ∀ i v, v ∈ (P i).walk.support → v ∉ U
  disj : Pairwise (fun i j => Disjoint (P i).walk.edgeSet (P j).walk.edgeSet)
  cover {x y : V} : x ∉ U → y ∉ U → G.Adj x y → ∃ i, s(x,y) ∈ (P i).walk.edgeSet
  load : ∀ v : V, (Finset.univ.filter (fun i => (P i).st = v)).card +
    (Finset.univ.filter (fun i => (P i).en = v)).card ≤ 6

/-- Apply the nested-path lemma to the induced graph on the outside vertices only. -/
theorem exists_outside_paths [Fintype V] (G : SimpleGraph V) (U : Finset V) : Nonempty (OutsidePaths G U) := by
  classical
  let Y : Set V := (U:Set V)ᶜ
  let f : (G.induce Y) ↪g G := Embedding.induce Y
  obtain ⟨N,p,hn,he,hv⟩ := exists_bounded_path_partition (G.induce Y)
  let P (i : Fin N) := (p i).map f
  have ha : Fintype.card Y ≤ Fintype.card V := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine ⟨⟨N,P,by omega,?_,?_,?_,?_⟩⟩
  · intro i x hx
    change x ∈ ((p i).walk.map f.toHom).support at hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    exact a.2
  · intro i j hij
    change Disjoint ((p i).walk.map f.toHom).edgeSet ((p j).walk.map f.toHom).edgeSet
    rw [Walk.edgeSet_map, Walk.edgeSet_map, Set.disjoint_left]
    rintro e ⟨a,ha,hae⟩ ⟨b,hb,hbe⟩
    have hba : b = a := Sym2.map.injective f.injective (hbe.trans hae.symm)
    subst b
    exact hij ((he ⟨a,(p i).walk.edges_subset_edgeSet ha⟩).unique ha hb)
  · intro x y hx hy hxy
    let a : Y := ⟨x,hx⟩
    let b : Y := ⟨y,hy⟩
    have hab : s(a,b) ∈ (G.induce Y).edgeSet := hxy
    obtain ⟨i,hi,_⟩ := he ⟨s(a,b),hab⟩
    refine ⟨i,?_⟩
    change s(x,y) ∈ ((p i).walk.map f.toHom).edgeSet
    rw [Walk.edgeSet_map]
    exact ⟨s(a,b),hi,rfl⟩
  · intro v
    by_cases h : v∉U
    · let a : Y := ⟨v,h⟩
      have h1 (i : Fin N) : (P i).st = v ↔ (p i).st = a := by
        constructor
        · exact fun e => Subtype.ext e
        · exact fun e => congrArg (fun z : Y => z.val) e
      have h2 (i : Fin N) : (P i).en = v ↔ (p i).en = a := by
        constructor
        · exact fun e => Subtype.ext e
        · exact fun e => congrArg (fun z : Y => z.val) e
      convert hv a using 3 <;> ext i <;> simp only [Finset.mem_filter, Finset.mem_univ,true_and] <;> first | exact h1 i | exact h2 i
    · have hst (i : Fin N) : (P i).st ≠ v := by rintro rfl; exact h (p i).st.2
      have hen (i : Fin N) : (P i).en ≠ v := by rintro rfl; exact h (p i).en.2
      simp [hst,hen]

namespace OutsidePaths

variable [Fintype V] {U : Finset V} (A : OutsidePaths G U)

/-- Certificate from a reservoir router: each return path is nontrivial through the reservoir,
its non-endpoint vertices lie there, and the certificates are edge-disjoint. -/
structure Routings where
  q : ∀ i, G.Walk (A.P i).en (A.P i).st
  simple : ∀ i, (q i).IsPath
  len : ∀ i, 1 < (q i).length
  internal : ∀ i v, v ∈ (q i).support → v ≠ (A.P i).en → v ≠ (A.P i).st → v ∈ U
  disj : Pairwise (fun i j => Disjoint (q i).edgeSet (q j).edgeSet)

omit [Fintype V] in
private theorem path_start_not_in_tail {x y : V} (p : G.Walk x y) (hp : p.IsPath) : x ∉ p.support.tail := by
  have hn := hp.support_nodup
  rw [← Walk.cons_tail_support p,List.nodup_cons] at hn
  exact hn.1

private theorem tails_disjoint (R : A.Routings) (i : Fin A.N) :
    (A.P i).walk.support.tail.Disjoint (R.q i).support.tail := by
  intro x hx hx'
  apply A.avoids i x (List.tail_subset _ hx)
  apply R.internal i x (List.tail_subset _ hx')
  · rintro rfl; exact path_start_not_in_tail _ (R.simple i) hx'
  · rintro rfl; exact path_start_not_in_tail _ (A.P i).simple hx

/-- The cycle closing the `i`-th outside path. -/
def cycle (R : A.Routings) (i : Fin A.N) : Cycle G :=
  { base := (A.P i).st
    walk := (A.P i).walk.append (R.q i)
    isCycle := (A.P i).simple.isCycle_append (R.simple i) (A.tails_disjoint R i) (Or.inr (R.len i)) }

@[simp] theorem cycle_edgeSet (R : A.Routings) (i : Fin A.N) : (A.cycle R i).walk.edgeSet =
    (A.P i).walk.edgeSet ∪ (R.q i).edgeSet := Walk.edgeSet_append ..

/-- Every edge of any routed return path is incident to the reservoir. -/
theorem route_touches (R : A.Routings) (i : Fin A.N) {a b : V} (hab : s(a,b) ∈ (R.q i).edgeSet) :
    a ∈ U ∨ b ∈ U := by
  by_contra! h
  have ha := (R.q i).fst_mem_support_of_mem_edges hab
  have hb := (R.q i).snd_mem_support_of_mem_edges hab
  have hua : a = (A.P i).en ∨ a = (A.P i).st := by by_contra! hc; exact h.1 (R.internal _ _ ha hc.1 hc.2)
  have hub : b = (A.P i).en ∨ b = (A.P i).st := by by_contra! hc; exact h.2 (R.internal _ _ hb hc.1 hc.2)
  have hne := ((R.q i).adj_of_mem_edges hab).ne
  have : s((A.P i).en,(A.P i).st) ∈ (R.q i).edges := by
    rcases hua with ea|ea <;> rcases hub with eb|eb <;> subst a <;> subst b
    all_goals first | exact hab | exact Sym2.eq_swap ▸ hab | contradiction
  have h1 := (R.simple i).length_eq_one_of_mem_edges this
  have h2 := R.len i
  omega

private theorem path_route_disjoint (R : A.Routings) (i j : Fin A.N) :
    Disjoint (A.P i).walk.edgeSet (R.q j).edgeSet := by
  rw [Set.disjoint_left]; rintro ⟨x,y⟩ he hf
  rcases A.route_touches R j hf with hx|hy
  · exact A.avoids i x ((A.P i).walk.fst_mem_support_of_mem_edges he) hx
  · exact A.avoids i y ((A.P i).walk.snd_mem_support_of_mem_edges he) hy

theorem cycle_disjoint (R : A.Routings) : Pairwise fun i j =>
    Disjoint (A.cycle R i).walk.edgeSet (A.cycle R j).walk.edgeSet := by
  intro i j h
  simp only [cycle_edgeSet,Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨A.disj h,(A.path_route_disjoint R j i).symm⟩,⟨A.path_route_disjoint R i j,R.disj h⟩⟩

def leftover (R : A.Routings) : SimpleGraph V := G.deleteEdges (⋃ i,(A.cycle R i).walk.edgeSet)

theorem leftover_touches (R : A.Routings) {x y : V} (h : (A.leftover R).Adj x y) : x ∈ U ∨ y ∈ U := by
  have ⟨hxy, hn⟩ := deleteEdges_adj.mp h
  by_contra! hc
  obtain ⟨i,hi⟩ := A.cover hc.1 hc.2 hxy
  apply hn; apply Set.mem_iUnion.mpr; exact ⟨i, A.cycle_edgeSet R i ▸ Or.inl hi⟩

end OutsidePaths
end Erdos184.PathTools
