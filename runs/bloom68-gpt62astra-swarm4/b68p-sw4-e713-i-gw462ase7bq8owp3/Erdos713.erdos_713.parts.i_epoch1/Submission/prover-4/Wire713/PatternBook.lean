import Submission.Wire713.Pattern
import Submission.Wire713.CleanBase
import Submission.Wire713.SkReadyAssign
import Submission.Wire713.Diagram

/-! Extending a skeleton by fresh rooted books, and folding the core onto a four-cycle. -/

namespace Wire713

open SimpleGraph

section Books

variable {V : Type*} {G : SimpleGraph V} {r : ℕ}

/-- The four kinds of new arcs at the given skeleton vertex. -/
private def BookEdges (G : SimpleGraph V) (x : V) (p : BookSlot r → V) : Prop :=
  G.Adj x (p (.inl ())) ∧ ∀ i,
    G.Adj x (p (.inr (.inl i))) ∧
    G.Adj (p (.inr (.inl i))) (p (.inr (.inr i))) ∧
    G.Adj (p (.inr (.inr i))) (p (.inl ()))

private theorem freshBlock {x : V} {S : Finset V} (h : Clean.FreshBook G (t r) x S) :
    ∃ p : BookSlot r ↪ V, (∀ k, p k ∉ S) ∧ BookEdges G x p := by
  obtain ⟨y, hy, hxy, a, b, hp, ha, hb, hab⟩ := h
  let p : BookSlot r → V := Sum.elim (fun _ ↦ y) (Sum.elim a b)
  have hinj : Function.Injective p := by
    refine Function.Injective.sumElim (fun _ _ _ ↦ Subsingleton.elim _ _) (ha.sumElim hb hab) ?_
    rintro _ (i | i)
    · exact (hp i).1.2.2.2.1.symm
    · exact (hp i).1.2.2.1.ne.symm
  refine ⟨⟨p, hinj⟩, ?_, hxy, fun i ↦ ⟨(hp i).1.1, (hp i).1.2.1, (hp i).1.2.2.1⟩⟩
  rintro (_ | (i | i))
  · exact hy
  · exact (hp i).2.1
  · exact (hp i).2.2

/-- Extend the *given* skeleton copy, without moving any of its vertices. -/
theorem X_of_fresh' (f : (Sk r).Copy G)
    (fresh : ∀ (m : Mid r) (S : Finset V), S.card ≤ budget r →
      Clean.FreshBook G (t r) (f (.mid m)) S) :
    ∃ g : (X r).Copy G, ∀ u, g (.old u) = f u := by
  let _ : Nonempty V := ⟨f (.tab (0, 0))⟩
  -- `extendBlocks` forbids the image of `f` and every slot of every earlier book.
  obtain ⟨e, hold, hbooks⟩ := SkBuild.extendBlocks f.toEmbedding
    (fun m : Mid r ↦ BookEdges (r := r) G (f (.mid m))) (budget r)
    (show Fintype.card (XVert r) ≤ budget r from Nat.le_add_right _ _)
    (fun m S hS ↦ freshBlock (fresh m S hS))
  have old (u : SkVert r) : e (XVert.old u) = f u := hold u
  refine ⟨xCopy e ?_, old⟩
  intro u v h
  cases h with
  | old h => rw [old, old]; exact f.toHom.map_rel (show (Sk r).Adj _ _ from Or.inl h)
  | root m => rw [old]; exact (hbooks m).1
  | start m i => rw [old]; exact ((hbooks m).2 i).1
  | page m i => exact ((hbooks m).2 i).2.1
  | finish m i => exact ((hbooks m).2 i).2.2

/-- A skeleton whose middles admit fresh books contains all the data for a copy of `X r`. -/
theorem X_of_fresh [Fintype V] (f : (Sk r).Copy G)
    (fresh : ∀ (m : Mid r) (S : Finset V), S.card ≤ budget r →
      Clean.FreshBook G (t r) (f (.mid m)) S) : (X r) ⊑ G :=
  let ⟨g, _⟩ := X_of_fresh' f fresh
  ⟨g⟩

end Books

namespace FourFold

open Finset

-- The four-cycle is the complete bipartite core on `A,C` and `X,Y`.
-- The three singleton blocks are the leaves `B,Z,W`, in that order.
private abbrev Core := Fin 2 ⊕ Fin 2
private abbrev Site := Core ⊕ (Fin 3 × Unit)
private abbrev A : Site := .inl (.inl 0)
private abbrev C : Site := .inl (.inl 1)
private abbrev X : Site := .inl (.inr 0)
private abbrev Y : Site := .inl (.inr 1)
private abbrev B : Site := .inr (0, ())
private abbrev Z : Site := .inr (1, ())
private abbrev W : Site := .inr (2, ())

private def parent : Fin 3 → Core := ![.inr 1, .inl 1, .inl 1]
private def fold : Role → Site := Sum.elim ![A,A,A,B,C,C,C] ![X,X,Y,X,Y,Y,Z,Z,Z,W]
private def edges : Finset (Site × Site) := {(A,X), (A,Y), (B,Y), (C,X), (C,Y), (C,Z), (C,W)}

private theorem fold_edges : ∀ i j, flag i j → (fold (.inl i), fold (.inr j)) ∈ edges := by decide

/-- A *single* fiber count on the sum of the point and line roles. -/
private theorem fold_cap : ∀ q, (univ.filter (fun a ↦ fold a = q)).card ≤ 3 := by decide

private theorem fromCopy {I : Type*} {J : SimpleGraph I} [J.LocallyFinite]
    (hmin : ∀ i, 0 < J.degree i → 100 ≤ J.degree i)
    (f : (completeBipartiteGraph (Fin 2) (Fin 2)).Copy J) : Nonempty (Layout J) := by
  classical
  let _ : Nonempty I := ⟨f (.inl 0)⟩
  have between (i j : Fin 2) : J.Adj (f (.inl i)) (f (.inr j)) :=
    f.toHom.map_rel (by simp : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl i) (.inr j))
  have active (k : Fin 3) : 0 < J.degree (f (parent k)) := by
    fin_cases k <;> first | exact (between 1 1).degree_pos_right | exact (between 1 1).degree_pos_left
  -- Each leaf is placed outside the whole core and all previously chosen leaves.
  obtain ⟨e, old, leaf⟩ := SkBuild.extendBlocks f.toEmbedding
    (fun (k : Fin 3) (p : Unit → I) ↦ J.Adj (f (parent k)) (p ())) 7 (by decide) (by
      intro k S hS
      have hd := hmin _ (active k)
      obtain ⟨z, hz, hfree⟩ := exists_mem_notMem_of_card_lt_card (s := S)
        (t := J.neighborFinset (f (parent k))) (by rw [card_neighborFinset_eq_degree]; omega)
      exact ⟨⟨fun _ ↦ z, Function.injective_of_subsingleton _⟩, fun _ ↦ hfree,
        (J.mem_neighborFinset _ _).mp hz⟩)
  have coreEdge (i j : Fin 2) : J.Adj (e (.inl (.inl i))) (e (.inl (.inr j))) := by
    rw [old, old]; exact between i j
  have leafEdge (k : Fin 3) : J.Adj (e (.inl (parent k))) (e (.inr (k, ()))) := by
    rw [old]; exact leaf k
  have good : ∀ q ∈ edges, J.Adj (e q.1) (e q.2) := by
    intro q hq
    simp only [edges, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact coreEdge 0 0
    · exact coreEdge 0 1
    · exact (leafEdge 0).symm
    · exact coreEdge 1 0
    · exact coreEdge 1 1
    · exact leafEdge 1
    · exact leafEdge 2
  refine ⟨⟨fun a ↦ e (fold a), fun i j h ↦ good _ (fold_edges i j h), ?_⟩⟩
  intro z
  by_cases hz : ∃ q, e q = z
  · obtain ⟨q, rfl⟩ := hz
    refine (card_le_card ?_).trans (fold_cap q)
    exact fun a ha ↦ mem_filter.mpr ⟨mem_univ _, e.injective (mem_filter.mp ha).2⟩
  · rw [filter_false_of_mem (fun a _ h ↦ hz ⟨fold a, h⟩), card_empty]
    decide

end FourFold

/-- A copy of `K₂,₂` in the active high-degree part gives a folded layout. -/
theorem layout_of_K22 {I : Type*} {J : SimpleGraph I} [J.LocallyFinite]
    (hmin : ∀ i, 0 < J.degree i → 100 ≤ J.degree i)
    (hsq : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J) : Nonempty (Layout J) := by
  obtain ⟨f⟩ := hsq
  exact FourFold.fromCopy hmin f

/-- Two distinct vertices with at least two common neighbors give the four-cycle core. -/
theorem layout_of_fourCycle {I : Type*} {J : SimpleGraph I} [J.LocallyFinite]
    (hmin : ∀ i, 0 < J.degree i → 100 ≤ J.degree i) {u v : I}
    [Fintype (J.commonNeighbors u v)] (huv : u ≠ v) (hcommon : 2 ≤ Fintype.card (J.commonNeighbors u v)) :
    Nonempty (Layout J) := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hcommon
  have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
  apply layout_of_K22 hmin
  refine completeBipartiteGraph_isContained_iff.mpr ⟨{u,v}, {x.val,y.val}, by simp [huv], by simp [hne], ?_⟩
  intro a ha b hb
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact x.prop.1
  · exact y.prop.1
  · exact x.prop.2
  · exact y.prop.2

end Wire713
