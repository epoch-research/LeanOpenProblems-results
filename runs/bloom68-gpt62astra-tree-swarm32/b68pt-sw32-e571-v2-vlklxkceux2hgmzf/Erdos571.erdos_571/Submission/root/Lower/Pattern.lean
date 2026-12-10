import Mathlib

/-! # Rooted graph patterns and two-sided incidence graphs -/

namespace Erdos571.Lower

open SimpleGraph

universe u

/-- An indexed loop-free, simple edge pattern with `r` labelled roots and `a` interior
vertices. Every edge must use at least one interior vertex. -/
structure Pattern (r a b : ℕ) where
  src : Fin b → Fin r ⊕ Fin a
  dst : Fin b → Fin r ⊕ Fin a
  loopless : ∀ e, src e ≠ dst e
  simple : ∀ e f, (src e = src f ∧ dst e = dst f ∨ src e = dst f ∧ dst e = src f) → e = f
  interior : ∀ e, ∃ i : Fin a, src e = Sum.inr i ∨ dst e = Sum.inr i

variable {r a b t : ℕ}

/-- Embed one copy into the `t`-th rooted power of a pattern. -/
def node (j : Fin t) : Fin r ⊕ Fin a → Fin r ⊕ Fin t × Fin a :=
  Sum.elim Sum.inl (fun i => Sum.inr (j, i))

theorem node_injective (j : Fin t) : Function.Injective (node (r := r) (a := a) j) := by
  rintro (x | x) (y | y) h <;> simp [node] at h ⊢ <;> exact h

/-- The union of `t` copies of a pattern glued exactly on the roots. -/
def Pattern.power (P : Pattern r a b) (t : ℕ) : SimpleGraph (Fin r ⊕ Fin t × Fin a) where
  Adj x y := ∃ (j : Fin t) (e : Fin b),
    x = node j (P.src e) ∧ y = node j (P.dst e) ∨ y = node j (P.src e) ∧ x = node j (P.dst e)
  symm := ⟨fun _ _ ⟨j, e, h⟩ => ⟨j, e, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨j, e, h | h⟩
    all_goals exact P.loopless e (node_injective j (h.1.symm.trans h.2))⟩

/-- The edge-indexed adjacency witness in each copy. -/
theorem Pattern.power_adj (P : Pattern r a b) (j : Fin t) (e : Fin b) :
    (P.power t).Adj (node j (P.src e)) (node j (P.dst e)) :=
  ⟨j, e, Or.inl ⟨rfl, rfl⟩⟩

/-- Two copies of `V`, left tagged `false`, with edges the pairs in `pred`. -/
def bipGraph {V : Type u} (pred : V → V → Prop) : SimpleGraph (Bool × V) where
  Adj x y :=
    x.1 = false ∧ y.1 = true ∧ pred x.2 y.2 ∨ y.1 = false ∧ x.1 = true ∧ pred y.2 x.2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro ⟨_ | _, _⟩ <;> simp⟩

instance {V : Type u} (pred : V → V → Prop) [DecidableRel pred] :
    DecidableRel (bipGraph pred).Adj := fun x y => by
  dsimp [bipGraph]
  infer_instance

/-- Extract the injection and the orientation of each individual copy-edge. -/
theorem exists_map_of_contained {V : Type u} (P : Pattern r a b) (pred : V → V → Prop)
    (h : P.power t ⊑ bipGraph pred) :
    ∃ f : (Fin r ⊕ Fin t × Fin a) → Bool × V, Function.Injective f ∧ ∀ j e,
      ((f (node j (P.src e))).1 = false ∧ (f (node j (P.dst e))).1 = true ∧
        pred (f (node j (P.src e))).2 (f (node j (P.dst e))).2) ∨
      ((f (node j (P.dst e))).1 = false ∧ (f (node j (P.src e))).1 = true ∧
        pred (f (node j (P.dst e))).2 (f (node j (P.src e))).2) := by
  obtain ⟨f⟩ := h
  exact ⟨f, f.injective, fun j e => f.toHom.map_rel' (P.power_adj j e)⟩

open Finset

private def pairEdge {V : Type u} : V × V ↪ Sym2 (Bool × V) where
  toFun x := s((false, x.1), (true, x.2))
  inj' := by
    rintro ⟨x, y⟩ ⟨z, w⟩ h
    simpa [Sym2.eq_iff, Prod.ext_iff] using h

private theorem pairEdge_apply {V : Type u} (p : V × V) :
    pairEdge p = s((false, p.1), (true, p.2)) := rfl

/-- Exactly the pairs satisfying `pred` give edges, once each. -/
theorem bipGraph_card_edgeFinset {V : Type u} [Fintype V] (pred : V → V → Prop)
    [DecidableRel pred] :
    #(bipGraph pred).edgeFinset = #((univ : Finset (V × V)).filter fun p => pred p.1 p.2) := by
  classical
  let pairs := ((univ : Finset (V × V)).filter fun p => pred p.1 p.2)
  have heq : (bipGraph pred).edgeFinset = pairs.map pairEdge := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rcases x with ⟨_ | _, x⟩ <;> rcases y with ⟨_ | _, y⟩ <;>
        simp [bipGraph, pairEdge_apply, pairs, Finset.mem_map, Prod.ext_iff]
  rw [heq, Finset.card_map]

end Erdos571.Lower
