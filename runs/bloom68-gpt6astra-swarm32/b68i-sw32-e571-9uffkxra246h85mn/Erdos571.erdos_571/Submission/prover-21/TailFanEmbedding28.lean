import Submission.TailFan28

/-!
# Branch embeddings and pair-indexed tails from a fan

The left branch set may be chosen in either reservoir, according to the parity
of the number of heavy links. This module only assumes that the fan avoids it;
the reversed fan tails then have exactly the primitive geometry needed for a
complete-bipartite anchored-subdivision copy.
-/

namespace Erdos571.TailFan28

open Finset

variable {V : Type*} {G : SimpleGraph V} {x y : V} {p q r : ℕ}

namespace TailFan

variable (F : TailFan G y q p r)

/-- Index by the usual left-right ordered edge pair, rather than centre-arm. -/
def pairTail (e : Fin p × Fin q) : Fin (r + 1) → V := F.reverseTail e.2 e.1

@[simp] lemma pairTail_first (e : Fin p × Fin q) :
    F.pairTail e 0 = F.tail e.2 e.1 (Fin.last r) := F.reverseTail_first _ _

@[simp] lemma pairTail_last (e : Fin p × Fin q) :
    F.pairTail e (Fin.last r) = F.center e.2 := F.reverseTail_last _ _

lemma pairTail_walk (e : Fin p × Fin q) :
    PathCounting.IsWalk G (F.pairTail e) := F.reverseTail_walk _ _

lemma pairTail_simple (e : Fin p × Fin q) : Function.Injective (F.pairTail e) :=
  F.reverseTail_simple _ _

lemma pairTail_injective : Function.Injective
    (fun z : (Fin p × Fin q) × Fin r => F.pairTail z.1 z.2.castSucc) := by
  intro z w he
  have hh := F.reverse_positions_injective
    (a₁ := (z.1.2, z.1.1, z.2)) (a₂ := (w.1.2, w.1.1, w.2)) he
  exact congrArg (fun a : Fin q × Fin p × Fin r => ((a.2.1, a.1), a.2.2)) hh

lemma pairTail_initial_mem {Y : Set V} (hF : F.EndsIn Y) (e : Fin p × Fin q) :
    F.pairTail e 0 ∈ Y := by
  rw [F.pairTail_first]
  exact hF _ _

lemma pairTail_mem_usedVertices (e : Fin p × Fin q) (i : Fin (r + 1)) :
    F.pairTail e i ∈ F.usedVertices := F.reverseTail_mem_usedVertices _ _ _

lemma pairTail_avoids {Z : Set V} (hF : F.Avoids Z)
    (e : Fin p × Fin q) (i : Fin (r + 1)) : F.pairTail e i ∉ Z :=
  hF _ (F.pairTail_mem_usedVertices e i)

lemma pairTail_ne_center (e : Fin p × Fin q) (i : Fin r) (b : Fin q) :
    F.pairTail e i.castSucc ≠ F.center b := F.reverse_positions_ne_centers _ _ _ _

lemma pairTail_ne_root (e : Fin p × Fin q) (i : Fin (r + 1)) :
    F.pairTail e i ≠ y := F.reverseTail_avoid_root _ _ _

/-- Union the two old branch classes. Fan avoidance of the left branches is
exactly the required disjointness, and covers the zero-tail case as well. -/
def branchEmbedding (L : Fin p ↪ V) (havoid : F.Avoids (Set.range L)) :
    (Fin p ⊕ Fin q) ↪ V where
  toFun := Sum.elim L F.center
  inj' := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (L.injective hab)
      | inr b =>
        exact (F.center_avoids havoid b ⟨a, hab⟩).elim
    | inr a =>
      cases b with
      | inl b =>
        exact (F.center_avoids havoid a ⟨b, hab.symm⟩).elim
      | inr b => exact congrArg Sum.inr (F.center_injective hab)

@[simp] lemma branchEmbedding_left (L : Fin p ↪ V) (havoid : F.Avoids (Set.range L))
    (a : Fin p) : F.branchEmbedding L havoid (.inl a) = L a := rfl

@[simp] lemma branchEmbedding_right (L : Fin p ↪ V) (havoid : F.Avoids (Set.range L))
    (b : Fin q) : F.branchEmbedding L havoid (.inr b) = F.center b := rfl

lemma pairTail_end_branch (L : Fin p ↪ V) (havoid : F.Avoids (Set.range L))
    (e : Fin p × Fin q) :
    F.pairTail e (Fin.last r) = F.branchEmbedding L havoid (.inr e.2) :=
  F.pairTail_last e

/-- All nonterminal tail vertices avoid EVERY old branch vertex. -/
lemma pairTail_ne_branch (L : Fin p ↪ V) (havoid : F.Avoids (Set.range L))
    (e : Fin p × Fin q) (i : Fin r) (a : Fin p ⊕ Fin q) :
    F.pairTail e i.castSucc ≠ F.branchEmbedding L havoid a := by
  cases a with
  | inl a =>
    intro he
    exact F.pairTail_avoids havoid e i.castSucc ⟨a, he.symm⟩
  | inr b => exact F.pairTail_ne_center e i b

lemma branch_ne_left_anchor (L : Fin p ↪ V) (havoid : F.Avoids (Set.range L))
    (hx : F.Avoids {x}) (hleft : ∀ a, G.Adj x (L a)) (v : Fin p ⊕ Fin q) :
    F.branchEmbedding L havoid v ≠ x := by
  cases v with
  | inl a => exact (hleft a).ne.symm
  | inr b =>
    simpa only [Set.mem_singleton_iff, branchEmbedding_right] using F.center_avoids hx b

lemma branch_ne_right_anchor (L : Fin p ↪ V) (havoid : F.Avoids (Set.range L))
    (hy : ∀ a, L a ≠ y) (v : Fin p ⊕ Fin q) :
    F.branchEmbedding L havoid v ≠ y := by
  cases v with
  | inl a => exact hy a
  | inr b => exact (F.adjacent b).ne.symm

lemma pairTail_ne_left_anchor (hx : F.Avoids {x})
    (e : Fin p × Fin q) (i : Fin (r + 1)) : F.pairTail e i ≠ x := by
  simpa only [Set.mem_singleton_iff] using F.pairTail_avoids hx e i

/-- The exact half-open avoidance statement, packaged without committing to
any particular finite-set representation of the old branches and anchors. -/
lemma pairTail_not_mem_branches_anchors (L : Fin p ↪ V)
    (havoid : F.Avoids (Set.range L)) (hx : F.Avoids {x})
    (e : Fin p × Fin q) (i : Fin r) :
    F.pairTail e i.castSucc ∉ Set.range (F.branchEmbedding L havoid) ∪ {x, y} := by
  rintro (⟨v, hv⟩ | ha)
  · exact F.pairTail_ne_branch L havoid e i v hv.symm
  · rcases ha with he | he
    · exact F.pairTail_ne_left_anchor hx e i.castSucc he
    · exact F.pairTail_ne_root e i.castSucc he

end TailFan

end Erdos571.TailFan28
