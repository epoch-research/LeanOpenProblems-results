import Submission.AnchoredGraph.Properties

/-!
# Anchored subdivisions and root-sharing powers

The power copy is explicit on every vertex. Old roots and anchors are shared;
old nonroots retain their copy index; private vertices use the corresponding
canonically oriented edge of the base power. Independence of the old roots
ensures that different copies cannot share a base edge.
-/

namespace Erdos571Proof

open SimpleGraph

namespace RootedGraph

variable {R U : Type*} (F : RootedGraph R U) (c : F.Bicoloring)

/-- Copy a canonically oriented edge into a specified power copy. -/
def powerOrientedEdge (t : ℕ) (p : Fin t × F.OrientedEdge c) :
    (F.power t).OrientedEdge (F.powerColoring c t) :=
  ⟨(copyVertex p.1 p.2.val.1, copyVertex p.1 p.2.val.2),
    (F.powerCopy p.1).toHom.map_adj p.2.property.1,
    (F.powerColoring_copyVertex c p.1 p.2.val.1).trans p.2.property.2.1,
    (F.powerColoring_copyVertex c p.1 p.2.val.2).trans p.2.property.2.2⟩

@[simp] theorem powerOrientedEdge_first (t : ℕ) (i : Fin t) (e : F.OrientedEdge c) :
    (F.powerOrientedEdge c t (i, e)).val.1 = copyVertex i e.val.1 := rfl

@[simp] theorem powerOrientedEdge_last (t : ℕ) (i : Fin t) (e : F.OrientedEdge c) :
    (F.powerOrientedEdge c t (i, e)).val.2 = copyVertex i e.val.2 := rfl

@[simp] theorem unorient_powerOrientedEdge (t : ℕ) (i : Fin t) (e : F.OrientedEdge c) :
    (F.power t).unorientEdge (F.powerColoring c t) (F.powerOrientedEdge c t (i, e)) =
      F.powerEdge t (i, F.unorientEdge c e) := rfl

/-- Both the copy index and the base edge can be recovered. The fact that every
base edge has a nonroot endpoint is essential and comes from root independence. -/
theorem powerOrientedEdge_injective (t : ℕ) :
    Function.Injective (F.powerOrientedEdge c t) := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  have he : F.powerEdge t (i, F.unorientEdge c e) =
      F.powerEdge t (j, F.unorientEdge c f) :=
    congrArg ((F.power t).unorientEdge (F.powerColoring c t)) h
  have hp := F.powerEdge_injective t he
  have hef : e = f := F.unorientEdge_injective c (congrArg Prod.snd hp)
  have hij : i = j := congrArg Prod.fst hp
  exact Prod.ext hij hef

theorem powerOrientedEdge_surjective (t : ℕ) :
    Function.Surjective (F.powerOrientedEdge c t) := by
  intro e
  obtain ⟨⟨i, f⟩, hf⟩ := F.powerEdge_surjective t
    ((F.power t).unorientEdge (F.powerColoring c t) e)
  obtain ⟨g, hg⟩ := F.unorientEdge_surjective c f
  subst f
  refine ⟨(i, g), (F.power t).unorientEdge_injective (F.powerColoring c t) ?_⟩
  exact hf

noncomputable def powerOrientedEdgeEquiv (t : ℕ) :
    (Fin t × F.OrientedEdge c) ≃ (F.power t).OrientedEdge (F.powerColoring c t) :=
  Equiv.ofBijective (F.powerOrientedEdge c t)
    ⟨F.powerOrientedEdge_injective c t, F.powerOrientedEdge_surjective c t⟩

end RootedGraph

namespace AnchoredGraph
namespace P

variable {R U : Type*} (F : RootedGraph R U) (c : F.Bicoloring) (k t : ℕ)

/-- The explicit root-sharing vertex map from a power of `P` into `Q` of the
base power. There is no choice of orientations in this map. -/
def powerToQVertex :
    PRoot F c ⊕ (Fin t × PNonroot F c k) →
      QVertex (F.power t).graph (F.powerColoring c t) k
  | .inl (.inl r) => Q.old _ _ k (.inl r)
  | .inl (.inr a) => Q.anchor _ _ k a.val
  | .inr (i, .inl u) => Q.old _ _ k (.inr (i, u))
  | .inr (i, .inr (e, j)) => Q.inner _ _ k (F.powerOrientedEdge c t (i, e)) j

@[simp] theorem powerToQVertex_root (r : R) :
    powerToQVertex F c k t (.inl (.inl r)) =
      Q.old _ _ k (.inl r) := rfl

@[simp] theorem powerToQVertex_anchor (a : Anchor F c) :
    powerToQVertex F c k t (.inl (.inr a)) = Q.anchor _ _ k a.val := rfl

@[simp] theorem powerToQVertex_old (i : Fin t) (u : U) :
    powerToQVertex F c k t (.inr (i, .inl u)) = Q.old _ _ k (.inr (i, u)) := rfl

@[simp] theorem powerToQVertex_inner (i : Fin t) (e : F.OrientedEdge c) (j : Fin (k - 1)) :
    powerToQVertex F c k t (.inr (i, .inr (e, j))) =
      Q.inner _ _ k (F.powerOrientedEdge c t (i, e)) j := rfl

/-- In particular, both the old roots and the used anchors occur only once. -/
theorem powerToQVertex_injective : Function.Injective (powerToQVertex F c k t) := by
  rintro ((r | a) | ⟨i, u | ⟨e, j⟩⟩) ((s | b) | ⟨q, v | ⟨f, m⟩⟩) h <;>
    simp only [powerToQVertex, Q.old, Q.anchor, Q.inner, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq] at h
  · subst s
    rfl
  · exact congrArg (fun a : Anchor F c => Sum.inl (Sum.inr a)) (Subtype.ext h)
  · rcases h with ⟨rfl, rfl⟩
    rfl
  · have heq := F.powerOrientedEdge_injective c t (congrArg Prod.fst h)
    have hiq : i = q := congrArg Prod.fst heq
    have hef : e = f := congrArg Prod.snd heq
    have hjm : j = m := congrArg Prod.snd h
    subst q
    subst f
    subst m
    rfl

/-- Edge preservation uses exactly the case-based adjacency definitions. -/
def powerToQHom : ((P F c k).power t).graph →g Q (F.power t).graph (F.powerColoring c t) k where
  toFun := powerToQVertex F c k t
  map_rel' := by
    rintro ((r | a) | ⟨i, u | ⟨e, j⟩⟩) ((s | b) | ⟨q, v | ⟨f, m⟩⟩) h
    · exact h.elim
    · exact h.elim
    · exact h
    · rcases h with ⟨hm, hr⟩ | ⟨hm, hr⟩
      · exact Or.inl ⟨hm, congrArg (RootedGraph.copyVertex q) hr⟩
      · exact Or.inr ⟨hm, congrArg (RootedGraph.copyVertex q) hr⟩
    · exact h.elim
    · exact h.elim
    · exact h
    · exact h.elim
    · exact h
    · exact h
    · exact ⟨h.2.1, h.1, h.2.2⟩
    · have hiq := h.1
      subst q
      rcases h.2 with ⟨hm, hu⟩ | ⟨hm, hu⟩
      · exact Or.inl ⟨hm, congrArg (RootedGraph.copyVertex i) hu⟩
      · exact Or.inr ⟨hm, congrArg (RootedGraph.copyVertex i) hu⟩
    · rcases h with ⟨hj, hr⟩ | ⟨hj, hr⟩
      · exact Or.inl ⟨hj, congrArg (RootedGraph.copyVertex i) hr⟩
      · exact Or.inr ⟨hj, congrArg (RootedGraph.copyVertex i) hr⟩
    · exact h.elim
    · have hiq := h.1
      subst q
      rcases h.2 with ⟨hj, hv⟩ | ⟨hj, hv⟩
      · exact Or.inl ⟨hj, congrArg (RootedGraph.copyVertex i) hv⟩
      · exact Or.inr ⟨hj, congrArg (RootedGraph.copyVertex i) hv⟩
    · exact ⟨congrArg (F.powerOrientedEdge c t) (Prod.ext h.1 h.2.1), h.2.2⟩

/-- A non-induced copy; `Q` additionally has anchor edges to the old roots. -/
def powerCopyToQ :
    SimpleGraph.Copy ((P F c k).power t).graph (Q (F.power t).graph (F.powerColoring c t) k) :=
  (powerToQHom F c k t).toCopy (powerToQVertex_injective F c k t)

@[simp] theorem powerCopyToQ_apply (v : PRoot F c ⊕ (Fin t × PNonroot F c k)) :
    powerCopyToQ F c k t v = powerToQVertex F c k t v := rfl

/-- Rooted powers of `P` occur in `Q` of the base power. The stronger statement
holds for every `t`, including zero, and every `k` under the length-zero convention. -/
theorem power_isContained_Q :
    ((P F c k).power t).graph ⊑ Q (F.power t).graph (F.powerColoring c t) k :=
  ⟨powerCopyToQ F c k t⟩

end P
end AnchoredGraph
end Erdos571Proof
