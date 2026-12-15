import Mathlib

/-!
A completely independent leaf-extension reduction for the Erdős–Sós problem.
The target is any graph with a leaf, not necessarily a tree.  No conjecture
or admitted declaration is imported.  A full injective homomorphism is exactly
an injective homomorphism of the target with the leaf deleted, together with
an unused neighbor of the parent.  The equivalence is useful for exact counts.
-/

open SimpleGraph

namespace Erdos548LeafExtension

variable {V W : Type*}

/-- The restriction of a graph to the vertices other than `leaf`. -/
def withoutVertex (T : SimpleGraph V) (leaf : V) : SimpleGraph {v : V // v ≠ leaf} :=
  T.comap Subtype.val

/-- Restrict an injective graph homomorphism by deleting a vertex in its domain. -/
def restrictCopy (T : SimpleGraph V) (G : SimpleGraph W) (leaf : V)
    (F : T.Copy G) : (withoutVertex T leaf).Copy G where
  toHom := ⟨fun v => F v.1, fun h => F.toHom.map_rel h⟩
  injective' := by
    intro a b h
    exact Subtype.ext (F.injective h)

@[simp] theorem restrictCopy_apply (T : SimpleGraph V) (G : SimpleGraph W) (leaf : V)
    (F : T.Copy G) (v : {v : V // v ≠ leaf}) : restrictCopy T G leaf F v = F v.1 := rfl

/-- Assemble a full map from the deleted-vertex map and the proposed image of the leaf. -/
noncomputable def extendFn (leaf : V) (f : {v : V // v ≠ leaf} → W) (u : W) : V → W := by
  classical
  exact fun v => if h : v = leaf then u else f ⟨v, h⟩

@[simp] theorem extendFn_leaf (leaf : V) (f : {v : V // v ≠ leaf} → W) (u : W) :
    extendFn leaf f u leaf = u := by
  classical
  simp [extendFn]

@[simp] theorem extendFn_other (leaf : V) (f : {v : V // v ≠ leaf} → W) (u : W)
    (v : V) (hv : v ≠ leaf) : extendFn leaf f u v = f ⟨v, hv⟩ := by
  classical
  simp [extendFn, hv]

/-- If the proposed leaf image is unused and adjacent to its parent, it extends the copy. -/
noncomputable def extendCopy (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent)
    (hunique : ∀ y, T.Adj leaf y → y = parent)
    (f : (withoutVertex T leaf).Copy G) (u : W)
    (hu : G.Adj (f ⟨parent, hparent.ne'⟩) u)
    (hfree : ∀ z, f z ≠ u) : T.Copy G := by
  classical
  let q := extendFn leaf f u
  have hqinj : Function.Injective q := by
    intro a b hab
    by_cases ha : a = leaf
    · by_cases hb : b = leaf
      · exact ha.trans hb.symm
      · have hbad : u = f ⟨b, hb⟩ := by simpa [q, ha, hb] using hab
        exact (hfree ⟨b, hb⟩ hbad.symm).elim
    · by_cases hb : b = leaf
      · have hbad : f ⟨a, ha⟩ = u := by simpa [q, ha, hb] using hab
        exact (hfree ⟨a, ha⟩ hbad).elim
      · have hbad : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by simpa [q, ha, hb] using hab
        exact congrArg Subtype.val (f.injective hbad)
  refine ⟨⟨q, ?_⟩, hqinj⟩
  intro a b hab
  by_cases ha : a = leaf
  · subst a
    have hb : b = parent := hunique b hab
    subst b
    simpa [q, hparent.ne'] using hu.symm
  · by_cases hb : b = leaf
    · subst b
      have ha' : a = parent := hunique a hab.symm
      subst a
      simpa [q, hparent.ne'] using hu
    · have hab' : (withoutVertex T leaf).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      simpa [q, ha, hb] using f.toHom.map_rel hab'

@[simp] theorem extendCopy_leaf (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) (hunique : ∀ y, T.Adj leaf y → y = parent)
    (f : (withoutVertex T leaf).Copy G) (u : W)
    (hu : G.Adj (f ⟨parent, hparent.ne'⟩) u) (hfree : ∀ z, f z ≠ u) :
    extendCopy T G leaf parent hparent hunique f u hu hfree leaf = u := by
  change extendFn leaf f u leaf = u
  exact extendFn_leaf leaf f u

@[simp] theorem extendCopy_other (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) (hunique : ∀ y, T.Adj leaf y → y = parent)
    (f : (withoutVertex T leaf).Copy G) (u : W)
    (hu : G.Adj (f ⟨parent, hparent.ne'⟩) u) (hfree : ∀ z, f z ≠ u)
    (v : V) (hv : v ≠ leaf) :
    extendCopy T G leaf parent hparent hunique f u hu hfree v = f ⟨v, hv⟩ := by
  change extendFn leaf f u v = f ⟨v, hv⟩
  exact extendFn_other leaf f u v hv

/-- A partial copy and a valid, unused image of the deleted leaf. -/
def LeafExtensions (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) : Type _ :=
  {q : (withoutVertex T leaf).Copy G × W //
    G.Adj (q.1 ⟨parent, hparent.ne'⟩) q.2 ∧ ∀ z, q.1 z ≠ q.2}

/-- Full copies and valid leaf extensions are in bijection. -/
noncomputable def leafCopyEquiv (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) (hunique : ∀ y, T.Adj leaf y → y = parent) :
    T.Copy G ≃ LeafExtensions T G leaf parent hparent where
  toFun F := ⟨(restrictCopy T G leaf F, F leaf), by
    constructor
    · exact F.toHom.map_rel hparent.symm
    · intro z hz
      exact z.property (F.injective hz)⟩
  invFun q := extendCopy T G leaf parent hparent hunique q.1.1 q.1.2 q.2.1 q.2.2
  left_inv F := by
    ext v
    by_cases hv : v = leaf
    · subst v; simp
    · simp [hv]
  right_inv q := by
    obtain ⟨⟨f, u⟩, hu, hf⟩ := q
    apply Subtype.ext
    apply Prod.ext
    · ext v
      exact extendCopy_other T G leaf parent hparent hunique f u hu hf v.val v.property
    · simp

/-- This is an exact count of *labelled*, non-induced copies, not merely an implication. -/
theorem leaf_copy_count (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) (hunique : ∀ y, T.Adj leaf y → y = parent)
    [Fintype V] [Fintype W] :
    Nat.card (T.Copy G) = Nat.card (LeafExtensions T G leaf parent hparent) := by
  exact Nat.card_congr (leafCopyEquiv T G leaf parent hparent hunique)

/-- In a target-free graph, the parent of the deleted leaf has no neighbor outside
    the image of *any* copy of the deleted-leaf graph. -/
theorem saturated_parent (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) (hunique : ∀ y, T.Adj leaf y → y = parent)
    (hfreeT : ¬ T.IsContained G) (f : (withoutVertex T leaf).Copy G)
    {u : W} (hu : G.Adj (f ⟨parent, hparent.ne'⟩) u) :
    ∃ z, f z = u := by
  classical
  by_contra hn
  push Not at hn
  exact hfreeT ⟨extendCopy T G leaf parent hparent hunique f u hu hn⟩


/-- Number of unused neighbors of the image of the deleted leaf's parent. -/
noncomputable def freeNeighborCount (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) [Fintype V] [Fintype W]
    (f : (withoutVertex T leaf).Copy G) : ℕ := by
  classical
  exact ((G.neighborFinset (f ⟨parent, hparent.ne'⟩)).filter
    (fun u => ∀ z, f z ≠ u)).card


/-- Number of neighbors of the parent image already occupied by the partial copy. -/
noncomputable def usedNeighborCount (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) [Fintype V] [Fintype W]
    (f : (withoutVertex T leaf).Copy G) : ℕ := by
  classical
  exact ((G.neighborFinset (f ⟨parent, hparent.ne'⟩)).filter
    (fun u => ∃ z, f z = u)).card

/-- The exact collision correction: free neighbors plus occupied neighbors
    equals the degree.  Replacing the collision term by `k-1` can lose the
    entire positive contribution, as the separate K_{2,8} example shows. -/
theorem free_add_used_eq_degree (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) [Fintype V] [Fintype W]
    (f : (withoutVertex T leaf).Copy G) :
    freeNeighborCount T G leaf parent hparent f + usedNeighborCount T G leaf parent hparent f =
      Nat.card (G.neighborSet (f ⟨parent, hparent.ne'⟩)) := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset (f ⟨parent, hparent.ne'⟩)) (fun u => ∀ z, f z ≠ u)
  simp only [not_forall, not_not] at h
  unfold freeNeighborCount usedNeighborCount
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      ← G.card_neighborFinset_eq_degree (f ⟨parent, hparent.ne'⟩)]
  exact h

/-- Sum of valid leaf extensions over all partial labelled copies. -/
noncomputable def totalLeafExtensions (T : SimpleGraph V) (G : SimpleGraph W) (leaf parent : V)
    (hparent : T.Adj leaf parent) [Fintype V] [Fintype W] : ℕ := by
  classical
  exact ∑ f : (withoutVertex T leaf).Copy G,
    freeNeighborCount T G leaf parent hparent f

/-- Exact recursive count: each full labelled copy is counted once by deleting
    the leaf and recording its image among the still-unused parent neighbors. -/
theorem labelled_copy_count_by_extensions (T : SimpleGraph V) (G : SimpleGraph W)
    (leaf parent : V) (hparent : T.Adj leaf parent)
    (hunique : ∀ y, T.Adj leaf y → y = parent) [Fintype V] [Fintype W] :
    Nat.card (T.Copy G) = totalLeafExtensions T G leaf parent hparent := by
  classical
  let E : LeafExtensions T G leaf parent hparent ≃
      (Σ f : (withoutVertex T leaf).Copy G,
        {u : W // G.Adj (f ⟨parent, hparent.ne'⟩) u ∧ ∀ z, f z ≠ u}) :=
    { toFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := by rintro ⟨⟨f,u⟩,h⟩; rfl
      right_inv := by rintro ⟨f,⟨u,h⟩⟩; rfl }
  calc
    Nat.card (T.Copy G) = Nat.card (LeafExtensions T G leaf parent hparent) :=
      leaf_copy_count T G leaf parent hparent hunique
    _ = Nat.card (Σ f : (withoutVertex T leaf).Copy G,
      {u : W // G.Adj (f ⟨parent, hparent.ne'⟩) u ∧ ∀ z, f z ≠ u}) := Nat.card_congr E
    _ = ∑ f : (withoutVertex T leaf).Copy G,
        Nat.card {u : W // G.Adj (f ⟨parent, hparent.ne'⟩) u ∧ ∀ z, f z ≠ u} :=
      Nat.card_sigma
    _ = totalLeafExtensions T G leaf parent hparent := by
      unfold totalLeafExtensions freeNeighborCount
      apply Finset.sum_congr rfl
      intro f hf
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext u
      simp [SimpleGraph.mem_neighborFinset]

/-- A blocked parent has at most `|T - leaf|-1` neighbors in the host. -/
theorem saturated_parent_degree_bound (T : SimpleGraph V) (G : SimpleGraph W)
    (leaf parent : V) (hparent : T.Adj leaf parent)
    (hunique : ∀ y, T.Adj leaf y → y = parent) [Fintype V] [Fintype W]
    (hfreeT : ¬ T.IsContained G) (f : (withoutVertex T leaf).Copy G) :
    Nat.card (G.neighborSet (f ⟨parent, hparent.ne'⟩)) + 1 ≤
      Nat.card {v : V // v ≠ leaf} := by
  classical
  let p : {v : V // v ≠ leaf} := ⟨parent, hparent.ne'⟩
  let s : Finset W := Finset.univ.image f
  have hmem : f p ∈ s := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsub : G.neighborFinset (f p) ⊆ s.erase (f p) := by
    intro u hu
    have hadj : G.Adj (f p) u := (G.mem_neighborFinset (f p) u).mp hu
    obtain ⟨z, hz⟩ := saturated_parent T G leaf parent hparent hunique hfreeT f hadj
    apply Finset.mem_erase.mpr
    exact ⟨hadj.ne.symm, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩⟩
  have hc := Finset.card_le_card hsub
  have himage : s.card = Fintype.card {v : V // v ≠ leaf} := by
    dsimp [s]
    have hi : Function.Injective (fun z => f z) := f.injective
    simpa using Finset.card_image_of_injective Finset.univ hi
  rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hmem, himage] at hc
  have hpos : 0 < Fintype.card {v : V // v ≠ leaf} := Fintype.card_pos_iff.mpr ⟨p⟩
  have hdeg : G.degree (f p) + 1 ≤ Fintype.card {v : V // v ≠ leaf} := by omega
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
  exact hdeg

#print axioms leafCopyEquiv
#print axioms leaf_copy_count
#print axioms saturated_parent
#print axioms labelled_copy_count_by_extensions
#print axioms free_add_used_eq_degree
#print axioms saturated_parent_degree_bound

end Erdos548LeafExtension
