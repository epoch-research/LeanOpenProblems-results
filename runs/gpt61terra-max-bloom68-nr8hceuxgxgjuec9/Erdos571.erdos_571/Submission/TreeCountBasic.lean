import Submission.RootedEmbedding

/-!
# Labelled tree-copy counting: the leaf-extension step

A copy is an injective adjacency-preserving map (not necessarily induced).
Deleting a degree-one vertex and extending a copy through its unique neighbour
is counted by disjoint restriction fibres.  All host and tree vertices are
labelled; no automorphism factor is divided out.
-/

open Finset
open scoped Classical

namespace E571TreeCount

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The finite set of labelled injective graph homomorphisms. -/
noncomputable def copies (T : SimpleGraph W) (G : SimpleGraph V) : Finset (W → V) :=
  univ.filter fun f => Function.Injective f ∧
    ∀ u v, T.Adj u v → G.Adj (f u) (f v)

@[simp] theorem mem_copies (T : SimpleGraph W) (G : SimpleGraph V) (f : W → V) :
    f ∈ copies T G ↔ Function.Injective f ∧
      ∀ u v, T.Adj u v → G.Adj (f u) (f v) := by
  simp [copies]

/-- With no fixed vertices, the existing rooted-copy set is exactly `copies`. -/
theorem copies_eq_rootedCopies (T : SimpleGraph W) (G : SimpleGraph V) (root : W → V) :
    copies T G = E571Rooted.rootedCopies T G univ root := by
  ext f
  simp [E571Rooted.mem_rootedCopies]

/-- The finset of functions is equivalent to mathlib's type of graph copies. -/
noncomputable def copiesEquiv (T : SimpleGraph W) (G : SimpleGraph V) :
    ↥(copies T G) ≃ SimpleGraph.Copy T G where
  toFun f := ⟨⟨f.1, fun {_ _} h => ((mem_copies T G f.1).mp f.2).2 _ _ h⟩,
    (mem_copies T G f.1).mp f.2 |>.1⟩
  invFun f := ⟨f, (mem_copies T G f).mpr ⟨f.injective, fun _ _ h => f.toHom.map_adj h⟩⟩
  left_inv f := Subtype.ext rfl
  right_inv f := SimpleGraph.Copy.ext (fun _ => rfl)

set_option maxHeartbeats 1000000 in
/-- The finite set counts exactly mathlib's labelled non-induced copies. -/
theorem card_copies_eq_labelledCopyCount (T : SimpleGraph W) (G : SimpleGraph V) :
    (copies T G).card = G.labelledCopyCount T := by
  classical
  have hh : Fintype.card ↥(copies T G) = (copies T G).card := Fintype.card_coe _
  let e := copiesEquiv T G
  letI : DecidableEq W := Classical.decEq W
  letI : DecidableEq V := Classical.decEq V
  unfold SimpleGraph.labelledCopyCount
  rw [← hh]
  exact Fintype.card_congr e

/-- The vertex type remaining when `v` is deleted. -/
abbrev Rest (v : W) := {w : W // w ∈ ({v}ᶜ : Set W)}

/-- An embedding on the remaining vertices, extended by the image `x` of `v`. -/
noncomputable def extendLeaf (v : W) (f : Rest v → V) (x : V) : W → V :=
  fun w => if h : w = v then x else f ⟨w, by simpa using h⟩

@[simp] theorem extendLeaf_at (v : W) (f : Rest v → V) (x : V) :
    extendLeaf v f x v = x := by
  simp [extendLeaf]

@[simp] theorem extendLeaf_rest (v : W) (f : Rest v → V) (x : V) (w : Rest v) :
    extendLeaf v f x w = f w := by
  have hw : w.1 ≠ v := by
    have hp : w.1 ∉ ({v} : Set W) := w.2
    simpa only [Set.mem_singleton_iff] using hp
  simp [extendLeaf, hw]

/-- Restriction of a graph copy to the induced graph obtained by deleting `v`. -/
theorem restrict_mem_copies (T : SimpleGraph W) (G : SimpleGraph V) (v : W)
    {f : W → V} (hf : f ∈ copies T G) :
    (fun w : Rest v => f w) ∈ copies (T.induce ({v}ᶜ : Set W)) G := by
  obtain ⟨hinj, hadj⟩ := (mem_copies T G f).mp hf
  apply (mem_copies _ _ _).mpr
  constructor
  · intro a b hab
    apply Subtype.ext
    exact hinj hab
  · intro a b hab
    exact hadj a b hab

/-- Any unused neighbour of the image of the unique neighbour extends a copy. -/
theorem extendLeaf_mem_copies (T : SimpleGraph W) (G : SimpleGraph V) (v : W)
    (u : Rest v) (huniq : ∀ w, T.Adj v w → w = u.1)
    {f : Rest v → V} (hf : f ∈ copies (T.induce ({v}ᶜ : Set W)) G)
    {x : V} (hx : x ∈ G.neighborFinset (f u) \ (univ.image f)) :
    extendLeaf v f x ∈ copies T G := by
  obtain ⟨hinj, hadj⟩ := (mem_copies _ _ _).mp hf
  obtain ⟨hnear, hnot⟩ := Finset.mem_sdiff.mp hx
  have hnear' : G.Adj (f u) x := (G.mem_neighborFinset (f u) x).mp hnear
  have hnot' (w : Rest v) : x ≠ f w := by
    intro he
    apply hnot
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, he.symm⟩
  apply (mem_copies T G _).mpr
  constructor
  · intro a b hab
    by_cases ha : a = v
    · by_cases hb : b = v
      · exact ha.trans hb.symm
      · subst a
        let w : Rest v := ⟨b, by simpa using hb⟩
        have hxw : x = f w := by simpa [w, extendLeaf, hb] using hab
        exact False.elim (hnot' w hxw)
    · by_cases hb : b = v
      · subst b
        let w : Rest v := ⟨a, by simpa using ha⟩
        have hxw : x = f w := by simpa [w, extendLeaf, ha] using hab.symm
        exact False.elim (hnot' w hxw)
      · let wa : Rest v := ⟨a, by simpa using ha⟩
        let wb : Rest v := ⟨b, by simpa using hb⟩
        have hfw : f wa = f wb := by simpa [wa, wb, extendLeaf, ha, hb] using hab
        exact congrArg Subtype.val (hinj hfw)
  · intro a b hab
    by_cases ha : a = v
    · subst a
      have hb : b = u.1 := huniq b hab
      subst b
      simpa using hnear'.symm
    · by_cases hb : b = v
      · subst b
        have ha' : a = u.1 := huniq a hab.symm
        subst a
        simpa using hnear'
      · let wa : Rest v := ⟨a, by simpa using ha⟩
        let wb : Rest v := ⟨b, by simpa using hb⟩
        have hh : G.Adj (f wa) (f wb) := hadj wa wb hab
        simpa [wa, wb, extendLeaf, ha, hb] using hh

/-- The degree-one extension inequality.  The parameter `k` bounds the number
of already used vertices; the loss in each step is therefore at most `k`. -/
theorem leaf_step (T : SimpleGraph W) (G : SimpleGraph V) (v : W)
    (u : Rest v) (huniq : ∀ w, T.Adj v w → w = u.1)
    (d k : ℕ) (hmin : ∀ z, d ≤ G.degree z) (hk : Fintype.card (Rest v) ≤ k) :
    (d-k) * (copies (T.induce ({v}ᶜ : Set W)) G).card ≤ (copies T G).card := by
  classical
  let S := copies T G
  let S' := copies (T.induce ({v}ᶜ : Set W)) G
  let res : (W → V) → (Rest v → V) := fun f w => f w
  have hmap : ∀ f ∈ S, res f ∈ S' := by
    intro f hf
    exact restrict_mem_copies T G v hf
  have hfibre : ∀ f ∈ S', d-k ≤ #({g ∈ S | res g = f}) := by
    intro f hf
    let choices := G.neighborFinset (f u) \ (univ.image f)
    have himage : #(univ.image f) ≤ Fintype.card (Rest v) := by
      exact Finset.card_image_le.trans (by simp)
    have hchoices : d-k ≤ choices.card := by
      have hh := Finset.le_card_sdiff (univ.image f) (G.neighborFinset (f u))
      have hd := hmin (f u)
      change d ≤ #(G.neighborFinset (f u)) at hd
      change d-k ≤ #(G.neighborFinset (f u) \ univ.image f)
      omega
    have hextinj : Function.Injective (extendLeaf v f) := by
      intro x y he
      have hh := congrFun he v
      simpa using hh
    have hsub : choices.image (extendLeaf v f) ⊆ {g ∈ S | res g = f} := by
      intro g hg
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
      apply Finset.mem_filter.mpr
      refine ⟨extendLeaf_mem_copies T G v u huniq hf hx, ?_⟩
      funext w
      exact extendLeaf_rest v f x w
    have hh := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hextinj] at hh
    exact hchoices.trans hh
  exact Finset.mul_card_image_le_card_of_maps_to hmap (d-k) hfibre

end E571TreeCount

#print axioms E571TreeCount.leaf_step
