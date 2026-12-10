import Submission.AbundanceCopies

/-! # Upper bounds with a prescribed frame

These bounds even hold for arbitrary families of homomorphisms. Starting at
any nonempty fixed set we repeatedly expose a vertex adjacent to the exposed
set. A fixed *connected subtree* thus costs one degree factor per missing edge.
-/
namespace E571.Abundance
open Finset SimpleGraph
noncomputable section

variable {A V : Type*} [Fintype A] [Fintype V] {T : SimpleGraph A} {G : SimpleGraph V} {D : ℕ}

/-- The maps in the row population need only preserve edges for upper bounds. -/
def MapsEdges (T : SimpleGraph A) (G : SimpleGraph V) (F : Finset (A → V)) : Prop :=
  ∀ f ∈ F, ∀ ⦃x y⦄, T.Adj x y → G.Adj (f x) (f y)

/-- All the rows have exactly the same labels on this frame. -/
def AgreeOn (S : Finset A) (F : Finset (A → V)) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ x ∈ S, f x = g x


private lemma crossing (hc : T.Preconnected) (S : Finset A) (hs : S.Nonempty) (hne : S ≠ univ) :
    ∃ u ∈ S, ∃ v ∉ S, T.Adj u v := by
  by_contra! h
  obtain ⟨u,hu⟩ := hs
  apply hne; apply eq_univ_of_forall
  intro v
  have path := (T.reachable_iff_reflTransGen ..).mp (hc u v)
  induction path with
  | refl => exact hu
  | tail _ hv ih => exact by_contra (fun hn => h _ ih _ hn hv)

open scoped Classical in
/-- Arbitrary fixed labels on a nonempty (not necessarily connected) set. -/
theorem card_fixed_frame (hc : T.Preconnected) (deg : ∀ v, G.degree v ≤ D)
    (S : Finset A) (hs : S.Nonempty) (F : Finset (A → V)) (hom : MapsEdges T G F)
    (fix : AgreeOn S F) : #F ≤ D^(Fintype.card A - #S) := by
  classical
  by_cases done : S = univ
  · subst S; simp only [card_univ, Nat.sub_self, pow_zero]
    exact card_le_one.mpr (fun f hf g hg => funext fun a => fix f hf g hg a (mem_univ _))
  obtain ⟨u,hu,v,hv,ha⟩ := crossing hc S hs done
  obtain empty | ⟨f,hf⟩ := F.eq_empty_or_nonempty
  · simp [empty]
  let next := insert v S
  have size := card_insert_of_notMem hv
  have avail := card_le_univ (insert v S)
  have ar : Fintype.card A - #S = (Fintype.card A - #next) + 1 := by dsimp [next]; omega
  have h := card_le_mul_card_image_of_maps_to (f := fun g : A → V => g v)
    (s := F) (t := G.neighborFinset (f u)) (fun g hg => by
      apply (G.mem_neighborFinset ..).mpr
      rw [fix f hf g hg u hu]; exact hom g hg ha) (D^(Fintype.card A - #next)) (by
        intro z _
        apply card_fixed_frame hc deg next (insert_nonempty ..) _
        · intro g hg; exact hom g (mem_filter.mp hg).1
        · intro g hg k hk a hmem
          obtain ⟨hg,he⟩ := mem_filter.mp hg; obtain ⟨hk,he'⟩ := mem_filter.mp hk
          rcases mem_insert.mp hmem with rfl | hm
          · exact he.trans he'.symm
          · exact fix g hg k hk a hm)
  rw [card_neighborFinset_eq_degree] at h
  rw [ar,pow_succ]
  exact h.trans (Nat.mul_le_mul_left _ (deg _))
termination_by Fintype.card A - #S
decreasing_by omega

open scoped Classical in
/-- With a fixed frame and a *particular* additional role in a set of labels,
only the other, still unexposed, vertices cost degree factors. `S` may be empty. -/
theorem card_frame_vertex_in (hc : T.Preconnected) (deg : ∀ v, G.degree v ≤ D)
    (S : Finset A) (a : A) (X : Finset V) (F : Finset (A → V)) (hom : MapsEdges T G F)
    (fix : AgreeOn S F) (pin : ∀ f ∈ F, f a ∈ X) :
    #F ≤ #X * D^(Fintype.card A - #(insert a S)) := by
  classical
  rw [Nat.mul_comm]
  apply card_le_mul_card_image_of_maps_to pin
  intro x _
  apply card_fixed_frame hc deg (insert a S) (insert_nonempty ..)
  · intro f hf; exact hom f (mem_filter.mp hf).1
  · intro f hf g hg v hv
    obtain ⟨hf,he⟩ := mem_filter.mp hf; obtain ⟨hg,he'⟩ := mem_filter.mp hg
    rcases mem_insert.mp hv with rfl | hv
    · exact he.trans he'.symm
    · exact fix f hf g hg v hv

open scoped Classical in
/-- Anchoring a tree at any specified vertex in `X` (in particular a single label). -/
theorem card_vertex_in (hT : T.IsTree) (deg : ∀ v, G.degree v ≤ D)
    (a : A) (X : Finset V) (F : Finset (A → V)) (hom : MapsEdges T G F)
    (pin : ∀ f ∈ F, f a ∈ X) : #F ≤ #X * D^T.edgeFinset.card := by
  have h := card_frame_vertex_in hT.preconnected deg ∅ a X F hom (by simp [AgreeOn]) pin
  simpa [← hT.card_edgeFinset] using h

open scoped Classical in
/-- In particular, an unrestricted tree (or the connected frame viewed as a tree). -/
theorem card_tree (hT : T.IsTree) (deg : ∀ v, G.degree v ≤ D)
    (F : Finset (A → V)) (hom : MapsEdges T G F) : #F ≤ Fintype.card V * D^T.edgeFinset.card := by
  simpa using card_vertex_in hT deg hT.connected.nonempty.some univ F hom (fun _ _ => mem_univ _)

open scoped Classical in
/-- All extensions of *one* labelled connected test, in the original labelling. -/
theorem Position.card_extensions (p : Position T) (hT : T.IsTree) (deg : ∀ v, G.degree v ≤ D)
    (F : Finset (A → V)) (hom : MapsEdges T G F)
    (fix : ∀ f ∈ F, ∀ g ∈ F, p.view f = p.view g) : #F ≤ D^(T.edgeFinset.card - p.edges) := by
  classical
  let S := univ.map p.place.toEmbedding
  have hs : S.Nonempty := ⟨_,mem_map.mpr ⟨p.connected.nonempty.some,mem_univ _,rfl⟩⟩
  have h := card_fixed_frame hT.preconnected deg S hs F hom (by
    intro f hf g hg a ha; obtain ⟨b,_,rfl⟩ := mem_map.mp ha; exact congrFun (fix f hf g hg) b)
  have hcard : #S = Fintype.card p.Vertex := by simp [S]
  have h₁ := (p.isTree hT).card_edgeFinset
  have h₂ := hT.card_edgeFinset
  have e : Fintype.card A - #S = T.edgeFinset.card - p.edges := by unfold Position.edges; omega
  rwa [e] at h

end
end E571.Abundance
