import Submission.AbundanceExtension

/-! # Exposing a frame in a dense family

A connected frame of `f` edges has at most `|V| * D^f` possible views. Fix
one actual view by averaging. In the selected fibre the remaining `e-f`
vertices still have the expected joint density; no independence of their
labels is asserted. These estimates apply to a subpopulation already pruned
at exceptional labels using `card_vertex_in`.
-/
namespace E571.Abundance.Position
open Finset SimpleGraph
noncomputable section

variable {A V : Type*} {T : SimpleGraph A} {G : SimpleGraph V} {D d K L : ℕ}
variable (p : Position T)

open scoped Classical in
/-- Extensions in a given population of one prescribed frame map. -/
def extensions (F : Finset (A → V)) (g : p.Vertex → V) := F.filter fun f => p.view f = g

@[simp] lemma mem_extensions {F : Finset (A → V)} {f : A → V} {g : p.Vertex → V} :
    f ∈ p.extensions F g ↔ f ∈ F ∧ p.view f = g := by classical simp [extensions]

variable [Fintype A] [Fintype V]

open scoped Classical in
lemma card_extensions_le (hT : T.IsTree) (deg : ∀ x, G.degree x ≤ D) (F : Finset (A → V))
    (hom : MapsEdges T G F) (g : p.Vertex → V) : #(p.extensions F g) ≤ D^(T.edgeFinset.card - p.edges) := by
  apply p.card_extensions hT deg
  · intro f hf; exact hom f ((p.mem_extensions.mp hf).1)
  · intro f hf k hk; exact (p.mem_extensions.mp hf).2.trans (p.mem_extensions.mp hk).2.symm

open scoped Classical in
/-- In one fixed fibre, pinning **one named role off the frame** saves one
more degree factor. In particular `X` can be the singleton of a prescribed label. -/
theorem card_extensions_vertex_in (hT : T.IsTree) (deg : ∀ x, G.degree x ≤ D)
    (F : Finset (A → V)) (hom : MapsEdges T G F) (fix : ∀ f ∈ F, ∀ k ∈ F, p.view f = p.view k)
    (a : A) (outside : ∀ b, a ≠ p.place b) (X : Finset V) (pin : ∀ f ∈ F, f a ∈ X) :
    #F ≤ #X * D^(T.edgeFinset.card - p.edges - 1) := by
  classical
  let S := univ.map p.place.toEmbedding
  have ha : a ∉ S := by
    intro hm; obtain ⟨b,_,he⟩ := mem_map.mp hm; exact outside b he.symm
  have h := card_frame_vertex_in hT.preconnected deg S a X F hom (by
    intro f hf k hk v hv; obtain ⟨b,_,rfl⟩ := mem_map.mp hv; exact congrFun (fix f hf k hk) b) pin
  have h₁ := hT.card_edgeFinset
  have h₂ := (p.isTree hT).card_edgeFinset
  have sz : #(insert a S) = Fintype.card p.Vertex + 1 := by simp [card_insert_of_notMem ha,S]
  have eqn : Fintype.card A - #(insert a S) = T.edgeFinset.card - p.edges - 1 := by unfold edges; omega
  rwa [eqn] at h

omit [Fintype A] in
open scoped Classical in
/-- Distinct labelled frames, with no multiplicity for the missing vertices. -/
theorem card_views (hT : T.IsTree) (deg : ∀ x, G.degree x ≤ D) (F : Finset (A → V)) (hom : MapsEdges T G F) :
    #(F.image p.view) ≤ Fintype.card V * D^p.edges := by
  apply card_tree (p.isTree hT) deg
  intro g hg x y hxy; obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
  exact hom f hf (p.place.toHom.map_adj hxy)

omit [Fintype A] in
open scoped Classical in
/-- Fix an actual nonempty fibre while retaining at least the average number
of extensions; this holds before converting `D` to the degree scale `K*d`. -/
theorem exists_large_frame (hT : T.IsTree) (deg : ∀ x, G.degree x ≤ D) (F : Finset (A → V))
    (hom : MapsEdges T G F) (hF : F.Nonempty) : ∃ g ∈ F.image p.view,
    #F ≤ (Fintype.card V * D^p.edges) * #(p.extensions F g) := by
  classical
  obtain ⟨g,hg,hm⟩ := (F.image p.view).exists_max_image (fun k => #(p.extensions F k)) (hF.image _)
  have bound := card_le_mul_card_image (f := p.view) F #(p.extensions F g) hm
  exact ⟨g,hg,by rw [Nat.mul_comm]; exact bound.trans (Nat.mul_le_mul_left _ (p.card_views hT deg F hom))⟩

open scoped Classical in
/-- A density of `1/L` on the full `|V| * d^e` scale gives at least
`d^(e-f) / (L*K^f)` extensions at one connected frame. -/
theorem exists_dense_frame (hT : T.IsTree) (deg : ∀ x, G.degree x ≤ K*d) (F : Finset (A → V))
    (hom : MapsEdges T G F) (hn : 0 < Fintype.card V) (hd : 0 < d)
    (dense : Fintype.card V * d^T.edgeFinset.card ≤ L*#F) : ∃ g ∈ F.image p.view,
    d^(T.edgeFinset.card-p.edges) ≤ (L*K^p.edges) * #(p.extensions F g) := by
  classical
  have hF : F.Nonempty := by
    rw [← card_pos]; by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at dense
    exact (Nat.mul_pos hn (Nat.pow_pos hd)).not_ge dense
  obtain ⟨g,hg,hh⟩ := p.exists_large_frame hT deg F hom hF
  refine ⟨g,hg,Nat.le_of_mul_le_mul_left (c := Fintype.card V * d^p.edges) ?_ (Nat.mul_pos hn (Nat.pow_pos hd))⟩
  calc
    _ = Fintype.card V * d^T.edgeFinset.card := by rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le (p.edges_le hT)]
    _ ≤ L*#F := dense
    _ ≤ _ := Nat.mul_le_mul_left L hh
    _ = _ := by rw [mul_pow]; ring

end
end E571.Abundance.Position
