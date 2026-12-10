import Submission.E713.MixedLinkDefs

/-! # Restriction to two sides of an ordinary simple graph

The relation may even omit host edges. The sides must be embedded disjointly
for the two injective label maps to give a single injective graph homomorphism.
-/
namespace E713.MixedLink
open Finset
open scoped Classical SimpleGraph
noncomputable section
variable {X Y Z : Type*} {d : Data X Y} {G : SimpleGraph Z}

theorem free_of_graph (hf : J.Free G) (x : X ↪ Z) (y : Y ↪ Z)
    (hxy : ∀ i j, x i ≠ y j) (edge : ∀ i j, d.G i j → G.Adj (x i) (y j)) : d.Free := by
  rintro ⟨w,p,hw⟩
  let f : VJ → Z := Sum.elim (fun a ↦ y (p a)) (fun u ↦ x (w u))
  have hi : Function.Injective f := Sum.elim_injective.mpr
    ⟨y.injective.comp p.injective,x.injective.comp w.injective,fun a u he ↦ hxy _ _ he.symm⟩
  apply hf
  refine ⟨⟨⟨f,?_⟩,hi⟩⟩
  rintro (a|⟨g,i⟩) (a'|⟨g',i'⟩) h
  · exact h.elim
  · exact (edge _ _ (hw a g' i' h)).symm
  · exact edge _ _ (hw a' g i h)
  · exact h.elim

/-- Original point codegrees only go down on restriction. No inducedness is used. -/
theorem common_le_graph_cn [Fintype X] [Fintype Z] (x : X ↪ Z) (y : Y ↪ Z)
    (edge : ∀ i j, d.G i j → G.Adj (x i) (y j)) {h t : Y} (hne : h ≠ t) :
    (d.common h t).card ≤ cn G (y h) (y t) := by
  rw [cn,if_neg (y.injective.ne hne)]
  apply card_le_card_of_injOn x _ x.injective.injOn
  intro i hi
  obtain ⟨hh,ht⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (edge _ _ (mem_filter.mp hh).2).symm,
    (G.mem_neighborFinset _ _).mpr (edge _ _ (mem_filter.mp ht).2).symm⟩

/-- A bipartite cut, retaining the two original vertex subtypes. -/
def cut (G : SimpleGraph Z) (xs ys : Finset Z) (W : Finset (Pair xs)) (H : Finset ys)
    (I : SimpleGraph ys) : Data xs ys := ⟨fun x y ↦ G.Adj x.val y.val,W,H,I⟩

theorem free_cut (hf : J.Free G) {xs ys : Finset Z} (hd : Disjoint xs ys)
    (W : Finset (Pair xs)) (H : Finset ys) (I : SimpleGraph ys) : (cut G xs ys W H I).Free := by
  apply free_of_graph hf (Function.Embedding.subtype _) (Function.Embedding.subtype _)
  · rintro ⟨a,ha⟩ ⟨b,hb⟩ rfl
    exact disjoint_left.mp hd ha hb
  · exact fun _ _ ↦ id

end
end E713.MixedLink
