import Submission.TreeCountTree

/-!
# A rooted greedy tree-embedding lemma

Any finite tree can be embedded with any prescribed root image into a
finite host whose minimum degree is at least the number of tree edges.
This is a useful component of breadth-first, tree-based theta upper bounds.
Copies here are injective graph homomorphisms, not induced embeddings.
-/

open Finset SimpleGraph
open scoped Classical

universe u v

namespace E571ThetaFamilyTreeEmbed

/-- Any nontrivial finite tree has a leaf away from a prescribed root. -/
theorem exists_leaf_ne_root {W : Type u} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] [Nontrivial W] (htree : T.IsTree) (r : W) :
    ∃ w : W, w ≠ r ∧ T.degree w = 1 := by
  obtain ⟨a, b, hab, ha, hb⟩ := htree.exists_ne_and_degree_eq_one
  by_cases har : a = r
  · refine ⟨b, ?_, hb⟩
    intro hbr
    exact hab (har.trans hbr.symm)
  · exact ⟨a, har, ha⟩

set_option maxHeartbeats 1000000 in
/-- A tree on `m` vertices embeds with any prescribed root image into a
finite graph of minimum degree at least `m-1`. -/
theorem exists_rooted_tree_copy {W : Type u} {V : Type v}
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (htree : T.IsTree) (r : W)
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hmin : ∀ w, Fintype.card W - 1 ≤ G.degree w) :
    ∃ f : T.Copy G, f r = z := by
  classical
  have haux : ∀ m : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (T : SimpleGraph W) [DecidableRel T.Adj], Fintype.card W = m → T.IsTree →
      ∀ (r : W) (z : V), (∀ w, Fintype.card W - 1 ≤ G.degree w) →
        ∃ f : T.Copy G, f r = z := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W instW instEq T instT hcard htree r z hmin
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      by_cases hone : Fintype.card W = 1
      · haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        let f : W → V := fun _ => z
        have hinj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
        have hadj : ∀ x y, T.Adj x y → G.Adj (f x) (f y) := by
          intro x y hxy
          have heq : x = y := Subsingleton.elim _ _
          subst y
          exact False.elim (T.irrefl hxy)
        exact ⟨⟨⟨f, fun {_ _} h => hadj _ _ h⟩, hinj⟩, rfl⟩
      · have hgt : 1 < Fintype.card W := by omega
        letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hgt
        obtain ⟨leaf, hleafr, hleaf⟩ := exists_leaf_ne_root T htree r
        obtain ⟨parent, hparent, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hleaf
        let R := E571TreeCount.Rest leaf
        let r' : R := ⟨r, by simpa using hleafr.symm⟩
        let parent' : R := ⟨parent, by simpa using hparent.ne.symm⟩
        let T' : SimpleGraph R := T.induce ({leaf}ᶜ : Set W)
        have htree' : T'.IsTree :=
          ⟨htree.connected.induce_compl_singleton_of_degree_eq_one hleaf,
            htree.isAcyclic.induce _⟩
        have hrest : Fintype.card R + 1 = Fintype.card W := by
          have hh := Fintype.card_compl_set ({leaf} : Set W)
          simp only [Fintype.card_unique] at hh
          change Fintype.card R = Fintype.card W - 1 at hh
          omega
        have hlt : Fintype.card R < m := by omega
        have hmin' : ∀ w, Fintype.card R - 1 ≤ G.degree w := by
          intro w
          have h := hmin w
          omega
        obtain ⟨g, hgroot⟩ := ih (Fintype.card R) hlt R T' rfl htree' r' z hmin'
        let f : R → V := g
        have hf : f ∈ E571TreeCount.copies T' G := by
          apply (E571TreeCount.mem_copies T' G f).mpr
          exact ⟨g.injective, fun _ _ h => g.toHom.map_adj h⟩
        let used : Finset V := univ.image f
        have hfinj : Function.Injective f := g.injective
        have hused : used.card = Fintype.card R := by
          change #(univ.image f) = Fintype.card R
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
        have hu : f parent' ∈ used := Finset.mem_image.mpr ⟨parent', Finset.mem_univ _, rfl⟩
        have herase : #(used.erase (f parent')) + 1 = used.card := Finset.card_erase_add_one hu
        have hltchoices : #(used.erase (f parent')) < #(G.neighborFinset (f parent')) := by
          rw [G.card_neighborFinset_eq_degree]
          have hd := hmin (f parent')
          omega
        obtain ⟨x, hxadj, hxavoid⟩ := Finset.exists_mem_notMem_of_card_lt_card hltchoices
        have hxne : x ≠ f parent' := ((G.mem_neighborFinset (f parent') x).mp hxadj).ne.symm
        have hxused : x ∉ used := by
          intro hx
          exact hxavoid (Finset.mem_erase.mpr ⟨hxne, hx⟩)
        have hcopy : E571TreeCount.extendLeaf leaf f x ∈ E571TreeCount.copies T G := by
          apply E571TreeCount.extendLeaf_mem_copies T G leaf parent'
            (by simpa [parent'] using huniq) hf
          apply Finset.mem_sdiff.mpr
          refine ⟨?_, ?_⟩
          · have hh : G.Adj (f parent') x := (G.mem_neighborFinset (f parent') x).mp hxadj
            simpa only [SimpleGraph.mem_neighborFinset] using hh
          · intro hx
            obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hx
            apply hxused
            exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩
        have hroot : E571TreeCount.extendLeaf leaf f x r = z := by
          have h := E571TreeCount.extendLeaf_rest leaf f x r'
          exact h.trans hgroot
        exact ⟨(E571TreeCount.copiesEquiv T G) ⟨_, hcopy⟩, hroot⟩
  exact haux (Fintype.card W) W T rfl htree r z hmin

end E571ThetaFamilyTreeEmbed
