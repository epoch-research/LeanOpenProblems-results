import Submission.ESShape

/-! Representation of finite rooted trees by the edge joins of `ES.Twig`. -/

namespace ES
open SimpleGraph

/-- Cutting the edge `r–s` leaves two induced trees, with no other edge across the cut. -/
private theorem splitEdge {V : Type} {T : SimpleGraph V} (hT : T.IsTree) {r s : V}
    (hrs : T.Adj r s) : ∃ S : Set V, r ∈ S ∧ s ∉ S ∧
      (T.induce S).IsTree ∧ (T.induce Sᶜ).IsTree ∧
      ∀ x ∈ S, ∀ y ∉ S, T.Adj x y ↔ x = r ∧ y = s := by
  classical
  let D := T.deleteEdges {s(r, s)}
  let C := D.connectedComponentMk
  have hne : C r ≠ C s := fun h =>
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hrs)
      (ConnectedComponent.exact h)
  have step {x y : V} (hxy : T.Adj x y) :
      C x = C y ∨ (x = r ∧ y = s) ∨ (x = s ∧ y = r) := by
    by_cases he : s(x, y) = s(r, s)
    · exact Or.inr (Sym2.eq_iff.mp he)
    · have hd : D.Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
      exact Or.inl (ConnectedComponent.sound hd.reachable)
  -- Every walk out of `r` stays in the union of the two components.
  have cover (v : V) : C v = C r ∨ C v = C s := by
    have h := (reachable_iff_reflTransGen r v).mp (hT.connected r v)
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hxy ih =>
      rcases step hxy with h | ⟨_, hy⟩ | ⟨_, hy⟩
      · rwa [← h]
      · exact Or.inr (congrArg C hy)
      · exact Or.inl (congrArg C hy)
  have hcompl : (C r).suppᶜ = (C s).supp := by
    ext v
    change (C v ≠ C r) ↔ C v = C s
    exact ⟨(cover v).resolve_left, fun h h' => hne (h'.symm.trans h)⟩
  have tree (c : D.ConnectedComponent) : (T.induce c.supp).IsTree := by
    refine ⟨?_, hT.isAcyclic.induce _⟩
    apply c.connected_toSimpleGraph.mono
    intro x y h
    exact (deleteEdges_le (G := T) {s(r, s)}) (show D.Adj x.val y.val from h)
  refine ⟨(C r).supp, rfl, hne.symm, tree _, by rw [hcompl]; exact tree _, ?_⟩
  intro x hx y hy
  change C x = C r at hx
  change C y ≠ C r at hy
  constructor
  · intro hxy
    rcases step hxy with h | h | ⟨_, hyr⟩
    · exact (hy (h.symm.trans hx)).elim
    · exact h
    · exact (hy (congrArg C hyr)).elim
  · rintro ⟨rfl, rfl⟩
    exact hrs

/-- Combine representations on opposite sides of a cut by grafting at its sole edge. -/
private theorem graftAtCut {V : Type} {T : SimpleGraph V} {S : Set V} {r s : V}
    (hr : r ∈ S) (hs : s ∉ S)
    (cut : ∀ x ∈ S, ∀ y ∉ S, T.Adj x y ↔ x = r ∧ y = s)
    {a b : Twig} (e : a.graph ≃g T.induce S) (f : b.graph ≃g T.induce Sᶜ)
    (her : e a.root = ⟨r, hr⟩) (hfs : f b.root = ⟨s, hs⟩) :
    ∃ q : (a.graft b).graph ≃g T, q (a.graft b).root = r := by
  classical
  have cross (x : a.Role) (y : b.Role) :
      T.Adj (e x).val (f y).val ↔ x = a.root ∧ y = b.root := calc
    _ ↔ (e x).val = r ∧ (f y).val = s := cut _ (e x).property _ (f y).property
    _ ↔ e x = ⟨r, hr⟩ ∧ f y = ⟨s, hs⟩ := by simp only [Subtype.ext_iff]
    _ ↔ _ := by rw [← her, ← hfs, e.injective.eq_iff, f.injective.eq_iff]
  let q : (a.graft b).graph ≃g T := {
    toEquiv := (e.toEquiv.sumCongr f.toEquiv).trans (Equiv.Set.sumCompl S)
    map_rel_iff' := by
      intro x y
      change a.Role ⊕ b.Role at x y
      cases x with
      | inl x => cases y with
        | inl y => exact e.map_adj_iff
        | inr y => exact cross x y
      | inr x => cases y with
        | inl y => exact (T.adj_comm _ _).trans (cross y x)
        | inr y => exact f.map_adj_iff }
  exact ⟨q, congrArg Subtype.val her⟩

/-- Every finite tree with a chosen root has a root-preserving Twig representation. -/
theorem represent {V : Type} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    ∃ t : Twig, ∃ e : t.graph ≃g T, e t.root = r := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · let e : Twig.one.graph ≃g T := {
      toFun := fun _ => r
      invFun := fun _ => ()
      left_inv := by rintro ⟨⟩; rfl
      right_inv := fun _ => hV.elim _ _
      map_rel_iff' := by
        intro x y
        change T.Adj r r ↔ False
        exact iff_false_intro T.irrefl }
    exact ⟨.one, e, rfl⟩
  · obtain ⟨s, hrs⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
    obtain ⟨S, hr, hs, hL, hR, cut⟩ := splitEdge hT hrs
    obtain ⟨a, e, he⟩ := represent (T.induce S) hL ⟨r, hr⟩
    obtain ⟨b, f, hf⟩ := represent (T.induce Sᶜ) hR ⟨s, hs⟩
    exact ⟨.graft a b, graftAtCut hr hs cut e f he hf⟩
termination_by Fintype.card V
decreasing_by
  classical
  · exact Fintype.card_subtype_lt hs
  · exact Fintype.card_subtype_lt (Set.notMem_compl_iff.mpr hr)

end ES
