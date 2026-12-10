import Submission.Shape

/-! # Realizing finite trees by rooted shapes

Cutting a root edge gives two smaller rooted trees. If their shapes are `t` and `u`,
the shape of the original tree is `weld t (adjoin u)`: the two pools in the weld
keep the copies disjoint, and the adjoin supplies the cut edge.
-/

namespace E548

open SimpleGraph

/-- Splitting a tree at `rq`. The only edge oriented from `U` to its complement is `rq`. -/
private theorem tree_cut {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) {r q : A}
    (hrq : T.Adj r q) : ∃ U : Set A, r ∈ U ∧ q ∉ U ∧ (T.induce U).IsTree ∧
      (T.induce Uᶜ).IsTree ∧ ∀ a ∈ U, ∀ b ∉ U, T.Adj a b → a = r ∧ b = q := by
  classical
  let D := T.deleteEdges {s(r, q)}
  have sep : ¬ D.Reachable r q :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hrq)
  have cover (a : A) : D.Reachable r a ∨ D.Reachable q a := by
    have h := (reachable_iff_reflTransGen r a).mp (ht.connected r a)
    induction h with
    | refl => exact Or.inl .rfl
    | @tail b c _ hbc ih =>
      by_cases he : s(b, c) = s(r, q)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr .rfl
        · exact Or.inl .rfl
      · have hd : D.Adj b c := deleteEdges_adj.mpr ⟨hbc, he⟩
        exact ih.imp (·.trans hd.reachable) (·.trans hd.reachable)
  let U := (D.connectedComponentMk r).supp
  have memC (w a : A) : a ∈ (D.connectedComponentMk w).supp ↔ D.Reachable w a :=
    ConnectedComponent.eq.trans reachable_comm
  have hq : q ∉ U := fun h ↦ sep ((memC r q).mp h)
  have hcompl : Uᶜ = (D.connectedComponentMk q).supp := by
    ext a
    change (a ∉ (D.connectedComponentMk r).supp) ↔ _
    rw [memC, memC]
    exact ⟨(cover a).resolve_left, fun hq' hr' ↦ sep (hr'.trans hq'.symm)⟩
  have tree (a : A) : (T.induce (D.connectedComponentMk a).supp).IsTree := by
    have inc : (D.connectedComponentMk a).toSimpleGraph ≤ T.induce (D.connectedComponentMk a).supp :=
      fun u v hab ↦ (deleteEdges_adj.mp (show D.Adj u.val v.val from hab)).1
    exact ⟨(D.connectedComponentMk a).connected_toSimpleGraph.mono inc, ht.isAcyclic.induce _⟩
  refine ⟨U, rfl, hq, tree r, hcompl ▸ tree q, ?_⟩
  intro a ha b hb hab
  have he : s(a, b) = s(r, q) := by
    by_contra hn
    have hd : D.Adj a b := deleteEdges_adj.mpr ⟨hab, hn⟩
    exact hb ((memC r b).mpr (((memC r a).mp ha).trans hd.reachable))
  exact (Sym2.eq_iff.mp he).resolve_right (fun h ↦ hq (h.1 ▸ ha))

/-- Paste copies of the two induced subgraphs of a partition. Cross edges must map to edges,
and the images of the two sides must be disjoint. -/
private theorem paste_copies {A V : Type*} {T : SimpleGraph A} {G : SimpleGraph V} {U : Set A}
    (f : (T.induce U).Copy G) (g : (T.induce Uᶜ).Copy G)
    (cross : ∀ (a : U) (b : ↥Uᶜ), T.Adj a.val b.val → G.Adj (f a) (g b))
    (apart : ∀ (a : U) (b : ↥Uᶜ), f a ≠ g b) :
    ∃ F : T.Copy G, (∀ a : U, F a = f a) ∧ (∀ b : ↥Uᶜ, F b = g b) := by
  classical
  let F (a : A) := if h : a ∈ U then f ⟨a, h⟩ else g ⟨a, h⟩
  refine ⟨⟨⟨F, ?_⟩, ?_⟩, fun a ↦ dif_pos a.property, fun b ↦ dif_neg b.property⟩
  · intro a b hab
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · simpa only [F, dif_pos ha, dif_pos hb, Copy.toHom_apply] using
        f.toHom.map_adj (show (T.induce U).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
    · simpa only [F, dif_pos ha, dif_neg hb] using cross ⟨a, ha⟩ ⟨b, hb⟩ hab
    · simpa only [F, dif_neg ha, dif_pos hb] using (cross ⟨b, hb⟩ ⟨a, ha⟩ hab.symm).symm
    · simpa only [F, dif_neg ha, dif_neg hb, Copy.toHom_apply] using
        g.toHom.map_adj (show (T.induce Uᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
  · intro a b hab
    change F a = F b at hab
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · exact congrArg Subtype.val (f.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩)
        (by simpa only [F, dif_pos ha, dif_pos hb, Copy.toHom_apply] using hab))
    · exact (apart ⟨a, ha⟩ ⟨b, hb⟩ (by simpa only [F, dif_pos ha, dif_neg hb] using hab)).elim
    · exact (apart ⟨b, hb⟩ ⟨a, ha⟩ (by simpa only [F, dif_neg ha, dif_pos hb] using hab.symm)).elim
    · exact congrArg Subtype.val (g.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩)
        (by simpa only [F, dif_neg ha, dif_neg hb, Copy.toHom_apply] using hab))

private def pointCopy {A V : Type*} [Subsingleton A] (T : SimpleGraph A) (G : SimpleGraph V)
    (x : V) : T.Copy G :=
  ⟨⟨fun _ ↦ x, fun {a b} hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩,
    fun a b _ ↦ Subsingleton.elim a b⟩

/-- A fit gives a copy rooted at `x`, with every non-root vertex placed in the pool. -/
def Shape.Realizes {A V : Type*} [DecidableEq V] (t : Shape) (T : SimpleGraph A) (r : A)
    (G : SimpleGraph V) : Prop :=
  ∀ (x : V) (S : Finset V), x ∉ S → t.Fits G x S →
    ∃ f : T.Copy G, f r = x ∧ ∀ a, a ≠ r → f a ∈ S

/-- The weld reserves the right pool for the whole child branch (including its root). -/
private theorem realizes_cut {A V : Type*} [DecidableEq V] {T : SimpleGraph A} {G : SimpleGraph V}
    {U : Set A} {r q : A} (hr : r ∈ U) (hq : q ∉ U)
    (cut : ∀ a ∈ U, ∀ b ∉ U, T.Adj a b → a = r ∧ b = q) {t u : Shape}
    (ht : t.Realizes (T.induce U) ⟨r, hr⟩ G) (hu : u.Realizes (T.induce Uᶜ) ⟨q, hq⟩ G) :
    (t.weld u.adjoin).Realizes T r G := by
  intro x S hx hfit
  obtain ⟨L, hL, R, hR, hLR, hfitL, z, hz, hxz, hfitR⟩ := hfit
  obtain ⟨f, hfr, hf⟩ := ht x L (fun h ↦ hx (hL h)) hfitL
  obtain ⟨g, hgq, hg⟩ := hu z (R.erase z) (by simp) hfitR
  have inR (b : ↥Uᶜ) : g b ∈ R := by
    by_cases h : b = ⟨q, hq⟩
    · simpa only [h, hgq] using hz
    · exact Finset.mem_of_mem_erase (hg b h)
  obtain ⟨F, hFl, hFr⟩ := paste_copies f g (fun a b hab ↦ by
    obtain ⟨ha, hb⟩ := cut a a.property b b.property hab
    rw [show a = ⟨r, hr⟩ from Subtype.ext ha, show b = ⟨q, hq⟩ from Subtype.ext hb, hfr, hgq]
    exact hxz) (fun a b ↦ by
      by_cases h : a = ⟨r, hr⟩
      · rw [h, hfr]
        exact fun he ↦ hx (he ▸ hR (inR b))
      · exact fun he ↦ Finset.disjoint_left.mp hLR (hf a h) (he ▸ inR b))
  refine ⟨F, (hFl ⟨r, hr⟩).trans hfr, ?_⟩
  intro a har
  by_cases ha : a ∈ U
  · rw [hFl ⟨a, ha⟩]
    exact hL (hf _ (fun he ↦ har (congrArg Subtype.val he)))
  · rw [hFr ⟨a, ha⟩]
    exact hR (inR _)

universe u v

/-- Every finite tree with a specified root has a shape. The shape is chosen before the
host graph; any fit of it realizes a rooted copy there. -/
theorem shape_of_tree {A : Type u} [Fintype A] (T : SimpleGraph A) (ht : T.IsTree) (r : A) :
    ∃ t : Shape, t.edges + 1 = Fintype.card A ∧
      ∀ {V : Type v} [DecidableEq V] (G : SimpleGraph V), t.Realizes T r G := by
  classical
  induction hn : Fintype.card A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    rcases subsingleton_or_nontrivial A with hs | hnt
    · let _ := uniqueOfSubsingleton r
      have hc : Fintype.card A = 1 := Fintype.card_unique
      refine ⟨.one, by change 0 + 1 = n; omega, ?_⟩
      intro V _ G x S _ _
      exact ⟨pointCopy T G x, rfl, fun a ha ↦ (ha (hs.elim a r)).elim⟩
    · obtain ⟨q, hrq⟩ := ht.connected.preconnected.exists_adj_of_nontrivial r
      obtain ⟨U, hr, hq, h₁, h₂, cut⟩ := tree_cut ht hrq
      have l₁ : Fintype.card U < Fintype.card A := Fintype.card_subtype_lt hq
      have l₂ : Fintype.card (↥Uᶜ) < Fintype.card A :=
        Fintype.card_subtype_lt (x := r) (fun h ↦ h hr)
      obtain ⟨t, ht', fit₁⟩ := ih (Fintype.card U) (by omega) (T.induce U) h₁ ⟨r, hr⟩ rfl
      obtain ⟨u, hu', fit₂⟩ := ih (Fintype.card (↥Uᶜ)) (by omega) (T.induce Uᶜ) h₂ ⟨q, hq⟩ rfl
      refine ⟨t.weld u.adjoin, ?_, fun G ↦ realizes_cut hr hq cut (fit₁ G) (fit₂ G)⟩
      change t.edges + (u.edges + 1) + 1 = n
      have hc := Fintype.card_compl_set U
      omega

/-- Remove a leaf and root the remaining shape at its parent. The leaf may then be placed
at `y`, because a fit at `x` places no other vertex outside `S`. -/
theorem leaf_shape {A V : Type*} [Fintype A] [Nontrivial A] [DecidableEq V]
    (T : SimpleGraph A) (ht : T.IsTree) (G : SimpleGraph V) :
    ∃ t : Shape, t.edges + 2 = Fintype.card A ∧
      ∀ (x y : V) (S : Finset V), G.Adj x y → x ∉ S → y ∉ S → t.Fits G x S → T.IsContained G := by
  classical
  obtain ⟨v, hv⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hvp, only_p⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  let p' : ↥({v}ᶜ : Set A) := ⟨p, hvp.ne.symm⟩
  have ht' : (T.induce {v}ᶜ).IsTree :=
    ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv, ht.isAcyclic.induce _⟩
  obtain ⟨t, hsize, hreal⟩ := shape_of_tree (T.induce {v}ᶜ) ht' p'
  refine ⟨t, ?_, ?_⟩
  · rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set A)] at hsize
    omega
  · intro x y S hxy hx hy hfit
    obtain ⟨g, hroot, hrest⟩ := hreal G x S hx hfit
    let f : (T.induce {v}).Copy G := pointCopy _ _ y
    obtain ⟨F, _⟩ := paste_copies f g (fun a b hab ↦ by
      have ha : a.val = v := a.property
      have hb : b = p' := Subtype.ext (only_p b (by simpa only [ha] using hab))
      change G.Adj y (g b)
      simpa only [hb, hroot] using hxy.symm) (fun _ b ↦ by
        change y ≠ g b
        by_cases hb : b = p'
        · simpa only [hb, hroot] using hxy.ne.symm
        · exact fun he ↦ hy (he ▸ hrest b hb))
    exact ⟨F⟩

end E548
