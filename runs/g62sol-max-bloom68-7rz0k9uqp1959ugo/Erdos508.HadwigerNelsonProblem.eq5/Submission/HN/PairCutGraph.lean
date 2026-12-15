import Submission.HN.PairCutConnected
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The surviving simple graph and its size

The complement of the surviving graph on the root palette is in bijection
with the menu. Thus the connected graph is a tree exactly at the minimum
possible edge count. No graph fundamental group is used.
-/

open Set
open scoped Sym2

namespace HN.Rim

/-- The complete simple graph on the root palette after deleting its menu edges. -/
def survivingGraph (P : Paint) (p : ℂ) : SimpleGraph (P.labels p) where
  Adj i j := i.val ≠ j.val ∧ ({i.val,j.val} : Finset Label) ∉ rootMenu P p
  symm.symm i j h := ⟨h.1.symm, by simpa only [Finset.pair_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

@[simp] theorem survivingGraph_adj (P : Paint) (p : ℂ) (i j : P.labels p) :
    (survivingGraph P p).Adj i j ↔ i.val ≠ j.val ∧
      ({i.val,j.val} : Finset Label) ∉ rootMenu P p := Iff.rfl

@[simp] theorem survivingGraph_compl_adj (P : Paint) (p : ℂ) (i j : P.labels p) :
    (survivingGraph P p)ᶜ.Adj i j ↔ i.val ≠ j.val ∧
      ({i.val,j.val} : Finset Label) ∈ rootMenu P p := by
  classical
  rw [SimpleGraph.compl_adj, survivingGraph_adj]
  simp only [ne_eq, Subtype.ext_iff]
  tauto

/-- With no menu cuts the surviving graph is the complete graph on the palette. -/
theorem survivingGraph_eq_top_of_empty_menu (P : Paint) {p : ℂ} (h : rootMenu P p = ∅) :
    survivingGraph P p = ⊤ := by
  ext i j
  change (i.val ≠ j.val ∧ ({i.val,j.val} : Finset Label) ∉ rootMenu P p) ↔ i ≠ j
  rw [h]
  exact ⟨fun he e ↦ he.1 (congrArg Subtype.val e),
    fun he ↦ ⟨fun e ↦ he (Subtype.ext e), fun hm ↦ hm⟩⟩

theorem connected_survivingGraph (P : Paint) (p : ℂ) : (survivingGraph P p).Connected := by
  classical
  obtain ⟨u, hu⟩ := P.labels_nonempty p
  let u' : P.labels p := ⟨u, hu⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable (survivingGraph P p)).mpr ⟨u', fun v ↦ ?_⟩
  by_contra hnot
  let I := (P.labels p).filter fun i ↦ ∃ hi : i ∈ P.labels p,
    (survivingGraph P p).Reachable u' ⟨i,hi⟩
  have huI : u ∈ I := Finset.mem_filter.mpr ⟨hu, hu, SimpleGraph.Reachable.rfl⟩
  have hvI : v.val ∈ P.labels p \ I := Finset.mem_sdiff.mpr ⟨v.property, fun hv ↦
    hnot ((Finset.mem_filter.mp hv).2.choose_spec)⟩
  have hsub : I ⊆ P.labels p := Finset.filter_subset _ _
  obtain ⟨i, hi, j, hj, hE⟩ := survivingConnected P p I ⟨u, huI⟩ hsub ⟨v.val, hvI⟩
  have hj' := Finset.mem_sdiff.mp hj
  have hij : i ≠ j := fun he ↦ hj'.2 (he ▸ hi)
  have hAdj : (survivingGraph P p).Adj ⟨i, hsub hi⟩ ⟨j, hj'.1⟩ := ⟨hij, hE⟩
  have hPath : (survivingGraph P p).Reachable u' ⟨i, hsub hi⟩ :=
    (Finset.mem_filter.mp hi).2.choose_spec
  exact hj'.2 (Finset.mem_filter.mpr ⟨hj'.1, hj'.1, hPath.trans hAdj.reachable⟩)

/-- An equality of two two-element finsets gives equality of the unordered
pairs. The distinctness of the first two entries suffices. -/
theorem pair_eq_cases {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (h : ({a,b} : Finset α) = {c,d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by
    have hmem : a ∈ ({c,d} : Finset α) := h ▸ Finset.mem_insert_self _ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hb : b = c ∨ b = d := by
    have hmem : b ∈ ({c,d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hab (ha.trans hb.symm)).elim

/-- The deleted edges and the menu entries are exactly the same unordered pairs. -/
noncomputable def cutEdgesEquivMenu (P : Paint) (p : ℂ) :
    (survivingGraph P p)ᶜ.edgeSet ≃ rootMenu P p := by
  let I := P.labels p
  let G := survivingGraph P p
  let f (e : Sym2 I) : Finset Label := (e.map Subtype.val).toFinset
  have hmem (e : Sym2 I) : e ∈ Gᶜ.edgeSet → f e ∈ rootMenu P p := by
    refine e.inductionOn fun a b h ↦ ?_
    simpa only [f, Sym2.map_mk, Sym2.toFinset_mk_eq] using
      ((survivingGraph_compl_adj P p a b).mp ((SimpleGraph.mem_edgeSet Gᶜ).mp h)).2
  have hinj (e g : Sym2 I) : e ∈ Gᶜ.edgeSet → g ∈ Gᶜ.edgeSet → f e = f g → e = g := by
    refine Sym2.inductionOn₂ e g fun a b c d he _ h ↦ ?_
    have hab := ((survivingGraph_compl_adj P p a b).mp ((SimpleGraph.mem_edgeSet Gᶜ).mp he)).1
    have heq : ({a.val,b.val} : Finset Label) = {c.val,d.val} := by
      simpa only [f, Sym2.map_mk, Sym2.toFinset_mk_eq] using h
    rcases pair_eq_cases hab heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
  refine Equiv.ofBijective (fun e ↦ ⟨f e.val,hmem e.val e.property⟩) ⟨?_, ?_⟩
  · intro e g h
    exact Subtype.ext (hinj e.val g.val e.property g.property (congrArg Subtype.val h))
  · rintro ⟨E,hE⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hE.1
    let a : I := ⟨i, hE.2.1 (Finset.mem_insert_self _ _)⟩
    let b : I := ⟨j, hE.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have h : s(a,b) ∈ Gᶜ.edgeSet := (SimpleGraph.mem_edgeSet Gᶜ).mpr
      ((survivingGraph_compl_adj P p a b).mpr ⟨hij,hE⟩)
    exact ⟨⟨s(a,b),h⟩, Subtype.ext (by simp [f, a, b, Sym2.toFinset_mk_eq])⟩

/-- Edge count plus menu size is the full binomial count. -/
theorem card_survivingEdges_add_menu (P : Paint) (p : ℂ) :
    Nat.card (survivingGraph P p).edgeSet + (rootMenuFinset P p).card =
      (P.labels p).card.choose 2 := by
  classical
  let G := survivingGraph P p
  have hm : Nat.card Gᶜ.edgeSet = (rootMenuFinset P p).card := by
    rw [Nat.card_congr (cutEdgesEquivMenu P p), Nat.card_eq_fintype_card]
    exact (rootMenu_finite P p).card_toFinset.symm
  have hd : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have hu : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (P.labels p)).edgeFinset := by
    ext e
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, ← Set.mem_union,
      ← SimpleGraph.edgeSet_sup, sup_compl_eq_top]
  change Nat.card G.edgeSet + (rootMenuFinset P p).card = _
  rw [← hm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet, ← Finset.card_union_of_disjoint hd,
    hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private theorem card_palette_type (I : Finset Label) : Nat.card ↥I = I.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A connected surviving graph on at most two vertices is a tree. -/
theorem survivingGraph_isTree_of_card_le_two (P : Paint) {p : ℂ} (hp : (P.labels p).card ≤ 2) :
    (survivingGraph P p).IsTree := by
  have hc := connected_survivingGraph P p
  have hl := hc.card_vert_le_card_edgeSet_add_one
  rw [card_palette_type] at hl
  have he := card_survivingEdges_add_menu P p
  have hpos := Finset.card_pos.mpr (P.labels_nonempty p)
  have hab : (P.labels p).card = 1 ∨ (P.labels p).card = 2 := by omega
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hc, ?_⟩
  rw [card_palette_type]
  rcases hab with hab | hab
  · rw [hab] at he ⊢
    have hz : Nat.choose 1 2 = 0 := by decide
    omega
  · rw [hab] at he hl ⊢
    have ho : Nat.choose 2 2 = 1 := by decide
    omega

/-- At a triple, a nonempty menu leaves a tree; an empty menu leaves the full triangle. -/
theorem survivingGraph_isTree_iff_of_card_three (P : Paint) {p : ℂ} (hp : (P.labels p).card = 3) :
    (survivingGraph P p).IsTree ↔ (rootMenu P p).Nonempty := by
  have hc := connected_survivingGraph P p
  have hl := hc.card_vert_le_card_edgeSet_add_one
  rw [card_palette_type, hp] at hl
  have he := card_survivingEdges_add_menu P p
  rw [hp, show Nat.choose 3 2 = 3 by decide] at he
  rw [SimpleGraph.isTree_iff_connected_and_card, and_iff_right hc, card_palette_type, hp, ← coe_rootMenuFinset P p, Finset.coe_nonempty, ← Finset.card_pos]
  omega

/-- At a fourfold there are at least two cuts: neither an empty menu nor a singleton
menu can occur. -/
theorem two_le_card_rootMenu_of_four (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4) :
    2 ≤ (rootMenuFinset P p).card := by
  have hn := rootMenu_nonempty_of_four P hp
  rw [← coe_rootMenuFinset P p, Finset.coe_nonempty, ← Finset.card_pos] at hn
  by_contra! hl
  have he : (rootMenuFinset P p).card = 1 := by omega
  obtain ⟨E,hE⟩ := Finset.card_eq_one.mp he
  exact P.no_singleton_rootMenu hp (by rw [← coe_rootMenuFinset P p, hE, Finset.coe_singleton])

/-- Exactly two or three cuts survive the lower bound on edges of a connected graph. -/
theorem card_rootMenu_of_four (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4) :
    (rootMenuFinset P p).card = 2 ∨ (rootMenuFinset P p).card = 3 := by
  have hc := connected_survivingGraph P p
  have hl := hc.card_vert_le_card_edgeSet_add_one
  rw [card_palette_type, hp] at hl
  have he := card_survivingEdges_add_menu P p
  rw [hp, show Nat.choose 4 2 = 6 by decide] at he
  have hmin := two_le_card_rootMenu_of_four P hp
  omega

/-- A fourfold has a tree of surviving edges exactly when its menu has three types. -/
theorem survivingGraph_isTree_iff_of_card_four (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4) :
    (survivingGraph P p).IsTree ↔ (rootMenuFinset P p).card = 3 := by
  have hc := connected_survivingGraph P p
  have he := card_survivingEdges_add_menu P p
  rw [hp, show Nat.choose 4 2 = 6 by decide] at he
  rw [SimpleGraph.isTree_iff_connected_and_card, and_iff_right hc, card_palette_type, hp]
  omega

end HN.Rim
