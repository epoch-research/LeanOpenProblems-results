import FormalConjecturesUtil

/-! # Rooted induction for finite induced trees -/

open SimpleGraph

namespace Erdos548.Count

variable {R : Type*}

/-- The graph induced by `T` on `S` is a tree. -/
def TreeOn (T : SimpleGraph R) (S : Finset R) : Prop := (T.induce (S : Set R)).IsTree

/-- Erasing `x` from the finset is the same as removing it from the induced graph. -/
private def eraseIso [DecidableEq R] (T : SimpleGraph R) (S : Finset R) (x : S) :
    T.induce (S.erase x.val : Set R) ≃g (T.induce (S : Set R)).induce ({x}ᶜ : Set S) where
  toFun y := ⟨⟨y.val, (Finset.mem_erase.mp y.property).2⟩,
    fun h ↦ (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
  invFun y := ⟨y.val.val, Finset.mem_erase.mpr
    ⟨fun h ↦ y.property (Subtype.ext h), y.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Starting from the root, it suffices to add one vertex adjacent only to its parent. -/
theorem rooted_induction [Fintype R] [DecidableEq R] (T : SimpleGraph R) (r : R)
    (Q : Finset R → Prop) (base : Q {r})
    (step : ∀ (S : Finset R) (p x : R), TreeOn T S → r ∈ S → p ∈ S → x ∉ S →
      (∀ v ∈ S, T.Adj x v ↔ v = p) → Q S → Q (insert x S))
    (S : Finset R) (ht : TreeOn T S) (hr : r ∈ S) : Q S := by
  classical
  induction S using Finset.eraseInduction with
  | H S ih =>
    by_cases hsmall : S.card ≤ 1
    · have h : S = {r} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hr, fun v hv ↦ Finset.card_le_one_iff.mp hsmall hv hr⟩
      rwa [h]
    let G := T.induce (S : Set R)
    change G.IsTree at ht
    have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp
      (by simpa only [Fintype.card_coe] using Nat.lt_of_not_ge hsmall)
    let root : S := ⟨r, hr⟩
    obtain ⟨a, b, hab, ha, hb⟩ := ht.exists_ne_and_degree_eq_one
    obtain ⟨x, hx, hxr⟩ : ∃ x : S, G.degree x = 1 ∧ x ≠ root := by
      by_cases har : a = root
      · exact ⟨b, hb, har ▸ hab.symm⟩
      · exact ⟨a, ha, har⟩
    obtain ⟨p, hxp, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    have ht' : TreeOn T (S.erase x.val) := (eraseIso T S x).isTree_iff.mpr
      ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hx, ht.isAcyclic.induce _⟩
    have hr' : r ∈ S.erase x.val := Finset.mem_erase.mpr
      ⟨fun h ↦ hxr (Subtype.ext h.symm), hr⟩
    have hp' : p.val ∈ S.erase x.val := Finset.mem_erase.mpr
      ⟨(show T.Adj x.val p.val from hxp).ne.symm, p.property⟩
    have hadj (v : R) (hv : v ∈ S.erase x.val) : T.Adj x.val v ↔ v = p.val := by
      refine ⟨fun h ↦ congrArg Subtype.val (huniq ⟨v, (Finset.mem_erase.mp hv).2⟩ h), ?_⟩
      rintro rfl
      exact hxp
    simpa only [Finset.insert_erase x.property] using
      step (S.erase x.val) p.val x.val ht' hr' hp' (Finset.notMem_erase _ _) hadj
        (ih x.val x.property ht' hr')

/-- Inducing a tree on all its vertices preserves the tree. -/
theorem treeOn_univ [Fintype R] [DecidableEq R] (T : SimpleGraph R) (ht : T.IsTree) :
    TreeOn T Finset.univ := by
  rw [TreeOn, Finset.coe_univ]
  exact T.induceUnivIso.isTree_iff.mpr ht

/-- Every vertex of an induced tree with at least two vertices has a neighbor in it. -/
theorem exists_neighbor_in [Fintype R] [DecidableEq R] (T : SimpleGraph R) (S : Finset R)
    (ht : TreeOn T S) (hs : 2 ≤ S.card) (v : R) (hv : v ∈ S) : ∃ w ∈ S, T.Adj v w := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_coe]; omega)
  change (T.induce (S : Set R)).IsTree at ht
  obtain ⟨w, hw⟩ := ht.connected.preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
  exact ⟨w.val, w.property, hw⟩

end Erdos548.Count
