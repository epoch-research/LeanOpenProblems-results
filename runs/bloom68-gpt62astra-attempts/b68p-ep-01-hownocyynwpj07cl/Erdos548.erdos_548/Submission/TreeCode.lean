import Submission.WordDefs

/-! # A marked parent-before-child order for a finite tree -/

namespace Erdos548.Words

open SimpleGraph

variable {V : Type*}

/-- Put a deleted vertex back at the last index, preserving all other indices. -/
private def appendLeaf [DecidableEq V] {n : ℕ} (l : V) (e : ({l}ᶜ : Set V) ≃ Fin n) :
    V ≃ Fin (n + 1) :=
  (Equiv.optionSubtypeNe l).symm.trans (e.optionCongr.trans finSuccEquivLast.symm)

private theorem appendLeaf_self [DecidableEq V] {n : ℕ} {l : V} (e : ({l}ᶜ : Set V) ≃ Fin n) :
    (appendLeaf l e l).val = n := by
  change (finSuccEquivLast.symm (e.optionCongr ((Equiv.optionSubtypeNe l).symm l))).val = n
  rw [Equiv.optionSubtypeNe_symm_self]
  rfl

private theorem appendLeaf_ne [DecidableEq V] {n : ℕ} {l v : V} (e : ({l}ᶜ : Set V) ≃ Fin n)
    (hv : v ≠ l) : (appendLeaf l e v).val = (e ⟨v, hv⟩).val := by
  change (finSuccEquivLast.symm (e.optionCongr ((Equiv.optionSubtypeNe l).symm v))).val = _
  rw [Equiv.optionSubtypeNe_symm_of_ne hv]
  exact congrArg Fin.val (finSuccEquivLast_symm_some (e ⟨v, hv⟩))

/-- Every edge is either the restored leaf edge, in one of its two orientations,
or an unchanged edge of the induced tree. -/
private theorem appendLeaf_edges [DecidableEq V] {T : SimpleGraph V} {l : V} {n : ℕ}
    (e : ({l}ᶜ : Set V) ≃ Fin n) (u : ({l}ᶜ : Set V)) (hu : ∀ v, T.Adj l v → v = u.val)
    {R : ℕ → ℕ → Prop} (hf : R (e u).val n) (hb : R n (e u).val)
    (hc : ∀ a b : ({l}ᶜ : Set V), (T.induce {l}ᶜ).Adj a b → R (e a).val (e b).val) :
    ∀ x y, T.Adj x y → R (appendLeaf l e x).val (appendLeaf l e y).val := by
  intro x y hxy
  by_cases hx : x = l
  · subst x
    rw [hu _ hxy, appendLeaf_self, appendLeaf_ne e u.property]
    exact hb
  by_cases hy : y = l
  · subst y
    rw [hu _ hxy.symm, appendLeaf_self, appendLeaf_ne e u.property]
    exact hf
  rw [appendLeaf_ne e hx, appendLeaf_ne e hy]
  exact hc ⟨x, hx⟩ ⟨y, hy⟩ hxy

private def ParentEdge (n : ℕ) (p : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∃ i < n, (a = p i ∧ b = i + 1) ∨ (b = p i ∧ a = i + 1)

/-- Root a tree at any prescribed vertex. Delete a leaf different from the root,
order the smaller tree, then append the leaf and its parent request. -/
private theorem rooted_code {n : ℕ} [Fintype V] (hcard : Fintype.card V = n + 1)
    (T : SimpleGraph V) (hT : T.IsTree) (root : V) :
    ∃ (e : V ≃ Fin (n + 1)) (p : ℕ → ℕ), (e root).val = 0 ∧ (∀ i < n, p i ≤ i) ∧
      ∀ a b, T.Adj a b → ParentEdge n p (e a).val (e b).val := by
  classical
  induction n generalizing V with
  | zero =>
    let e := Fintype.equivFinOfCardEq hcard
    refine ⟨e, fun _ ↦ 0, (e root).val_eq_zero, by simp, fun a b hab ↦ ?_⟩
    exact (hab.ne (e.injective (Subsingleton.elim (α := Fin 1) _ _))).elim
  | succ n ih =>
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab, ha, hb⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨l, hrl, hl⟩ : ∃ l, root ≠ l ∧ T.degree l = 1 := by
      by_cases h : root = a
      · exact ⟨b, h ▸ hab, hb⟩
      · exact ⟨a, h, ha⟩
    obtain ⟨u, hlu, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let S : Set V := {l}ᶜ
    have hS : Fintype.card S = n + 1 := by
      simp only [S, Fintype.card_compl_set, hcard, Fintype.card_unique, Nat.add_sub_cancel]
    have htree : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce S⟩
    let u' : S := ⟨u, hlu.ne.symm⟩
    obtain ⟨e, p, hroot, hp, he⟩ := ih hS (T.induce S) htree ⟨root, hrl⟩
    let q (i : ℕ) := if i < n then p i else (e u').val
    refine ⟨appendLeaf l e, q, (appendLeaf_ne e hrl).trans hroot, ?_,
      appendLeaf_edges (T := T) e u' hu (R := ParentEdge (n + 1) q) ?_ ?_ ?_⟩
    · intro i hi
      by_cases h : i < n
      · simpa [q, h] using hp i h
      · have hu' := (e u').isLt
        simp only [q, if_neg h]
        omega
    · exact ⟨n, Nat.lt_succ_self _, Or.inl ⟨by simp [q], rfl⟩⟩
    · exact ⟨n, Nat.lt_succ_self _, Or.inr ⟨by simp [q], rfl⟩⟩
    · intro x y hxy
      obtain ⟨i, hi, h⟩ := he x y hxy
      exact ⟨i, Nat.lt_succ_of_lt hi, by simpa [q, hi] using h⟩

/-- Label a chosen leaf last and its unique neighbor first. The remaining edges
are the parent requests in a rooted order of the complement of the leaf. -/
theorem tree_code {r : ℕ} (T : SimpleGraph (Fin (r+2))) (hT : T.IsTree) :
    ∃ (lab : Equiv.Perm (Fin (r+2))) (p : ℕ → ℕ), (∀ i < r, p i ≤ i) ∧
      (∀ a b : Fin (r+2), T.Adj (lab a) (lab b) → MarkAdj r p a.val b.val) := by
  classical
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hlu, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  let S : Set (Fin (r+2)) := {l}ᶜ
  let u' : S := ⟨u, hlu.ne.symm⟩
  have hcard : Fintype.card S = r + 1 := by
    simp only [S, Fintype.card_compl_set, Fintype.card_fin, Fintype.card_unique]
    omega
  have htree : (T.induce S).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce S⟩
  obtain ⟨e, p, hroot, hp, he⟩ := rooted_code hcard _ htree u'
  have edges := appendLeaf_edges (T := T) e u' hu (R := MarkAdj r p)
    (Or.inl ⟨hroot, rfl⟩) (Or.inr (Or.inl ⟨hroot, rfl⟩))
    (fun x y hxy ↦ Or.inr (Or.inr (he x y hxy)))
  let lab := (appendLeaf l e).symm
  refine ⟨lab, p, hp, fun a b hab ↦ ?_⟩
  simpa only [lab, Equiv.apply_symm_apply] using edges (lab a) (lab b) hab

end Erdos548.Words
