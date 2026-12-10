import Mathlib

namespace ESCount

open SimpleGraph

/-- In this order every edge to a smaller index leads to the specified parent. -/
private def ParentOrder {V : Type*} (T : SimpleGraph V) {n : ℕ}
    (e : Fin n ≃ V) (p : ℕ → ℕ) : Prop :=
  (∀ i, 0 < i → i < n → p i < i) ∧
  ∀ (i j : Fin n), j < i → T.Adj (e i) (e j) → p i.val = j.val

/-- Append a leaf to an ordering of its complement. Its parent is the old index
of its unique neighbor; none of the old indices or parents have to change. -/
private theorem append_leaf {V : Type*} {T : SimpleGraph V} {l a : V}
    (hla : T.Adj l a) (ha : ∀ x, T.Adj l x → x = a) {n : ℕ}
    (e : Fin n ≃ ({l}ᶜ : Set V)) (p : ℕ → ℕ) (hp : ParentOrder (T.induce {l}ᶜ) e p) :
    ∃ (e' : Fin (n + 1) ≃ V) (p' : ℕ → ℕ),
      (∀ i : Fin n, e' i.castSucc = (e i).val) ∧ e' (Fin.last n) = l ∧ ParentOrder T e' p' := by
  classical
  let e' : Fin (n + 1) ≃ V := finSuccEquivLast.trans (e.optionCongr.trans (Equiv.optionSubtypeNe l))
  have old (i : Fin n) : e' i.castSucc = (e i).val :=
    congrArg (e.optionCongr.trans (Equiv.optionSubtypeNe l)) (finSuccEquivLast_castSucc i)
  have last : e' (Fin.last n) = l :=
    congrArg (e.optionCongr.trans (Equiv.optionSubtypeNe l)) finSuccEquivLast_last
  let a' : ({l}ᶜ : Set V) := ⟨a, hla.ne.symm⟩
  let p' : ℕ → ℕ := fun i ↦ if i = n then (e.symm a').val else p i
  refine ⟨e', p', old, last, ?_, ?_⟩
  · intro i hi hin
    by_cases h : i = n
    · subst i
      simp [p']
    · simpa [p', h] using hp.1 i hi (by omega)
  · intro i j hji hij
    have hj : j.val < n := Nat.lt_of_lt_of_le hji (Nat.le_of_lt_succ i.isLt)
    have old' (t : Fin (n + 1)) (ht : t.val < n) : e' t = (e ⟨t.val, ht⟩).val :=
      old ⟨t.val, ht⟩
    rw [old' j hj] at hij
    by_cases hi : i.val = n
    · rw [show i = Fin.last n from Fin.ext hi, last] at hij
      have hja : e ⟨j.val, hj⟩ = a' := Subtype.ext (ha _ hij)
      have heq : e.symm a' = ⟨j.val, hj⟩ := by rw [← hja, e.symm_apply_apply]
      simpa only [p', if_pos hi] using congrArg Fin.val heq
    · have hi' : i.val < n := by have := i.isLt; omega
      rw [old' i hi'] at hij
      simpa only [p', if_neg hi] using hp.2 ⟨i.val, hi'⟩ ⟨j.val, hj⟩ hji hij

/-- Order a tree from a prescribed root. In the nonsingleton case we may also
prescribe any leaf other than the root as the last vertex. -/
private theorem rooted_order {n : ℕ} {V : Type*} [Fintype V] (hc : Fintype.card V = n + 1)
    (T : SimpleGraph V) (hT : T.IsTree) (r l : V)
    (hl : 0 < n → r ≠ l ∧ ∃! a, T.Adj l a) :
    ∃ (e : Fin (n + 1) ≃ V) (p : ℕ → ℕ),
      e 0 = r ∧ e (Fin.last n) = l ∧ ParentOrder T e p := by
  classical
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let e := (Fintype.equivFinOfCardEq hc).symm
    exact ⟨e, fun _ ↦ 0, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ hi _ ↦ hi,
      fun _ _ _ h ↦ (h.ne (Subsingleton.elim _ _)).elim⟩
  | succ n ih =>
    obtain ⟨hrl, hleaf⟩ := hl (Nat.succ_pos _)
    let S : Set V := {l}ᶜ
    have hcS : Fintype.card S = n + 1 := by
      dsimp only [S]
      rw [Fintype.card_compl_set, hc, Fintype.card_unique, Nat.add_sub_cancel]
    have hS : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one (degree_eq_one_iff_existsUnique_adj.mpr hleaf),
        hT.isAcyclic.induce S⟩
    let r' : S := ⟨r, hrl⟩
    obtain ⟨l', hl'⟩ : ∃ l' : S, 0 < n → r' ≠ l' ∧ ∃! a, (T.induce S).Adj l' a := by
      by_cases hn : 0 < n
      · have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨u, v, huv, hu, hv⟩ := hS.exists_ne_and_degree_eq_one
        by_cases heq : r' = u
        · exact ⟨v, fun _ ↦ ⟨heq ▸ huv, degree_eq_one_iff_existsUnique_adj.mp hv⟩⟩
        · exact ⟨u, fun _ ↦ ⟨heq, degree_eq_one_iff_existsUnique_adj.mp hu⟩⟩
      · exact ⟨r', fun h ↦ (hn h).elim⟩
    obtain ⟨e, p, he0, _, hp⟩ := ih hcS (T.induce S) hS r' l' hl'
    obtain ⟨a, hla, ha⟩ := hleaf
    obtain ⟨e', p', hinit, hend, hp'⟩ := append_leaf hla ha e p hp
    exact ⟨e', p', (hinit 0).trans (congrArg Subtype.val he0), hend, hp'⟩

/-- Root the tree at the neighbor of a leaf and order that leaf last. -/
theorem tree_order {k : ℕ} (hk : 0 < k) (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) :
    ∃ (e : Fin (k+1) ≃ Fin (k+1)) (p : ℕ → ℕ), p k = 0 ∧
      (∀ i, 0 < i → i ≤ k → p i < i) ∧
      (∀ {i j : Fin (k+1)}, T.Adj (e i) (e j) →
        (0 < i.val ∧ p i.val = j.val) ∨ (0 < j.val ∧ p j.val = i.val)) := by
  classical
  have : Nontrivial (Fin (k+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hk)
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hleaf := degree_eq_one_iff_existsUnique_adj.mp hl
  obtain ⟨r, hlr⟩ := hleaf.exists
  obtain ⟨e, p, hroot, hlast, hp⟩ := rooted_order (Fintype.card_fin _) T hT r l
    (fun _ ↦ ⟨hlr.ne.symm, hleaf⟩)
  refine ⟨e, p, ?_, fun i hi hik ↦ hp.1 i hi (Nat.lt_succ_of_le hik), ?_⟩
  · exact hp.2 (Fin.last k) 0 hk (by rwa [hlast, hroot])
  · intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h, hp.2 _ _ h hij.symm⟩
    · exact (hij.ne rfl).elim
    · exact Or.inl ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h, hp.2 _ _ h hij⟩

end ESCount
