import FormalConjecturesUtil

/-!
# Finite leaf deletion and assignment calculus

This file connects the leaf-deletion representation to Mathlib's ordinary
`SimpleGraph.IsTree`. In particular every finite tree, with any chosen root,
admits the rooted growth representation used by the stationary tree law.
-/

noncomputable section

open scoped Classical

namespace Erdos571.StationaryTree

open Finset SimpleGraph

universe u

variable {W : Type u} {V : Type*}

/-- All source vertices other than `v`. -/
abbrev Without (v : W) := {w : W // w ≠ v}

/-- Delete one source vertex, taking the induced graph on the rest. -/
def prune (T : SimpleGraph W) (v : W) : SimpleGraph (Without v) :=
  T.induce {w | w ≠ v}

@[simp] lemma prune_adj (T : SimpleGraph W) (v : W) (x y : Without v) :
    (prune T v).Adj x y ↔ T.Adj x.val y.val := Iff.rfl

/-- `v` is a leaf whose unique neighbour is `p`. -/
def Leaf (T : SimpleGraph W) (v p : W) : Prop := ∀ w, T.Adj v w ↔ w = p

namespace Leaf

variable {T : SimpleGraph W} {v p : W} (h : Leaf T v p)

include h

lemma adj : T.Adj v p := (h p).mpr rfl

lemma ne : v ≠ p := h.adj.ne

lemma degree [Fintype W] : T.degree v = 1 :=
  SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    ⟨p, h.adj, fun w hw => (h w).mp hw⟩

lemma isTree_prune [Fintype W] (hT : T.IsTree) : (prune T v).IsTree := by
  refine ⟨?_, hT.isAcyclic.induce _⟩
  exact hT.connected.induce_compl_singleton_of_degree_eq_one h.degree

end Leaf

lemma exists_leaf [Fintype W] [Nontrivial W] {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ v p, Leaf T v p := by
  obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hp, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  exact ⟨v, p, fun w => ⟨hu w, fun he => he ▸ hp⟩⟩

lemma exists_leaf_ne [Fintype W] [Nontrivial W] {T : SimpleGraph W}
    (hT : T.IsTree) (r : W) : ∃ v p, v ≠ r ∧ Leaf T v p := by
  obtain ⟨v, w, hvw, hv, hw⟩ := hT.exists_ne_and_degree_eq_one
  have aux : ∀ x : W, T.degree x = 1 → x ≠ r → ∃ v p, v ≠ r ∧ Leaf T v p := by
    intro x hx hxr
    obtain ⟨p, hp, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
    exact ⟨x, p, hxr, fun y => ⟨hu y, fun he => he ▸ hp⟩⟩
  by_cases hvr : v = r
  · exact aux w hw (by simpa [hvr] using hvw.symm)
  · exact aux v hv hvr

lemma degree_eq_sum [Fintype W] (T : SimpleGraph W) (v : W) :
    T.degree v = ∑ w : W, if T.Adj v w then 1 else 0 := by
  simp only [← Finset.card_filter]
  rw [← T.neighborFinset_eq_filter]
  rfl

/-- Degree is independent of the finite enumeration of the neighbour set. -/
lemma degree_eq_natCard (T : SimpleGraph W) (v : W) [Fintype (T.neighborSet v)] :
    T.degree v = Nat.card (T.neighborSet v) := by
  rw [← T.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]

/-- Edge count is independent of the finite enumeration of the edge set. -/
lemma edgeCard_eq_natCard (T : SimpleGraph W) [Fintype T.edgeSet] :
    T.edgeFinset.card = Nat.card T.edgeSet := by
  rw [T.edgeFinset_card, Nat.card_eq_fintype_card]

/-- The exact degree change on deleting a vertex. -/
lemma degree_prune [Fintype W] (T : SimpleGraph W) (v : W) (w : Without v) :
    T.degree w.val = (prune T v).degree w + if T.Adj w.val v then 1 else 0 := by
  rw [degree_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ v, degree_eq_sum]
  change (if T.Adj w.val v then 1 else 0) +
      (∑ x : Without v, if T.Adj w.val x.val then 1 else 0) =
    (∑ x : Without v, if T.Adj w.val x.val then 1 else 0) +
      (if T.Adj w.val v then 1 else 0)
  omega

lemma Leaf.degree_prune [Fintype W] {T : SimpleGraph W} {v p : W}
    (h : Leaf T v p) (w : Without v) :
    T.degree w.val = (prune T v).degree w + if w.val = p then 1 else 0 := by
  rw [Erdos571.StationaryTree.degree_prune, T.adj_comm, h w.val]

lemma card_without_lt [Fintype W] (v : W) : Fintype.card (Without v) < Fintype.card W :=
  Fintype.card_subtype_lt (x := v) (by simp)

lemma card_without_add_one [Fintype W] (v : W) :
    Fintype.card (Without v) + 1 = Fintype.card W := by
  have h := Fintype.card_subtype_compl (fun w : W => w = v)
  simp only [Fintype.card_unique] at h
  have hp : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
  change Fintype.card (Without v) = Fintype.card W - 1 at h
  omega

/-- Extend an assignment on the remaining vertices by assigning `a` at `v`. -/
def extend (v : W) (a : V) (ψ : Without v → V) : W → V :=
  (Equiv.funSplitAt v V).symm (a, ψ)

@[simp] lemma extend_at (v : W) (a : V) (ψ : Without v → V) : extend v a ψ v = a := by
  simp [extend, Equiv.funSplitAt, Equiv.piSplitAt]

@[simp] lemma extend_other (v : W) (a : V) (ψ : Without v → V) (w : Without v) :
    extend v a ψ w.val = ψ w := by
  simp [extend, Equiv.funSplitAt, Equiv.piSplitAt, w.property]

lemma extend_restrict (v : W) (a : V) (ψ : Without v → V) :
    (fun w : Without v => extend v a ψ w.val) = ψ := funext (extend_other v a ψ)

@[simp] lemma extend_assignment (v : W) (φ : W → V) :
    extend v (φ v) (fun w => φ w.val) = φ := (Equiv.funSplitAt v V).symm_apply_apply φ

/-- Fubini with one source coordinate separated out. -/
lemma sum_assignments [Fintype W] [Fintype V] (v : W) (F : (W → V) → ℝ) :
    ∑ φ, F φ = ∑ ψ : Without v → V, ∑ a : V, F (extend v a ψ) := by
  rw [← (Equiv.funSplitAt v V).symm.sum_comp F, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Induction on finite trees by deleting a leaf. This has no counting input. -/
theorem tree_leaf_induction
    (P : ∀ {W : Type u} [Fintype W], SimpleGraph W → Prop)
    (hsingle : ∀ {W : Type u} [Fintype W] [Nonempty W] [Subsingleton W]
      (T : SimpleGraph W), P T)
    (hleaf : ∀ {W : Type u} [Fintype W] (T : SimpleGraph W), T.IsTree →
      ∀ v p, Leaf T v p → P (prune T v) → P T)
    [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) : P T := by
  suffices ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (T : SimpleGraph W),
      Fintype.card W = n → T.IsTree → P T from this _ W T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ T hn hT
    let : Nonempty W := hT.connected.nonempty
    rcases subsingleton_or_nontrivial W with hs | hntr
    · let : Subsingleton W := hs
      exact hsingle T
    · let : Nontrivial W := hntr
      obtain ⟨v, p, hvp⟩ := exists_leaf hT
      exact hleaf T hT v p hvp
        (ih _ (by simpa [← hn] using card_without_lt v) _ _ rfl (hvp.isTree_prune hT))

/-- A rooted tree can be grown by repeatedly adjoining a new leaf.
The representation carries only combinatorial data, not a probability or a count. -/
inductive Growth : {W : Type u} → SimpleGraph W → W → Type (u + 1)
  | singleton {W : Type u} {T : SimpleGraph W} (r : W) (h : ∀ w, w = r) : Growth T r
  | leaf {W : Type u} {T : SimpleGraph W} {v p : W} (h : Leaf T v p)
      (r : Without v) (old : Growth (prune T v) r) : Growth T r.val

/-- Every finite Mathlib tree has a growth representation at every root. -/
theorem exists_growth [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    Nonempty (Growth T r) := by
  suffices ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (T : SimpleGraph W),
      Fintype.card W = n → T.IsTree → ∀ r, Nonempty (Growth T r) from
    this _ W T rfl hT r
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ T hn hT r
    rcases subsingleton_or_nontrivial W with hs | hntr
    · exact ⟨Growth.singleton r (fun w => hs.elim w r)⟩
    · let : Nontrivial W := hntr
      obtain ⟨v, p, hvr, hvp⟩ := exists_leaf_ne hT r
      obtain ⟨old⟩ := ih (Fintype.card (Without v))
        (by simpa only [← hn] using card_without_lt v) (Without v) (prune T v) rfl
        (hvp.isTree_prune hT) ⟨r, hvr.symm⟩
      exact ⟨Growth.leaf hvp ⟨r, hvr.symm⟩ old⟩

end Erdos571.StationaryTree
