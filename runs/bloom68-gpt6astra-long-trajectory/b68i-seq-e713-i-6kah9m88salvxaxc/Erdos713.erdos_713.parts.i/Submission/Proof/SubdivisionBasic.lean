import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! # Actual one-subdivisions and named shores
The new vertices are unordered *proper* pairs, represented as two-element finsets.
`Copy` is Mathlib's injective homomorphism, not an induced embedding or a local lift.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset Fintype
namespace Subdivision

/-- The unordered proper pairs of branch indices. -/
abbrev ProperPair (t : ℕ) := {p : Finset (Fin t) // p.card = 2}

/-- The explicit ordinary one-subdivision of the complete graph. -/
def SubdivisionKt (t : ℕ) : SimpleGraph (Fin t ⊕ ProperPair t) where
  Adj x y := match x, y with
    | .inl i, .inr p => i ∈ p.val
    | .inr p, .inl i => i ∈ p.val
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> simp⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

instance (t : ℕ) : DecidableRel (SubdivisionKt t).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [SubdivisionKt] <;> infer_instance

@[simp] lemma subdivision_adj_left_right {t : ℕ} (i : Fin t) (p : ProperPair t) :
    (SubdivisionKt t).Adj (.inl i) (.inr p) ↔ i ∈ p.val := Iff.rfl

@[simp] lemma card_properPair (t : ℕ) : Fintype.card (ProperPair t) = t.choose 2 := by
  classical
  change Fintype.card {p : Finset (Fin t) // p.card = 2} = _
  rw [Fintype.subtype_card]
  have h : (univ.filter (fun p : Finset (Fin t) => p.card = 2)) = univ.powersetCard 2 := by
    ext p; simp
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

@[simp] lemma card_subdivision_vertices (t : ℕ) :
    Fintype.card (Fin t ⊕ ProperPair t) = t + t.choose 2 := by simp

/-- The branch images lie in the prescribed named shore; each new vertex lies in
its named opposite shore and outside the branch shore. Global injectivity is
part of `SimpleGraph.Copy` itself. -/
def HasCopy {α : Type*} (G : SimpleGraph α) (U V : Set α) (t : ℕ) : Prop :=
  ∃ f : (SubdivisionKt t).Copy G,
    (∀ i, f (.inl i) ∈ U) ∧ (∀ p, f (.inr p) ∈ V) ∧ (∀ p, f (.inr p) ∉ U)

variable {α : Type*} {G : SimpleGraph α} {U V : Set α} {t : ℕ}

/-- Assemble separate injections using actual disjoint shores. -/
lemma hasCopy_of_witnesses (hUV : Disjoint U V)
    (b : Fin t → α) (w : ProperPair t → α)
    (hb : Function.Injective b) (hw : Function.Injective w)
    (hbU : ∀ i, b i ∈ U) (hwV : ∀ p, w p ∈ V)
    (hedge : ∀ p, ∀ i ∈ p.val, G.Adj (b i) (w p)) : HasCopy G U V t := by
  let f : (SubdivisionKt t).Copy G := {
    toHom := {
      toFun := Sum.elim b w
      map_rel' := by
        intro x y h
        cases x with
        | inl i => cases y with
          | inl j => exact h.elim
          | inr p => exact hedge p i h
        | inr p => cases y with
          | inl i => exact (hedge p i h).symm
          | inr q => exact h.elim }
    injective' := by
      intro x y h
      cases x with
      | inl i => cases y with
        | inl j => exact congrArg Sum.inl (hb h)
        | inr p =>
          change b i = w p at h
          exact (Set.disjoint_left.1 hUV (hbU i) (h.symm ▸ hwV p)).elim
      | inr p => cases y with
        | inl i =>
          change w p = b i at h
          exact (Set.disjoint_left.1 hUV (hbU i) (h ▸ hwV p)).elim
        | inr q => exact congrArg Sum.inr (hw h) }
  refine ⟨f, hbU, hwV, ?_⟩
  intro p hp
  exact Set.disjoint_left.1 hUV hp (hwV p)

/-- Pools each at least as large as the whole finite index type have distinct
representatives. The Hall inequalities are proved from actual cardinalities. -/
lemma distinct_representatives {ι β : Type*} [Fintype ι] [DecidableEq β]
    (P : ι → Finset β) (hP : ∀ i, Fintype.card ι ≤ #(P i)) :
    ∃ w : ι → β, Function.Injective w ∧ ∀ i, w i ∈ P i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' P).1
  intro s
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    exact (card_le_univ s).trans ((hP i).trans (card_le_card (subset_biUnion_of_mem P hi)))
  · simp [not_nonempty_iff_eq_empty.1 hs]

/-- Enumerate an actual finite clique without assuming injectivity separately. -/
lemma enumerate_clique {H : SimpleGraph α} {C : Finset α} (hC : H.IsNClique t C) :
    ∃ b : Fin t → α, Function.Injective b ∧
      (∀ i, b i ∈ C) ∧ Pairwise (fun i j => H.Adj (b i) (b j)) := by
  classical
  let e : C ≃ Fin t := C.equivFinOfCardEq hC.card_eq
  let b : Fin t → α := fun i => (e.symm i).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.symm.injective
  exact ⟨b, hb, fun i => (e.symm i).property,
    fun i j hij => hC.isClique (e.symm i).property (e.symm j).property
      (fun h => hij (hb h))⟩

end Subdivision
