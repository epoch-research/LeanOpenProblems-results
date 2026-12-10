import Submission.RouterBatch

/-! # Positive-length batch arrays

Singleton items `A` each form their own batch. Items `X` with the same tag form
one batch per *used* tag. No enumeration or inhabitant of the full tag type is needed.
-/

namespace Erdos184.EG.BatchIndex
open Erdos184.RouterBatch

/-- Positions in a collection of nonempty cyclic arrays. The batch type itself can be empty. -/
abbrev Pos {B : Type*} (nn : B → ℕ) := Σ b, Fin (nn b + 1)

variable {X K : Type*} [Fintype X] [DecidableEq K]

abbrev Label (A : Type*) (tag : X → K) := A ⊕ ↥(used tag)

/-- The array length minus one. -/
def nn (A : Type*) (tag : X → K) : Label A tag → ℕ
  | .inl _ => 0
  | .inr k => (fiber tag k).card - 1

lemma size_inr (A : Type*) (tag : X → K) (k : used tag) :
    nn A tag (.inr k) + 1 = (fiber tag k).card := by
  obtain ⟨x, hx⟩ := mem_used.mp k.2
  have hp : 0 < (fiber tag k).card := Finset.card_pos.mpr ⟨x, mem_fiber.mpr hx⟩
  change (fiber tag k).card - 1 + 1 = (fiber tag k).card
  omega

variable [LinearOrder X] (A : Type*) (tag : X → K)

/-- Enumerate one nonempty fiber. -/
def enum (k : used tag) : Fin (nn A tag (.inr k) + 1) ≃ ↥(fiber tag k) :=
  ((fiber tag k).orderIsoOfFin (size_inr A tag k).symm).toEquiv

lemma tag_enum (k : used tag) (j) : tag (enum A tag k j) = k :=
  mem_fiber.mp (enum A tag k j).2

/-- Read the original item at an array position. -/
def item : Pos (nn A tag) → A ⊕ X
  | ⟨.inl a, _⟩ => .inl a
  | ⟨.inr k, j⟩ => .inr (enum A tag k j)

lemma item_bijective : Function.Bijective (item A tag) := by
  constructor
  · rintro ⟨a|k,i⟩ ⟨b|l,j⟩ he
    · obtain rfl := Sum.inl.inj he
      obtain rfl := Subsingleton.elim (α := Fin 1) i j
      rfl
    · exact nomatch he
    · exact nomatch he
    · have hij := Sum.inr.inj he
      have hkl : k = l := Subtype.ext <|
        (tag_enum A tag k i).symm.trans ((congrArg tag hij).trans (tag_enum A tag l j))
      subst l
      obtain rfl := (enum A tag k).injective (Subtype.ext hij)
      rfl
  · rintro (a | x)
    · exact ⟨⟨.inl a, 0⟩, rfl⟩
    · let k : used tag := ⟨tag x, mem_used.mpr ⟨x, rfl⟩⟩
      let y : fiber tag k := ⟨x, mem_fiber.mpr rfl⟩
      refine ⟨⟨.inr k, (enum A tag k).symm y⟩, ?_⟩
      exact congrArg Sum.inr (congrArg Subtype.val ((enum A tag k).apply_symm_apply y))

/-- All and only the original items, each exactly once. -/
noncomputable def itemEquiv : Pos (nn A tag) ≃ A ⊕ X :=
  Equiv.ofBijective (item A tag) (item_bijective A tag)

@[simp] lemma itemEquiv_inl (a : A) (j) :
    itemEquiv A tag ⟨.inl a,j⟩ = .inl a := rfl

@[simp] lemma itemEquiv_inr (k : used tag) (j) :
    itemEquiv A tag ⟨.inr k,j⟩ = .inr (enum A tag k j) := rfl

/-- Cyclic successor within each array; definitionally the successor used by `closeBatches`. -/
def next {B : Type*} (n : B → ℕ) : Equiv.Perm (Pos n) where
  toFun i := ⟨i.1, i.2 + 1⟩
  invFun i := ⟨i.1, i.2 - 1⟩
  left_inv := by rintro ⟨b,i⟩; simp
  right_inv := by rintro ⟨b,i⟩; simp

/-- Transport a filtered cardinality along an equivalence. -/
theorem card_filter_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (q : J → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i => q (e i)).card = (Finset.univ.filter q).card := by
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi; simpa using hi
  · intro _ _ _ _ h; exact e.injective h
  · intro j hj; exact ⟨e.symm j, by simpa using hj, e.apply_symm_apply _⟩

/-- Count endpoint predicates separately on the singleton and tagged items. -/
theorem card_filter_sum {I J : Type*} [Fintype I] [Fintype J]
    (q : I ⊕ J → Prop) [DecidablePred q] :
    (Finset.univ.filter q).card = (Finset.univ.filter fun i => q (.inl i)).card +
      (Finset.univ.filter fun j => q (.inr j)).card := by
  rw [← Finset.card_disjSum]
  congr 1; ext (i|j) <;> simp

/-- Count requests *with multiplicity*: charge an end and the next start separately,
including when both equal `v`. Reindexing the starts preserves their total. -/
theorem request_count {B V : Type*} [Fintype B] [DecidableEq V] (n : B → ℕ)
    (a z : Pos n → V) (hne : ∀ i, a i ≠ z i) (v : V) :
    (Finset.univ.filter fun i => z i = v).card +
      (Finset.univ.filter fun i => a (next n i) = v).card =
      (Finset.univ.filter fun i => a i = v ∨ z i = v).card := by
  classical
  have hd : Disjoint (Finset.univ.filter fun i => a i = v) (Finset.univ.filter fun i => z i = v) :=
    Finset.disjoint_left.mpr fun i hi hj => hne i ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  rw [card_filter_equiv (next n) (fun i => a i = v), Finset.filter_or,
    Finset.card_union_of_disjoint hd, Nat.add_comm]

end Erdos184.EG.BatchIndex
