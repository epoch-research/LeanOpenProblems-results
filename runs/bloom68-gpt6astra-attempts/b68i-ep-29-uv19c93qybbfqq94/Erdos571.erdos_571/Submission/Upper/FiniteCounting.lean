import Mathlib

/-!
# Finite covering estimates used by the upper-transfer argument

The results here count actual finite families. In particular `card_le_sum_cover`
is the union bound with overlaps allowed.
-/

namespace Erdos571.Upper

open Finset Function

/-- A finite cover bounds cardinality by the sum of the sizes of its pieces. -/
theorem card_le_sum_cover {A I : Type*} [Fintype A] [Fintype I]
    (P : A → Prop) (Q : I → A → Prop)
    [DecidablePred P] [∀ i, DecidablePred (Q i)]
    (h : ∀ a, P a → ∃ i, Q i a) :
    Fintype.card {a // P a} ≤ ∑ i, Fintype.card {a // Q i a} := by
  classical
  let f : {a // P a} → Σ i, {a // Q i a} := fun a =>
    ⟨(h a.val a.property).choose, ⟨a.val, (h a.val a.property).choose_spec⟩⟩
  have hf : Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : Σ i, {a // Q i a} => x.2.val) hab)
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective f hf

/-- Restricting a family by a predicate partitions its cardinality exactly. -/
theorem card_subtype_add_compl {A : Type*} [Fintype A] (P : A → Prop)
    [DecidablePred P] :
    Fintype.card {a // P a} + Fintype.card {a // ¬ P a} = Fintype.card A := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)

/-- A bounded exceptional family can be deleted without losing a prescribed
strict lower bound. This form avoids natural-number subtraction. -/
theorem lt_card_subtype_of_add_lt {A : Type*} [Fintype A] (P : A → Prop)
    [DecidablePred P] (b L : ℕ)
    (hbad : Fintype.card {a // ¬ P a} ≤ b)
    (h : b + L < Fintype.card A) :
    L < Fintype.card {a // P a} := by
  have := card_subtype_add_compl P
  omega


/-- Double counting the edges of an arbitrary finite bipartite relation. -/
theorem sum_row_eq_sum_column {A B : Type*} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (Y : Finset B) (R : A → B → Prop) [DecidableRel R] :
    (∑ x ∈ X, (Y.filter (R x)).card) =
      ∑ y ∈ Y, (X.filter (fun x => R x y)).card := by
  simp only [Finset.card_filter]
  exact sum_comm

/-- A largest fiber occupies at least a `1 / |B|` fraction, in a division-free
form. The chosen value is attained by an element of the original family. -/
theorem exists_large_fiber {A B : Type*} [DecidableEq A] [DecidableEq B] [Fintype B]
    (s : Finset A) (f : A → B) (hs : s.Nonempty) :
    ∃ a ∈ s, s.card ≤ Fintype.card B * (s.filter (fun x => f x = f a)).card := by
  classical
  obtain ⟨b, hb, hmax⟩ := (s.image f).exists_max_image
    (fun b => (s.filter (fun x => f x = b)).card) (hs.image f)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  refine ⟨a, ha, ?_⟩
  calc
    s.card = ∑ b ∈ s.image f, (s.filter (fun x => f x = b)).card :=
      card_eq_sum_card_image f s
    _ ≤ ∑ _b ∈ s.image f, (s.filter (fun x => f x = f a)).card := sum_le_sum hmax
    _ = (s.image f).card * (s.filter (fun x => f x = f a)).card := by simp
    _ ≤ Fintype.card B * (s.filter (fun x => f x = f a)).card :=
      Nat.mul_le_mul_right _ (card_le_univ _)

/-- The total row mass is bounded by a threshold contribution and the number
of rich rows times the number of columns. -/
theorem sum_rows_le_threshold {A B : Type*} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (Y : Finset B) (R : A → B → Prop) [DecidableRel R] (t : ℕ) :
    (∑ x ∈ X, (Y.filter (R x)).card) ≤
      X.card * t + (X.filter (fun x => t < (Y.filter (R x)).card)).card * Y.card := by
  classical
  let U := X.filter (fun x => t < (Y.filter (R x)).card)
  let W := X.filter (fun x => ¬ t < (Y.filter (R x)).card)
  have hU : (∑ x ∈ U, (Y.filter (R x)).card) ≤ U.card * Y.card := by
    calc
      _ ≤ ∑ _x ∈ U, Y.card := sum_le_sum fun x _ => card_filter_le _ _
      _ = _ := by simp
  have hW : (∑ x ∈ W, (Y.filter (R x)).card) ≤ W.card * t := by
    calc
      _ ≤ ∑ _x ∈ W, t := by
        apply sum_le_sum
        intro x hx
        exact Nat.le_of_not_lt (mem_filter.mp hx).2
      _ = _ := by simp
  calc
    _ = (∑ x ∈ U, (Y.filter (R x)).card) + ∑ x ∈ W, (Y.filter (R x)).card :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ U.card * Y.card + W.card * t := add_le_add hU hW
    _ ≤ U.card * Y.card + X.card * t :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_filter_le _ _)) _
    _ = _ := by simp only [U, Nat.add_comm]

end Erdos571.Upper
