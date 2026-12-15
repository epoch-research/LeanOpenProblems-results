import Mathlib

/-!
# The clean-rich to raw-heavy conversion

This is the finite, endpoint-fiber counting step behind equation (7) in the
proposed transfer.  It is deliberately independent of graphs: `F` is a finite
family, `endpoint` records an ordered endpoint pair, and `C` is the clean
predicate.  Raw heaviness counts *all* elements in the endpoint fiber.
The lemma does not prove that either the rich-clean or unclean families are
small; those are the difficult graph-theoretic inputs to Lemma 4.
-/

open Finset
open scoped Classical

namespace E571TransferRawHeavyConversion

variable {A E : Type*} [DecidableEq A] [DecidableEq E]

/-- All objects with a fixed endpoint label. -/
noncomputable def fiber (F : Finset A) (endpoint : A → E) (e : E) : Finset A :=
  F.filter fun p => endpoint p = e

/-- Clean and unclean objects within a raw fiber. -/
noncomputable def cleanFiber (F : Finset A) (endpoint : A → E) (C : A → Prop) (e : E) :
    Finset A := (fiber F endpoint e).filter C

noncomputable def dirtyFiber (F : Finset A) (endpoint : A → E) (C : A → Prop) (e : E) :
    Finset A := (fiber F endpoint e).filter fun p => ¬C p

/-- Objects whose *raw* endpoint fiber has at least `M` members. -/
noncomputable def heavy (F : Finset A) (endpoint : A → E) (M : ℕ) : Finset A :=
  F.filter fun p => M ≤ (fiber F endpoint (endpoint p)).card

/-- Clean objects whose clean endpoint fiber has at least `L` members. -/
noncomputable def richClean (F : Finset A) (endpoint : A → E) (C : A → Prop) (L : ℕ) :
    Finset A := F.filter fun p => C p ∧ L ≤ (cleanFiber F endpoint C (endpoint p)).card

/-- The unclean part of the family. -/
noncomputable def dirty (F : Finset A) (C : A → Prop) : Finset A :=
  F.filter fun p => ¬ C p

/-- The two parts partition each raw fiber. -/
theorem clean_add_dirty_fiber (F : Finset A) (endpoint : A → E) (C : A → Prop) (e : E) :
    (cleanFiber F endpoint C e).card + (dirtyFiber F endpoint C e).card =
      (fiber F endpoint e).card := by
  classical
  exact Finset.card_filter_add_card_filter_not C

/-- An unclean fiber is a fiber of the global unclean family. -/
theorem dirty_fiber_eq (F : Finset A) (endpoint : A → E) (C : A → Prop) (e : E) :
    fiber (dirty F C) endpoint e = dirtyFiber F endpoint C e := by
  classical
  ext p
  simp only [fiber, dirty, dirtyFiber, Finset.mem_filter]
  tauto

/-- If an endpoint fiber is clean-rich, all its clean members are in the
rich-clean family. -/
theorem rich_fiber_eq_of_rich (F : Finset A) (endpoint : A → E) (C : A → Prop)
    (L : ℕ) (e : E) (h : L ≤ (cleanFiber F endpoint C e).card) :
    fiber (richClean F endpoint C L) endpoint e = cleanFiber F endpoint C e := by
  classical
  ext p
  constructor
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hp'' := Finset.mem_filter.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp''.1, hp'.2⟩, hp''.2.1⟩
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hp'' := Finset.mem_filter.mp hp'.1
    have hrich : L ≤ (cleanFiber F endpoint C (endpoint p)).card := by
      rw [hp''.2]
      exact h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp''.1, hp'.2, hrich⟩, hp''.2⟩

/-- For one ordered endpoint pair, raw-heavy objects are covered by the
clean-rich ones and at most twice the unclean ones. -/
theorem heavy_fiber_le (F : Finset A) (endpoint : A → E) (C : A → Prop)
    (L M : ℕ) (hM : 2*L ≤ M) (e : E) :
    (fiber (heavy F endpoint M) endpoint e).card ≤
      (fiber (richClean F endpoint C L) endpoint e).card +
        2 * (fiber (dirty F C) endpoint e).card := by
  classical
  have hsub : fiber (heavy F endpoint M) endpoint e ⊆ fiber F endpoint e := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpF := (Finset.mem_filter.mp hp'.1).1
    exact Finset.mem_filter.mpr ⟨hpF, hp'.2⟩
  have hhle := Finset.card_le_card hsub
  have hparts := clean_add_dirty_fiber F endpoint C e
  have hd := dirty_fiber_eq F endpoint C e
  by_cases hr : L ≤ (cleanFiber F endpoint C e).card
  · have hc := rich_fiber_eq_of_rich F endpoint C L e hr
    rw [hc, hd]
    omega
  · by_cases hh : M ≤ (fiber F endpoint e).card
    · rw [hd]
      omega
    · have hempty : fiber (heavy F endpoint M) endpoint e = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp'' := Finset.mem_filter.mp hp'.1
        apply hh
        simpa only [hp'.2] using hp''.2
      simp only [hempty, Finset.card_empty, Nat.zero_le]

/-- The exact finite inequality `H_M ≤ R_L + 2 U` in Section 4, with
`M ≥ 2L`: `H_M` counts all objects on raw-heavy fibers, `R_L` counts clean
objects on clean-rich fibers, and `U` counts all unclean objects. -/
theorem raw_heavy_le_rich_clean_add_twice_dirty
    (F : Finset A) (endpoint : A → E) (C : A → Prop) (L M : ℕ) (hM : 2*L ≤ M) :
    (heavy F endpoint M).card ≤ (richClean F endpoint C L).card + 2*(dirty F C).card := by
  classical
  let T := F.image endpoint
  have hsum (S : Finset A) (hS : S ⊆ F) :
      S.card = ∑ e ∈ T, (fiber S endpoint e).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    exact Finset.mem_image.mpr ⟨p, hS hp, rfl⟩
  have hH : heavy F endpoint M ⊆ F := Finset.filter_subset _ _
  have hR : richClean F endpoint C L ⊆ F := Finset.filter_subset _ _
  have hD : dirty F C ⊆ F := Finset.filter_subset _ _
  calc
    (heavy F endpoint M).card = ∑ e ∈ T, (fiber (heavy F endpoint M) endpoint e).card :=
      hsum _ hH
    _ ≤ ∑ e ∈ T, ((fiber (richClean F endpoint C L) endpoint e).card +
        2*(fiber (dirty F C) endpoint e).card) :=
      Finset.sum_le_sum (fun e _ => heavy_fiber_le F endpoint C L M hM e)
    _ = (richClean F endpoint C L).card + 2*(dirty F C).card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum _ hR, ← hsum _ hD]

end E571TransferRawHeavyConversion
