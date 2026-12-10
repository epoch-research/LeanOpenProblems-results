import Submission.UnitFrontierBasic

/-!
# Full physical unit restoration

One entire member is chosen from each input packing.  Selection avoids the
whole frame and every other restored interior, across unequal roles as well
as unequal petals.  No source assignment is prescribed as an old pattern
interior.  Empty input interiors are allowed; positive `u` is explicit.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

variable {M N V : Type*}

/-- One distinguished root followed by the entire retained root block. -/
def rootsAt (y : V) (w : M → V) : Option M → V := Option.elim' y w

@[simp] theorem rootsAt_none (y : V) (w : M → V) : rootsAt y w none = y := rfl
@[simp] theorem rootsAt_some (y : V) (w : M → V) (r : M) : rootsAt y w (some r) = w r := rfl

/-- Natural-number cutoff; positivity of `u` avoids any truncated cancellation. -/
def unitThreshold (a u : ℕ) : ℕ := (a + 1) * u - a + 1

theorem unitThreshold_pos (a u : ℕ) : 0 < unitThreshold a u := by
  unfold unitThreshold
  omega

theorem unitThreshold_exact (a u : ℕ) (hu : 1 ≤ u) :
    unitThreshold a u + a = (a + 1) * u + 1 := by
  have h : a ≤ (a + 1) * u := by nlinarith
  unfold unitThreshold
  omega

theorem unitThreshold_one (a : ℕ) : unitThreshold a 1 = 2 := by
  simp [unitThreshold]

/-- An actual promoted copy, with the old port among the new nonroots. -/
def unitCopy {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V}
    (c : Copy F G) (z : V) (hz : ∀ x, z ≠ c x)
    (he : G.Adj z (c (.inl none))) : Copy (unitPattern F) G :=
  (addLeafCopy (.inl none) c z hz he).comp (unitIso F).toCopy

@[simp] theorem unitCopy_new {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V}
    (c : Copy F G) (z : V) (hz : ∀ x, z ≠ c x) (he : G.Adj z (c (.inl none))) :
    unitCopy c z hz he (.inl none) = z := rfl
@[simp] theorem unitCopy_root {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V}
    (c : Copy F G) (z : V) (hz : ∀ x, z ≠ c x) (he : G.Adj z (c (.inl none))) (r : M) :
    unitCopy c z hz he (.inl (some r)) = c (.inl (some r)) := rfl
@[simp] theorem unitCopy_port {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V}
    (c : Copy F G) (z : V) (hz : ∀ x, z ≠ c x) (he : G.Adj z (c (.inl none))) :
    unitCopy c z hz he (.inr none) = c (.inl none) := rfl
@[simp] theorem unitCopy_nonroot {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V}
    (c : Copy F G) (z : V) (hz : ∀ x, z ≠ c x) (he : G.Adj z (c (.inl none))) (a : N) :
    unitCopy c z hz he (.inr (some a)) = c (.inr a) := rfl

/-- The unit physical restoration theorem.  `frame` includes EVERY final root
and EVERY selected old-port image.  The input packings may overlap arbitrarily
before selection. Neither a tree assumption nor root independence is needed. -/
theorem unit_restore [Fintype M] [Fintype N]
    {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V} {u q : ℕ}
    (hu : 1 ≤ u) (hq : unitThreshold (Fintype.card N) u ≤ q)
    (w : Option M → V) (y : Fin u → V)
    (hframe : Function.Injective (Sum.elim w y : Option M ⊕ Fin u → V))
    (hedge : ∀ j, G.Adj (w none) (y j))
    (hamp : ∀ j, Ample F G (rootsAt (y j) (fun r => w (some r))) q) :
    Ample (unitPattern F) G w u := by
  letI : DecidableEq (Fin u) := Classical.decEq _
  let frame : Option M ⊕ Fin u → V := Sum.elim w y
  let S : Finset V := univ.image frame
  let wi (j : Fin u) := rootsAt (y j) (fun r => w (some r))
  have hwi (j : Fin u) : Function.Injective (wi j) := by
    rintro (_ | r) (_ | s) he
    · rfl
    · have hz : (Sum.inr j : Option M ⊕ Fin u) = .inl (some s) := hframe he
      cases hz
    · have hz : (Sum.inl (some r) : Option M ⊕ Fin u) = .inr j := hframe he
      cases hz
    · exact Sum.inl_injective (hframe he)
  have hwS (j : Fin u) (r : Option M) : wi j r ∈ S := by
    cases r with
    | none => exact mem_image.mpr ⟨.inr j, mem_univ _, rfl⟩
    | some r => exact mem_image.mpr ⟨.inl (some r), mem_univ _, rfl⟩
  have hS : S.card = Fintype.card (Option M) + u := by
    rw [card_image_of_injective _ hframe, card_univ, Fintype.card_sum, Fintype.card_fin]
  have hbudget (j : Fin u) : S.card - Fintype.card (Option M) +
      (∑ _k ∈ univ.erase j, Fintype.card N) < q := by
    have hs := sum_erase_add univ (fun _k : Fin u => Fintype.card N) (mem_univ j)
    have ht : (∑ _k : Fin u, Fintype.card N) = u * Fintype.card N := by simp
    rw [ht] at hs
    have he := unitThreshold_exact (Fintype.card N) u hu
    have hm : (Fintype.card N + 1) * u = u * Fintype.card N + u := by ring
    rw [hS]
    omega
  obtain ⟨c, hc, hd, havoid⟩ := ForestRestoration.select_inputs
    (fun _j : Fin u => F) G wi (fun _ => q) S hwi hwS hamp hbudget
  have hrootS (r : Option M) : w r ∈ S := mem_image.mpr ⟨.inl r, mem_univ _, rfl⟩
  have hyS (j : Fin u) : y j ∈ S := mem_image.mpr ⟨.inr j, mem_univ _, rfl⟩
  have hz (j : Fin u) (x : Option M ⊕ N) : w none ≠ c j x := by
    cases x with
    | inl r =>
      rw [hc j r]
      cases r with
      | none =>
        intro he
        have hh : (Sum.inl none : Option M ⊕ Fin u) = .inr j := hframe he
        cases hh
      | some r =>
        intro he
        have hh : (Sum.inl none : Option M ⊕ Fin u) = .inl (some r) := hframe he
        cases hh
    | inr a =>
      intro he
      exact Set.disjoint_left.mp (havoid j) ⟨a, rfl⟩ (show c j (.inr a) ∈ S from by rw [← he]; exact hrootS none)
  have hed (j : Fin u) : G.Adj (w none) (c j (.inl none)) := by
    rw [hc j none]
    exact hedge j
  let cplus (j : Fin u) := unitCopy (c j) (w none) (hz j) (hed j)
  refine ⟨cplus, ?_, ?_⟩
  · intro j r
    cases r with
    | none => rfl
    | some r => exact hc j (some r)
  · apply (internallyDisjoint_iff _).mpr
    intro j k hjk a b he
    cases a with
    | none =>
      cases b with
      | none =>
        change c j (.inl none) = c k (.inl none) at he
        rw [hc j none, hc k none] at he
        exact hjk (Sum.inr_injective (hframe he))
      | some b =>
        change c j (.inl none) = c k (.inr b) at he
        rw [hc j none] at he
        exact Set.disjoint_left.mp (havoid k) ⟨b,rfl⟩ (show c k (.inr b) ∈ S from by rw [← he]; exact hyS j)
    | some a =>
      cases b with
      | none =>
        change c j (.inr a) = c k (.inl none) at he
        rw [hc k none] at he
        exact Set.disjoint_left.mp (havoid j) ⟨a,rfl⟩ (show c j (.inr a) ∈ S from by rw [he]; exact hyS k)
      | some b =>
        exact Set.disjoint_left.mp (hd hjk) ⟨a,rfl⟩ ⟨b,he.symm⟩

/-- Consequently an actual rooted power exists. The stronger physical packing
theorem above itself needs no root-independence premise. -/
theorem unit_restore_power [Fintype M] [Fintype N]
    {F : SimpleGraph (Option M ⊕ N)} {G : SimpleGraph V} {u q : ℕ}
    (hu : 1 ≤ u) (hq : unitThreshold (Fintype.card N) u ≤ q)
    (w : Option M → V) (y : Fin u → V)
    (hframe : Function.Injective (Sum.elim w y : Option M ⊕ Fin u → V))
    (hedge : ∀ j, G.Adj (w none) (y j))
    (hamp : ∀ j, Ample F G (rootsAt (y j) (fun r => w (some r))) q) :
    HasRootedPower (unitPattern F) G w u :=
  (unit_restore hu hq w y hframe hedge hamp).hasRootedPower (hframe.comp Sum.inl_injective)

end Erdos571.UnitFrontier
