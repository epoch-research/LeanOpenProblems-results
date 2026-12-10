import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-! # Restricting labels of a finite set of marks to their active rosters

`pick hS a` takes values in the *type of labels used by `S`*. Coordinates pull
back along subtype value; unary data on a roster extend back to the original
type even when the data's codomain has no default element. For any retained
`M ⊆ S` the actual image sizes, injectivity on the image, and pair caps are
preserved. None of the ambient types need be finite.
-/

namespace Erdos104.ActiveRoster

variable {I A B T : Type*} [DecidableEq A] [DecidableEq B]

/-- Type of the labels actually used in this role. Has its canonical finite type. -/
abbrev Labels (S : Finset I) (a : I → A) := ↥(S.image a)

@[simp] theorem card_labels (S : Finset I) (a : I → A) :
    Fintype.card (Labels S a) = (S.image a).card := Fintype.card_coe _

/-- Total retraction onto active labels, using an arbitrary active label elsewhere. -/
noncomputable def label {S : Finset I} (hS : S.Nonempty) (a : I → A) (x : A) : Labels S a :=
  if h : x ∈ S.image a then ⟨x,h⟩ else ⟨a hS.choose, Finset.mem_image_of_mem a hS.choose_spec⟩

@[simp] theorem coe_label {S : Finset I} (hS : S.Nonempty) (a : I → A) {x : A}
    (hx : x ∈ S.image a) : (label hS a x : A) = x := by simp [label,hx]

@[simp] theorem label_coe {S : Finset I} (hS : S.Nonempty) (a : I → A) (x : Labels S a) :
    label hS a (x:A) = x := Subtype.ext (coe_label hS a x.property)

/-- New role map on the original mark type. No restriction of the mark type is needed. -/
noncomputable def pick {S : Finset I} (hS : S.Nonempty) (a : I → A) (e : I) : Labels S a :=
  label hS a (a e)

@[simp] theorem coe_pick {S : Finset I} (hS : S.Nonempty) (a : I → A) {e : I} (he : e ∈ S) :
    (pick hS a e : A) = a e := coe_label hS a (Finset.mem_image_of_mem _ he)

theorem pick_eq_iff {S : Finset I} (hS : S.Nonempty) (a : I → A) {e f : I}
    (he : e ∈ S) (hf : f ∈ S) : pick hS a e = pick hS a f ↔ a e = a f := by
  rw [Subtype.ext_iff, coe_pick hS a he, coe_pick hS a hf]

theorem pick_eq_label_iff {S : Finset I} (hS : S.Nonempty) (a : I → A) {e : I} (he : e ∈ S)
    (x : Labels S a) : pick hS a e = x ↔ a e = (x : A) := by
  rw [Subtype.ext_iff, coe_pick hS a he]

/-- Extend a newly produced unary tag, without a nonempty-codomain assumption. -/
noncomputable def extend {S : Finset I} (hS : S.Nonempty) (a : I → A) (u : Labels S a → T) (x : A) : T :=
  u (label hS a x)

@[simp] theorem extend_apply {S : Finset I} (hS : S.Nonempty) (a : I → A) (u : Labels S a → T) (e : I) :
    extend hS a u (a e) = u (pick hS a e) := rfl

@[simp] theorem extend_coe {S : Finset I} (hS : S.Nonempty) (a : I → A) (u : Labels S a → T) (x : Labels S a) :
    extend hS a u (x : A) = u x := by simp [extend]

/-- Unary coordinates can be restricted to a roster by composition with `Subtype.val`. -/
theorem comp_pick {S : Finset I} (hS : S.Nonempty) (a : I → A) (u : A → T) {e : I} (he : e ∈ S) :
    (u ∘ Subtype.val) (pick hS a e) = u (a e) := congrArg u (coe_pick hS a he)

@[simp] theorem image_coe {S M : Finset I} (hS : S.Nonempty) (a : I → A) (hM : M ⊆ S) :
    (M.image (pick hS a)).image Subtype.val = M.image a := by
  rw [←Finset.image_comp]
  exact Finset.image_congr (fun e he => coe_pick hS a (hM he))

/-- Width of a role on every later retained subset, not just on the original `S`. -/
theorem image_card {S M : Finset I} (hS : S.Nonempty) (a : I → A) (hM : M ⊆ S) :
    (M.image (pick hS a)).card = (M.image a).card := by
  rw [← image_coe hS a hM, Finset.card_image_of_injective _ Subtype.val_injective]

theorem extend_injOn {S M : Finset I} (hS : S.Nonempty) (a : I → A) (hM : M ⊆ S)
    {u : Labels S a → T} (hu : Set.InjOn u (M.image (pick hS a) : Set (Labels S a))) :
    Set.InjOn (extend hS a u) (M.image a : Set A) := by
  intro x hx y hy he
  obtain ⟨e,heM,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨f,hfM,rfl⟩ := Finset.mem_image.mp hy
  exact (pick_eq_iff hS a (hM heM) (hM hfM)).mp
    (hu (Finset.mem_image_of_mem _ heM) (Finset.mem_image_of_mem _ hfM) he)

/-- Original injective tags also pull to the active roster. -/
theorem pull_injOn {S M : Finset I} (hS : S.Nonempty) (a : I → A) (hM : M ⊆ S)
    {u : A → T} (hu : Set.InjOn u (M.image a : Set A)) :
    Set.InjOn (u ∘ Subtype.val) (M.image (pick hS a) : Set (Labels S a)) := by
  intro x hx y hy he
  apply Subtype.ext
  apply hu _ _ he
  · rw [← image_coe hS a hM]; exact Finset.mem_image_of_mem _ hx
  · rw [← image_coe hS a hM]; exact Finset.mem_image_of_mem _ hy

/-- All pair-fibers are literally the old ones at used labels. -/
theorem pair_filter {S M : Finset I} (hS : S.Nonempty) (a : I → A) (b : I → B) (hM : M ⊆ S)
    (x : Labels S a) (y : Labels S b) :
    M.filter (fun e => pick hS a e = x ∧ pick hS b e = y) =
    M.filter (fun e => a e = (x : A) ∧ b e = (y : B)) := by
  ext e
  simp only [Finset.mem_filter]
  exact and_congr_right fun he => and_congr (pick_eq_label_iff hS a (hM he) x) (pick_eq_label_iff hS b (hM he) y)

/-- Exact pull/push equivalence for a pair cap on a retained family. -/
theorem pair_cap_iff {S M : Finset I} (hS : S.Nonempty) (a : I → A) (b : I → B) (hM : M ⊆ S) (k : ℕ) :
    (∀ x y, (M.filter fun e => pick hS a e = x ∧ pick hS b e = y).card ≤ k) ↔
    (∀ x y, (M.filter fun e => a e = x ∧ b e = y).card ≤ k) := by
  constructor
  · intro H x y
    refine (Finset.card_le_card ?_).trans (H (label hS a x) (label hS b y))
    exact Finset.monotone_filter_right _ fun e _ ⟨ha,hb⟩ => ⟨congrArg (label hS a) ha, congrArg (label hS b) hb⟩
  · intro H x y
    rw [pair_filter hS a b hM]
    exact H _ _

end Erdos104.ActiveRoster
