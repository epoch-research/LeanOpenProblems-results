import Submission.StaticFrontInput
import Submission.CubePlane

/-! # Caps for the original labels of a selected row

Order the three labels as static, moving, moving. Restriction to any finset of
marks and translation by one scalar per row preserve the needed fiber bounds.
-/

noncomputable section
namespace Erdos104.StaticFront
open Finset SplitGerms

/-- From the static-first order to the role index in the original row. -/
def oldRole : Fin 3 → Fin 3 := ![2, 0, 1]

theorem oldRole_injective : Function.Injective oldRole := by decide

/-- Untranslated split labels of the actual flagged sites, in static-first order. -/
def old (R : Row) (r : Fin 3) (e : R.E) : LC :=
  ![R.split.z ⟨2, R.a e⟩, R.split.z ⟨0, R.b e⟩, R.split.z ⟨1, R.c e⟩] r

theorem old_eq_z (R : Row) (r : Fin 3) (e : R.E) :
    old R r e = R.split.z ⟨oldRole r, R.flag e (oldRole r)⟩ := by
  fin_cases r <;> rfl

/-- Equality of split labels, even across roles, is equality of the original planar sites. -/
theorem old_eq_iff (R : Row) (r s : Fin 3) (e f : R.E) :
    old R r e = old R s f ↔ (R.flag e (oldRole r)).val = (R.flag f (oldRole s)).val := by
  rw [old_eq_z, old_eq_z, R.split.inj_z.eq_iff]
  constructor
  · exact fun h ↦ congrArg (fun p : Σ i, R.Sites i ↦ p.2.val) h
  · intro h
    have hk : oldRole r = oldRole s := R.separate _ _ _ (R.flag e _).property (by
      rw [h]; exact (R.flag f _).property)
    obtain rfl := oldRole_injective hk
    exact congrArg (Sigma.mk (oldRole r)) (Subtype.ext h)

theorem old_eq_iff_flag (R : Row) (r : Fin 3) (e f : R.E) :
    old R r e = old R r f ↔ R.flag e (oldRole r) = R.flag f (oldRole r) :=
  (old_eq_iff R r r e f).trans Subtype.ext_iff.symm

open Classical in
/-- Each selected role range fits in its original roster. -/
theorem old_range_le {R : Row} (W : Finset R.E) (r : Fin 3) :
    (W.image (old R r)).card ≤ R.width := by
  let z (i : R.Sites (oldRole r)) := R.split.z ⟨oldRole r, i⟩
  have hs : W.image (old R r) ⊆ univ.image z := image_subset_iff.mpr fun e _ ↦
    mem_image.mpr ⟨R.flag e (oldRole r), mem_univ _, (old_eq_z R r e).symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (R.sites_le _))

open Classical in
/-- A nonempty pair fiber supplies two actual flags to which the original cap applies. -/
theorem old_pair_le {R : Row} (W : Finset R.E) (r s : Fin 3) (hrs : r ≠ s) (x y : LC) :
    (W.filter fun e ↦ old R r e = x ∧ old R s e = y).card ≤ 2 := by
  let T := W.filter fun e ↦ old R r e = x ∧ old R s e = y
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with h | ⟨f, hf⟩
  · simp [h]
  · obtain ⟨hfx, hfy⟩ := (mem_filter.mp hf).2
    apply le_trans _ (R.cap (oldRole r) (oldRole s) (oldRole_injective.ne hrs)
      (R.flag f (oldRole r)) (R.flag f (oldRole s)))
    apply card_le_card
    intro e he
    obtain ⟨hex, hey⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, (old_eq_iff_flag R r e f).mp (hex.trans hfx.symm),
      (old_eq_iff_flag R s e f).mp (hey.trans hfy.symm)⟩

open Classical in
/-- Slice a unary fiber by any distinct role; at most two marks occur in each slice. -/
theorem old_fiber_le {R : Row} (W : Finset R.E) (r s : Fin 3) (hrs : r ≠ s) (x : LC) :
    (W.filter fun e ↦ old R r e = x).card ≤ 2 * R.width := by
  let T := W.filter fun e ↦ old R r e = x
  calc T.card ≤ 2 * (T.image (old R s)).card := card_le_mul_card_image _ _ (fun y _ ↦ by
         simpa only [T, filter_filter] using old_pair_le W r s hrs x y)
       _ ≤ 2 * R.width := Nat.mul_le_mul_left _ (old_range_le T s)

variable (R : ℕ → Row) (W : ∀ n, Finset (R n).E) (shift : ℕ → LC)

/-- The same selected marks and a common translation for all roles in each row. -/
def centered (r : Fin 3) (e : Sigma (fun n ↦ ↥(W n))) : LC :=
  old (R e.1) r e.2.val - shift e.1

/-- Within a row the common translation preserves the equality pattern across all roles. -/
theorem centered_eq_iff (n : ℕ) (r s : Fin 3) (e f : ↥(W n)) :
    centered R W shift r ⟨n,e⟩ = centered R W shift s ⟨n,f⟩ ↔
      old (R n) r e.val = old (R n) s f.val := sub_left_inj

private theorem card_select {α : Type*} (T : Finset α) (p : α → Prop) [DecidablePred p] :
    (univ.filter fun e : ↥T ↦ p e.val).card = (T.filter p).card := by
  rw [univ_eq_attach, filter_attach p T, card_map, card_attach]

open Classical in
theorem centered_pair_le (n : ℕ) (r s : Fin 3) (hrs : r ≠ s) (x y : LC) :
    (univ.filter fun e : ↥(W n) ↦ centered R W shift r ⟨n,e⟩ = x ∧
      centered R W shift s ⟨n,e⟩ = y).card ≤ 2 := by
  simp only [centered, sub_eq_iff_eq_add]
  exact (card_select (W n) (fun e ↦ old (R n) r e = x + shift n ∧
    old (R n) s e = y + shift n)).le.trans (old_pair_le (W n) r s hrs _ _)

/-- The union of the two translated selected rosters has size at most `2 * width`;
any specified pair labels at most two selected marks. -/
def centered_pairTags : QuarticCarrier.PairTags (fun n ↦ (R n).width)
    (centered R W shift 1) (centered R W shift 2) := by
  classical
  let S (n : ℕ) (r : Fin 3) := ((W n).image (old (R n) r)).image (· - shift n)
  have size (n r) : (S n r).card ≤ (R n).width := card_image_le.trans (old_range_le (W n) r)
  have mem (r) (e : Sigma (fun n ↦ ↥(W n))) : centered R W shift r e ∈ S e.1 r :=
    mem_image_of_mem _ (mem_image_of_mem _ e.2.property)
  refine ⟨fun n ↦ S n 1 ∪ S n 2, fun e ↦ mem_union_left _ (mem 1 e),
    fun e ↦ mem_union_right _ (mem 2 e), ⟨2, fun n ↦ ?_⟩,
    ⟨2, fun n ↦ centered_pair_le R W shift n 1 2 (by decide)⟩⟩
  calc (S n 1 ∪ S n 2).card ≤ (S n 1).card + (S n 2).card := card_union_le _ _
       _ ≤ (R n).width + (R n).width := add_le_add (size n 1) (size n 2)
       _ = 2 * (R n).width := (two_mul _).symm

/-- Slice the translated static fiber by the first moving role of the same marks. -/
theorem centered_linearFibers : QuarticCarrier.LinearFibers (fun n ↦ (R n).width)
    (centered R W shift 0) := by
  classical
  refine ⟨2, fun n x ↦ ?_⟩
  simp only [centered, sub_eq_iff_eq_add]
  exact (card_select (W n) (fun e ↦ old (R n) 0 e = x + shift n)).le.trans
    (old_fiber_le (W n) 0 1 (by decide) _)

end Erdos104.StaticFront
end
