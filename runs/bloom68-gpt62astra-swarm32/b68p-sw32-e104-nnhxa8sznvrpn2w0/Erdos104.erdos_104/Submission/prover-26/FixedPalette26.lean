import Submission.ColGeneric25
import Mathlib.Data.Fintype.EquivFin

/-!
# Packaging finite speed palettes for a fixed-row generic-column argument

The endpoint speed coordinate functions below are functions of the *actual column*,
not of the row, its spoke, or its chosen speed. The bounds are needed only where the
adjacency identities are used, and neither a nonempty palette nor a positive slot
bound is assumed. No uniform bound is needed on the palettes of the fixed rows.
-/

namespace Erdos104.FixedPalette26

open Filter ColGeneric25

noncomputable section
variable {F I R L : Type*}

/-- A padded enumeration of an arbitrary finite palette. The default is immaterial:
only `slot_of_mem` is used, and the proof of the speed identity uses an actual member. -/
def paletteSlot [Zero F] (M : ℕ) (s : Finset F) (l : Fin M) : F :=
  if h : l.val < Fintype.card s then
    ((Fintype.equivFin ↥s).symm ⟨l.val, h⟩).val else 0

/-- On a palette of size ≤ `M`, every actual value appears. Includes `M=0`, with
empty palette, and permits padded repeats when the palette is smaller than `M`. -/
theorem slot_of_mem [Zero F] {M : ℕ} {s : Finset F} (h : s.card ≤ M) {u : F} (hu : u ∈ s) :
    ∃ l : Fin M, paletteSlot M s l = u := by
  let e := Fintype.equivFin ↥s
  let n := e ⟨u, hu⟩
  have hn : n.val < Fintype.card s := n.isLt
  let l : Fin M := ⟨n.val, hn.trans_le ((Fintype.card_coe s).le.trans h)⟩
  refine ⟨l, ?_⟩
  change (if hl : n.val < Fintype.card s then (e.symm ⟨n.val,hl⟩).val else 0) = u
  rw [dif_pos hn]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨u,hu⟩)

/-- Fixed-row/endpoint split length, oriented as in `ColGeneric25.Pin.D`. -/
def splitD [Field F] (a p : Pin F) : F := (p.z - a.z) * (p.w - a.w)

/-- Product-rule derivative of the split squared length, using just the four actual
coordinates and four velocity values. No derivation on a germ field appears. -/
def splitJ [Field F] (a p : Pin F) : F :=
  (p.dz - a.dz) * (p.w - a.w) + (p.z - a.z) * (p.dw - a.dw)

/-- Actual speed identity in the same fixed field. Row and column palettes are both
Finsets here; this is not a generic square premise. Multiplication associates as in
`DivSpeed.Concrete.field_palettes`. -/
def ActualSpeed [Field F] (a p : Pin F) (A S : Finset F) : Prop :=
  splitJ a p ≠ 0 ∧ ∃ s ∈ A, ∃ t ∈ S,
    splitJ a p ^ 2 = (s + t)^2 * splitD a p * (splitD a p - 4)

/-- Exactly four coordinate functions and `M` column speed functions. -/
def paletteSlots [Field F] (M : ℕ) (p : L → Pin F) (S : L → Finset F) : Slot M → L → F :=
  slots (fun x => (p x).z) (fun x => (p x).w) (fun x => (p x).dz) (fun x => (p x).dw)
    (fun l x => paletteSlot M (S x) l)

/-- The actual chosen neighbor speed and row speed give the `ColGeneric25.Row`
identity at the true spoke, without relying on any of the padding. -/
theorem row_of_actual [Field F] {M : ℕ} {p : L → Pin F} {S : L → Finset F}
    {a : Pin F} {A : Finset F} {x : L} (cap : (S x).card ≤ M)
    (h : ActualSpeed a (p x) A (S x)) : Row a A (fun s => paletteSlots M p S s x) := by
  obtain ⟨hne, s, hs, t, ht, he⟩ := h
  obtain ⟨l, e⟩ := slot_of_mem cap ht
  refine ⟨s, hs, l, ⟨?_, ?_⟩⟩
  · simpa [Pin.J, paletteSlots, slots, splitJ] using hne
  · simpa only [Pin.D, Pin.J, paletteSlots, slots, Algebra.algebraMap_self, RingHom.id_apply,
      e, splitD, splitJ, mul_assoc] using he

/-- Window/adjacency lift: neither the cap nor speed identity need hold away from
true edges on the individually good stages of each fixed row. -/
theorem trueRows [Field F] {M : ℕ} {U : Ultrafilter R} {window : R → Finset L}
    {adj : I → R × L → Prop} {a : I → Pin F} {A : I → Finset F}
    {p : R × L → Pin F} {S : R × L → Finset F}
    (h : ∀ i, ∀ᶠ r in U, ∀ b ∈ window r, adj i (r,b) →
      (S (r,b)).card ≤ M ∧ ActualSpeed (a i) (p (r,b)) (A i) (S (r,b))) :
    ∀ i, ∀ᶠ r in U, ∀ b ∈ window r, adj i (r,b) →
      Row (a i) (A i) (fun s => paletteSlots M p S s (r,b)) := by
  intro i
  filter_upwards [h i] with r hr
  intro b hb ha
  exact row_of_actual (hr b hb ha).1 (hr b hb ha).2

end
end Erdos104.FixedPalette26
