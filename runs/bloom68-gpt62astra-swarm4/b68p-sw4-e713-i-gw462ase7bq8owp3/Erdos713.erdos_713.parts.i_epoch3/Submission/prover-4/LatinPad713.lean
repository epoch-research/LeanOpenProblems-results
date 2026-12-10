import Submission.LatinExtract713
import Submission.LatinRows713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Padding a pencil's extracted rectangle to a square

Embed each of the row, column, and symbol types independently into `Fin m`.
`P.paddedCell` reads the original entry on embedded coordinates and returns
`none` elsewhere. `P.exists_padded_cell` packages the Latin laws and the exact
count of holes for this square. No nonemptiness assumption on an axis is needed.
-/

namespace Erdos713.LatinExtract.Pencil

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} {G : SimpleGraph V} (P : Pencil G) {m : ℕ}
variable (eX : P.X ↪ Fin m) (eY : P.Y ↪ Fin m) (eZ : P.Z ↪ Fin m)

/-- Read an extracted entry using partial inverses for the row and column labels.
A missing preimage or an original hole gives `none`. -/
def paddedCell (i j : Fin m) : Option (Fin m) :=
  (Function.partialInv eX i).bind fun x =>
    (Function.partialInv eY j).bind fun y => (P.cell x y).map eZ

@[simp] theorem paddedCell_apply (x : P.X) (y : P.Y) :
    P.paddedCell eX eY eZ (eX x) (eY y) = (P.cell x y).map eZ := by
  simp [paddedCell, Function.partialInv_left eX.injective, Function.partialInv_left eY.injective]

/-- A padded entry is present exactly when it is the relabeling of an original entry. -/
theorem paddedCell_eq_some_iff {i j a : Fin m} :
    P.paddedCell eX eY eZ i j = some a ↔
      ∃ x, eX x = i ∧ ∃ y, eY y = j ∧ ∃ z, P.cell x y = some z ∧ eZ z = a := by
  simp only [paddedCell, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    eX.injective.isPartialInv _ i, eY.injective.isPartialInv _ j]

/-- Partial Latinity and the equal-off-diagonals rule survive padding. -/
theorem paddedCell_laws (hU : CodegUnique G) (hF : Polarity.H.Free G) :
    LatinRows.Laws (P.paddedCell eX eY eZ) := by
  constructor
  · intro i j j' a hij hij'
    obtain ⟨x, rfl, y, rfl, z, hxy, rfl⟩ := (P.paddedCell_eq_some_iff eX eY eZ).1 hij
    obtain ⟨y', rfl, hxy'⟩ : ∃ y', eY y' = j' ∧ P.cell x y' = some z := by
      simpa [paddedCell_eq_some_iff] using hij'
    exact congrArg eY (P.row_inj hU hxy hxy')
  · intro i i' j a hij hi'j
    obtain ⟨x, rfl, y, rfl, z, hxy, rfl⟩ := (P.paddedCell_eq_some_iff eX eY eZ).1 hij
    obtain ⟨x', rfl, hx'y⟩ : ∃ x', eX x' = i' ∧ P.cell x' y = some z := by
      simpa [paddedCell_eq_some_iff] using hi'j
    exact congrArg eX (P.col_inj hU hxy hx'y)
  · intro i i' j j' a b c _ _ h11 h12 h21 h22
    obtain ⟨x, rfl, y, rfl, z, hxy, rfl⟩ := (P.paddedCell_eq_some_iff eX eY eZ).1 h11
    obtain ⟨x', rfl, y', rfl, z', hx'y', rfl⟩ := (P.paddedCell_eq_some_iff eX eY eZ).1 h22
    obtain ⟨w, hxy', rfl⟩ : ∃ w, P.cell x y' = some w ∧ eZ w = c := by
      simpa using h12
    have hx'y : P.cell x' y = some w := by simpa using h21
    exact congrArg eZ (P.rectangle hU hF hxy hxy' hx'y hx'y')

variable [Fintype V]

/-- Padding sends the set of filled positions to its image under the product embedding. -/
theorem paddedCell_filled :
    (univ.filter fun ij : Fin m × Fin m => P.paddedCell eX eY eZ ij.1 ij.2 ≠ none) =
      P.filled.map (eX.prodMap eY) := by
  ext ij
  simp only [mem_filter, mem_univ, true_and, Option.ne_none_iff_exists', mem_map]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, hx, y, hy, z, hz, _⟩ := (P.paddedCell_eq_some_iff eX eY eZ).1 ha
    exact ⟨(x, y), P.mem_filled.mpr ⟨z, hz⟩, Prod.ext hx hy⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨z, hz⟩ := P.mem_filled.mp hxy
    exact ⟨eZ z, by simp [hz]⟩

/-- The padded holes and the clean transversals account for the whole square. -/
theorem paddedCell_holes_add_card (hU : CodegUnique G) :
    LatinRows.totalHoles (P.paddedCell eX eY eZ) + P.cleanFinset.card = m ^ 2 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m × Fin m)))
    (fun ij => P.paddedCell eX eY eZ ij.1 ij.2 = none)
  rw [P.paddedCell_filled eX eY eZ, card_map, P.card_filled hU] at h
  simpa only [LatinRows.totalHoles_eq_card_filter, card_univ, Fintype.card_prod,
    Fintype.card_fin, pow_two] using h

/-- A finite pencil rectangle can be padded to any order at least as large as each axis.
Its partial Latin square satisfies the diagonal law and has one filled cell per clean vertex. -/
theorem exists_padded_cell (hU : CodegUnique G) (hF : Polarity.H.Free G) (m : ℕ)
    (hX : Fintype.card P.X ≤ m) (hY : Fintype.card P.Y ≤ m) (hZ : Fintype.card P.Z ≤ m) :
    ∃ cell : Fin m → Fin m → Option (Fin m),
      LatinRows.Laws cell ∧ LatinRows.totalHoles cell + P.cleanFinset.card = m ^ 2 := by
  let eX := (Fintype.equivFin P.X).toEmbedding.trans (Fin.castLEEmb hX)
  let eY := (Fintype.equivFin P.Y).toEmbedding.trans (Fin.castLEEmb hY)
  let eZ := (Fintype.equivFin P.Z).toEmbedding.trans (Fin.castLEEmb hZ)
  exact ⟨P.paddedCell eX eY eZ, P.paddedCell_laws eX eY eZ hU hF,
    P.paddedCell_holes_add_card eX eY eZ hU⟩

end
end Erdos713.LatinExtract.Pencil
