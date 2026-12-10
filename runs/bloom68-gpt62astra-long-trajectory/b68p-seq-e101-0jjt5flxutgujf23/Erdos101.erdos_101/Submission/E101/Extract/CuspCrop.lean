import Submission.E101.Geometry.Crop
import Submission.E101.Extract.CuspSmall

/-!
# From unrestricted arity to the small cusp bound

The counting chart `D` and the width chart `B` may differ. The link is on
*physical names*: at every selected row each bank reads its labels from the
four slots of `D`, via a fixed wire-to-label map for that bank. In particular,
if both charts use the same numbering of wires, the maps can be the identity.
We restrict both banks to the *same* cropped alphabet, retaining their actual
slopes, offsets and points in the width chart. No small-board oracle is used.
-/

namespace E101.CuspSmall
open Finset CuspInfo
noncomputable section

variable {W R K : Type*} [Fintype W] {N : ℕ}

/-- The bank's two readings on a selected row are labels of named witnesses
on that row, not merely labels in a bank of the right population. -/
def Bank.UsesSlots (B : Bank R K N) (D : FourDiagram W R) (A : Finset R) (tag : W → Fin N) : Prop :=
  ∀ r ∈ A, ∀ i, ∃ j, tag (D.slot r j) = B.name i r

variable [Field K] [LinearOrder K]

private theorem restrict_bank {B : Bank R K N} {D : FourDiagram W R} {A s : Finset R}
    {b : Finset W} {t z : R → K} {w : K} {tag : W → Fin N}
    (fit : B.Fits A t z w) (uses : B.UsesSlots D A tag) (sub : s ⊆ A)
    (cover : ∀ r ∈ s, ∀ j, D.slot r j ∈ b) :
    ∃ (C : Bank s K b.card) (read : Fin b.card → Fin N),
      C.Fits univ (t ∘ Subtype.val) (z ∘ Subtype.val) w ∧ ∀ i (r : s), read (C.name i r) = B.name i r.val := by
  let e : b ≃ Fin b.card := Fintype.equivFinOfCardEq (Fintype.card_coe b)
  choose slot hslot using fun (i : Bool) (r : s) => uses r.val (sub r.property) i
  let name (i : Bool) (r : s) := e ⟨D.slot r.val (slot i r), cover r.val r.property _⟩
  let read (j : Fin b.card) := tag (e.symm j).val
  have hread (i : Bool) (r : s) : read (name i r) = B.name i r.val := by
    simpa only [read, name, Equiv.symm_apply_apply] using hslot i r
  let C : Bank s K b.card := ⟨name, B.offset ∘ read, B.slope ∘ read⟩
  refine ⟨C, read, ⟨fit.nonneg, fun j => fit.bound (read j), ?_, ?_⟩, hread⟩
  · intro r _ i
    change z r.val = B.offset (read (name i r)) + B.slope (read (name i r)) * t r.val
    rw [hread]; exact fit.incident r.val (sub r.property) i
  · intro r _
    change B.slope (read (name false r)) < B.slope (read (name true r))
    rw [hread, hread]; exact fit.sorted r.val (sub r.property)

variable [IsStrictOrderedRing K]

/-- A dense cusp board of arbitrary arity supported by the diagram cannot
have large `k` at fixed `δ` if the widths are small at scale `5*k`. There is
no smallness assumption at the original arity. -/
theorem Board.large_to_small (B : Board R K N) (D : FourDiagram W R) (tagH tagV : W → Fin N)
    (hH : B.H.UsesSlots D B.rows tagH) (hV : B.V.UsesSlots D B.rows tagV)
    {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ Fintype.card W) {δ : ℝ} (hδ : 0 < δ)
    (dense : δ ≤ density B.rows (Fintype.card W)) (small : (5 * (k : K))^2 * B.u * B.v < 1) :
    δ * (k : ℝ)^2 / 9 ≤ (rowBound (δ / 225) : ℝ) := by
  obtain ⟨b, s, sub, cover, size, mass, dens⟩ := D.exists_crop_at_density B.rows hk hkn hδ dense
  obtain ⟨H, fH, fitH, readH⟩ := restrict_bank B.horizontal hH sub cover
  obtain ⟨V, fV, fitV, readV⟩ := restrict_bank B.vertical hV sub cover
  -- Any equality of two new labels reads back to an equality of the old pair.
  have pair {X Y : s → Fin b.card} {x y : R → Fin N} {f g : Fin b.card → Fin N}
      (hx : ∀ r : s, f (X r) = x r.val) (hy : ∀ r : s, g (Y r) = y r.val)
      (inj : Set.InjOn (joint x y) B.rows) : Set.InjOn (joint X Y) (univ : Finset s) := by
    intro p _ q _ he
    apply Subtype.ext
    apply inj (sub p.property) (sub q.property)
    exact Prod.ext ((hx p).symm.trans ((congrArg f (congrArg Prod.fst he)).trans (hx q)))
      ((hy p).symm.trans ((congrArg g (congrArg Prod.snd he)).trans (hy q)))
  let C : Board s K b.card :=
    { rows := univ, x := B.x ∘ Subtype.val, y := B.y ∘ Subtype.val, H := H, V := V, u := B.u, v := B.v
      horizontal := fitH, vertical := fitV
      points := fun p _ q _ h => Subtype.ext (B.points (sub p.property) (sub q.property) h)
      injH := pair (readH false) (readH true) B.injH
      injV := pair (readV false) (readV true) B.injV
      cross := fun i j => pair (readH i) (readV j) (B.cross i j) }
  have sq : (b.card : K)^2 ≤ (5 * (k : K))^2 := by exact_mod_cast Nat.pow_le_pow_left size 2
  have small' : (b.card : K)^2 * C.u * C.v < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sq B.horizontal.nonneg)
      B.vertical.nonneg).trans_lt small
  have dense' : δ / 225 ≤ density C.rows b.card := by
    simpa only [C, density, card_univ, Fintype.card_coe] using dens
  have bound := C.card_le_of_density small' (by positivity : 0 < δ / 225) dense'
  exact mass.trans (Nat.cast_le.mpr (by simpa only [C, card_univ, Fintype.card_coe] using bound))

end
end E101.CuspSmall
