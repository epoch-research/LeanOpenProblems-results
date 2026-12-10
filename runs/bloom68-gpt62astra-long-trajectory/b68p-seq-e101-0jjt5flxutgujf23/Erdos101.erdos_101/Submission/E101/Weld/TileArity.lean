import Submission.E101.Weld.TileEndpoint

/-! # Physical sizes handed to the arithmetic client

Full retained sites use one central whole-wire strip; do not sum the good
tiles' list arities. A separate large-strip bound thus gives linear arity.
Compare with the quadratic row count in `finite_weld`. -/
namespace E101.Weld
open Finset
open scoped Classical
noncomputable section
namespace Patch
variable {W P : Type*} (D : Patch W P)

def used (S : Finset P) := S.biUnion fun p => univ.image (D.slot p)

theorem used_subset_strip {Z : Finset Tile} {o : Tile} {R s : ℕ} (hs : 0 < s) (sub : Z ⊆ square o R) :
    D.used (Z.biUnion (D.rows s)) ⊆ D.wires (2*(2*(R:ℝ)+1)) s o := by
  intro i hi; obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  obtain ⟨u,hu,hp⟩ := mem_biUnion.mp hp
  obtain ⟨h,e⟩ := mem_filter.mp hp
  have bound := D.offset_bound hs (z := o) (n := R) ((e.symm ▸ sub hu) : addr s (D.pos p) ∈ square o R) (D.live p h j) (D.onWire p h j)
  exact mem_filter.mpr ⟨D.live p h j,by simpa [side,mul_assoc] using bound⟩

/-- Contains exactly the later client's O(L)-arity input, independently of
local list count bounds on constitutive tiles. -/
theorem used_le_of_strip {Z : Finset Tile} {o : Tile} {R s : ℕ} (hs : 0 < s) (sub : Z ⊆ square o R)
    {B : ℝ} (strip : ((D.wires (2*(2*(R:ℝ)+1)) s o).card : ℝ) ≤ B*side s R) :
    ((D.used (Z.biUnion (D.rows s))).card : ℝ) ≤ B*side s R :=
  (Nat.cast_le.mpr (card_le_card (D.used_subset_strip hs sub))).trans strip

end Patch
end
end E101.Weld
