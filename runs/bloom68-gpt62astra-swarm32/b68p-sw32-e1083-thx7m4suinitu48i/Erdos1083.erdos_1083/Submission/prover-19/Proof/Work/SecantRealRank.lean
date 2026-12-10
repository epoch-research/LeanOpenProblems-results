import Submission.Proof.Work.RealCoordRank
import Submission.Proof.SecantBlocks
import Submission.Proof.SecantGenericSpan

/-! # Real ranks used by the secant argument

The real dimension is `RealRank.dim` (maximum size of a coordinate projection
with nonempty interior), not the dimension of a complexification.  All points
and hyperplanes in this file are in a single real chart.
-/

namespace Erdos1083.SecantRealData

open RealRank SecantField SecantBlocks SecantGenericPolar MvPolynomial

noncomputable section

variable {N K : Type*} [Field K] [Algebra K ℝ]



theorem cast_coordinateDim [Finite N] (x : N → ℝ) :
    (coordinateDim K x : Cardinal) = Algebra.trdeg K (PointField K x) :=
  Cardinal.cast_toNat_of_lt_aleph0 (trdeg_coordinateField_lt_aleph0 K x)





















theorem exists_countable_field (C : Set ℝ) (hC : C.Countable) :
    ∃ K : IntermediateField ℚ ℝ, Countable K ∧ C ⊆ K := by
  let x : C → ℝ := Subtype.val
  have : Countable C := hC
  exact ⟨coordinateField ℚ x, countable_pointField x,
    fun c hc => IntermediateField.subset_adjoin _ _ ⟨⟨c,hc⟩, rfl⟩⟩














variable [Fintype N]



def hyperplane (a : N → ℝ) : Set (N → ℝ) := {x | dotProduct a x = 0}



def LinearlyClean (Y : Set (N → ℝ)) (j : ℕ) : Prop :=
  ∀ a : N → ℝ, ¬ Y ⊆ hyperplane a → dim (Y ∩ hyperplane a) ≤ j - 1










theorem coordinateDim_le_dim {Y : Set (N → ℝ)} (hY : ProjectionDicts K Y) {z : N → ℝ}
    (hz : z ∈ Y) : coordinateDim K z ≤ dim Y := by
  exact_mod_cast (cast_coordinateDim (K := K) z).le.trans (rank_le_dim hY hz)


















end
end Erdos1083.SecantRealData
