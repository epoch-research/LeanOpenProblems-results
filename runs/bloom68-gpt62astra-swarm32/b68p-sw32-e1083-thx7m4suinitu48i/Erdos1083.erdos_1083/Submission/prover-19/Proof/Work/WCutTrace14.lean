import Submission.Proof.Work.WitnessCut14
import Submission.Proof.Work3.WallCodes
import Submission.Proof.Work.ComponentBound

/-!
# From component traces on wall-dependent samples to a witness cut

`exists_tracePower` supplies the uniform crossing input to `cut_at` from an actual
`Trace.WallDep` certificate. It uses the dimension-sensitive component theorem and
the proved ambient bound. Points on any factor's zero set realize no **strict**
sign code: filter the sample before counting components. Neither distinct witness
locations nor nonvanishing on the whole unfiltered sample is required.
-/

namespace Erdos1083.WitnessCut14

open HamCut.Partition MvPolynomial Finset

noncomputable section

variable {z t j D : ℕ}

open Classical in
/-- The exact strict codes seen by `cut_at`, even for zero factors and empty lists. -/
theorem codes_eq_image_strict (P : Finset (Point z)) (F : Fin t → Poly z) :
    codes P F = (P.filter fun x ↦ eval x (∏ i, F i) ≠ 0).image (TraceCells.code F) := by
  ext s
  simp only [codes, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨x, hx, hs⟩
    obtain ⟨hn, he⟩ := (TraceCells.inSignCell_iff F s x).mp hs
    exact ⟨x, ⟨hx, hn⟩, he.symm⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨x, hx, (TraceCells.inSignCell_iff ..).mpr ⟨hn, rfl⟩⟩

open Classical in
/-- Strict codes are bounded by components *visited by the sample*. This uses the
constant sign of every factor on each connected component of the nonzero set. -/
theorem card_codes_le_component_image (P : Finset (Point z)) (F : Fin t → Poly z) :
    (codes P F).card ≤ ((P.filter fun x ↦ eval x (∏ i, F i) ≠ 0).image
      (connectedComponentIn {x | eval x (∏ i, F i) ≠ 0})).card := by
  rw [codes_eq_image_strict]
  exact TraceCells.card_codes_le_regions F _ (fun _ hx ↦ (mem_filter.mp hx).2)

/-- Restriction of the *same* common polynomial for each coordinate embedding. -/
theorem wallDep_subset {P Q : Finset (Point z)} (h : Trace.WallDep P j D) (hs : Q ⊆ P) :
    Trace.WallDep Q j D := by
  intro f
  obtain ⟨p, hp, hd, hz⟩ := h f
  exact ⟨p, hp, hd, fun x hx ↦ hz x (hs hx)⟩

/-- One constant before the sample, the partition factors and their degree. The
ambient component estimate is provided by `Work.ComponentBound`, not a callback. -/
theorem exists_tracePower (z j D : ℕ) :
    ∃ C : ℕ, ∀ P : Finset (Point z), Trace.WallDep P j D → TracePower P j C := by
  classical
  obtain ⟨C, hC⟩ := Trace.wall_component_image z j D
    (fun l _ ↦ Partition.card_nonzeroComponent_representatives (d := l))
  refine ⟨C, fun P hp t F ↦ (card_codes_le_component_image P F).trans ?_⟩
  exact hC _ (∏ i, F i) (wallDep_subset hp (filter_subset ..)) (fun _ hx ↦ (mem_filter.mp hx).2)

end
end Erdos1083.WitnessCut14
