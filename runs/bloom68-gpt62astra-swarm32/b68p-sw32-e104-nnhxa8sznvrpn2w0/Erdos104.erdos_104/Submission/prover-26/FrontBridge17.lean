import Submission.FiniteArray104
import Submission.RankLimit17

/-!
# From three-rich unit-circle counts to a stationary rank law

The numerical hypothesis is written using the supremum of the counts attained by actual
finite point sets. The finite charts use three points on each retained circle and keep the
same marked triples while enforcing each finite family of squared-chord tests eventually.
-/

namespace Erdos104.FiniteInput

open Stationary

/-- Place the ordinary rank cells on the torus, keeping the same centers, labels and step. -/
noncomputable def Array.toStationary {m : ℕ} [NeZero m] (A : Array m) : Stationary.FiniteArray m :=
  FiniteArray.ofRank (RankedSites.onEuclideanFinset A.sites A.center A.label A.step A.label_step)

@[simp] theorem Array.toStationary_occupied_card {m : ℕ} [NeZero m] (A : Array m) :
    A.toStationary.occupied.card = A.sites.card := by
  simp [Array.toStationary]

/-- Transfer the finite chart's geometry, short returns and ordinary Manhattan cost together. -/
theorem Array.toStationary_certified {m : ℕ} [NeZero m] (A : Array m) {F : Finset (Polynomial ℚ)}
    (h : A.Avoids F) : A.toStationary.Certified F 1 12 :=
  RankedSites.certified_onEuclideanFinset A.sites A.center A.label A.step A.label_step
    A.center.injective A.distinct A.unit h A.short_cycles A.cost

end Erdos104.FiniteInput

namespace Erdos104.Stationary

open EuclideanGeometry Filter MeasureTheory
open scoped EuclideanGeometry

/-- Failure of the quadratic little-o bound on the maximum three-rich unit-circle count
produces a stationary law of positive marked density and expected jump cost at most `12`. -/
theorem exists_rankLaw_of_not_littleO
    (h : ¬ (fun n : ℕ => ((sSup {k : ℕ | ∃ P : Finset ℝ², P.card = n ∧
      Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} = k} : ℕ) : ℝ))
        =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∃ (d : ℕ) (μ : ProbabilityMeasure Code), RankLaw μ d 12 := by
  obtain ⟨d, _, m, A, hm, hden, hav⟩ := FiniteInput.array_sequence_of_not_littleO h
  let : ∀ n, NeZero (m n) := fun n => ⟨((Nat.zero_le n).trans_lt (hm n)).ne'⟩
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => (hm n).le) tendsto_id
  refine ⟨d, exists_rankLaw (C := 1) (fun n => (A n).toStationary) hm' ?_ ?_⟩
  · exact .of_forall fun n => by simpa only [FiniteInput.Array.toStationary_occupied_card] using hden n
  · exact fun F => (hav F).mono fun n hn => (A n).toStationary_certified hn

end Erdos104.Stationary
