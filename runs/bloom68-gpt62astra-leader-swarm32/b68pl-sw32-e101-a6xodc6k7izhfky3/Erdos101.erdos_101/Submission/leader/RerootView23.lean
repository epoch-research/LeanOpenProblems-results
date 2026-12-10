import Submission.RerootGap30
import Submission.AtlasOccurrence23

/-! The same Euclidean window and the same four hot occurrences, seen by the
rerootable diagram and by the fixed-world chart. No selection of ray representatives
or change of radii is involved in this identification. -/
namespace Erdos101.RerootView23

open Filter Matrix IsDedekindDomain Seed.Ordinal AtlasOccurrence23
open FrequencyPrime23 WeightedGaugeBridge30
noncomputable section

/-- The nonnegative-radius guard in `mem_disk` is essential at negative radii.
The complex norm incorporates this guard, for every real radius. -/
theorem mem_disk_iff (r : ℝ) (z : RerootGap30.Site) :
    z ∈ RerootGap30.disk r ↔ ‖(⟨z.1, z.2⟩ : ℂ)‖ ≤ r := by
  simp only [RerootGap30.mem_disk, Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_mk, pow_two]

/-- An implementation with the same geometric membership test is the actual disk,
including on the boundary, at zero, and at negative radii. -/
theorem win_eq_disk_of_mem (win : ℝ → Finset RerootGap30.Site)
    (h : ∀ r z, z ∈ win r ↔ ‖(⟨z.1, z.2⟩ : ℂ)‖ ≤ r) : win = RerootGap30.disk :=
  funext fun r => Finset.ext fun z => (h r z).trans (mem_disk_iff r z).symm

variable {L E : Type*}

/-- The canonical fixed-world view for a web embedded at its lattice coordinates.
Its window is definitionally `RerootGap30.disk`, and its hot set is the range of `site`. -/
def diskView (W : Web L E) (site : E ↪ RerootGap30.Site)
    (hsite : ∀ e, W.pos e = (⟨(site e).1, (site e).2⟩ : ℂ)) : View W site where
  win := RerootGap30.disk
  inside e r := by rw [W.mem_inside, hsite, mem_disk_iff]
  hot := Set.range site
  active := rfl

variable {W : Web L E} {site : E ↪ RerootGap30.Site} (X : View W site)
variable (hwin : X.win = RerootGap30.disk)
variable {I K : Type*} [Field K] [Fintype I] [Nonempty I] [DecidableEq I]
variable (q : RerootGap30.Occ → I → K)
include hwin

/-- Identity-chart goodness at the default integer radii is exactly the occurrence
`Gap` on this view. Both totals count the four slots of a hot site with multiplicity;
neither side counts a cold slot. -/
theorem good_one_iff_gap {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) :
    RerootGap30.Good (RerootGap30.ofHot X.hot (fun z s => q (z, s))) v (1 : (Matrix I I K)ˣ) ↔
      Gap (fun n => (n : ℝ)^2) (fun n => incs slot (X.win n) X.occHot)
        (fun n u => incs slot (X.win n) (mask v q X.occHot u)) := by
  simp only [hwin, RerootGap30.Good, RerootGap30.hits, Units.val_one, Matrix.one_mulVec]
  rfl

/-- Apply this to `AtlasOccurrence23.View.connected_good W site row X q R ...`.
The world, hot set, chart, and primes are unchanged. -/
theorem cofinite_good_one (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (hg : ∀ᶠ p : HeightOneSpectrum R in cofinite,
      Gap (fun n => (n : ℝ)^2) (fun n => incs slot (X.win n) X.occHot)
        (fun n u => incs slot (X.win n) (mask (p.valuation K) q X.occHot u))) :
    ∀ᶠ p : HeightOneSpectrum R in cofinite,
      RerootGap30.Good (RerootGap30.ofHot X.hot (fun z s => q (z, s))) (p.valuation K) (1 : (Matrix I I K)ˣ) :=
  hg.mono fun p hp => (good_one_iff_gap X hwin q (p.valuation K)).2 hp

#print axioms mem_disk_iff
#print axioms win_eq_disk_of_mem
#print axioms diskView
#print axioms good_one_iff_gap
#print axioms cofinite_good_one

end
end Erdos101.RerootView23
