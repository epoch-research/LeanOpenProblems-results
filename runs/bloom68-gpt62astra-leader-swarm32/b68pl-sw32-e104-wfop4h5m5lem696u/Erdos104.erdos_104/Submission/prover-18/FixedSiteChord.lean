import Submission.FixedSpokes
import Submission.ChordSpokes

/-! # Site chords of normalized spokes

A normalized mark with coincident majority abscissas supplies its actual chord
coefficient. The residue fields built from `v.integer` and `v.valuationSubring`
are definitionally equal; only the total residue on `F` needs `red_lift`.
-/

namespace Erdos104
variable {F Γ V E : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- Markwise geometric input for `SiteChord.cut`. The site map need not be
injective, and the chord equation holds even for coincident endpoints. -/
theorem SiteChord.chords_of_same_profile (v : Valuation F Γ) (M : Finset E) (a b c : E → V)
    (site : V → F × F) (q : E → F × F) (ζ : FixedSpokes.Residue v)
    (hn : ∀ e ∈ M, FixedSpokes.Normalized v (site (a e)) (site (b e)) (site (c e)) (q e))
    (hc : ∀ e ∈ M, v (site (c e)).1 ≤ 1)
    (hbζ : ∀ e ∈ M, FixedSpokes.red v (site (b e)).1 = ζ)
    (hcζ : ∀ e ∈ M, FixedSpokes.red v (site (c e)).1 = ζ) :
    SiteChord.Chords v M b c (fun e ↦ SiteChord.direction ζ (FixedSpokes.red v (site (a e)).1))
      (fun j ↦ (site j).1) (fun j ↦ (site j).2) := by
  intro e he
  obtain ⟨g, eq, hunit, hred⟩ :=
    (hn e he).same_profile v (hc e he) ((hbζ e he).trans (hcζ e he).symm)
  let s : v.integer := ⟨g, hunit.le⟩
  refine ⟨s, ?_, eq⟩
  change IsLocalRing.residue v.integer s = SiteChord.direction ζ (FixedSpokes.red v (site (a e)).1)
  rw [← FixedSpokes.red_lift v s]
  change FixedSpokes.red v g = _
  simpa only [hbζ e he, SiteChord.direction, inv_pow] using hred

/-- Fixing the minority level and the whole middle-site residue point fixes
the actual center residue point. No condition on the last site is needed. -/
theorem FixedSpokes.Valid.center_of_middle_point {v : Valuation F Γ} {a b c q : F × F}
    (h : FixedSpokes.Valid v a b c q) {α ζ η : FixedSpokes.Residue v}
    (ha : FixedSpokes.red v a.1 = α) (hb : FixedSpokes.point v b = (ζ,η)) :
    FixedSpokes.point v q = (α, η - (ζ-α)⁻¹) := by
  apply Prod.ext
  · exact h.testLevel.trans ha
  · change FixedSpokes.red v q.2 = η - (ζ-α)⁻¹
    simpa only [hb, ha, FixedSpokes.score] using h.middleScore.symm

end Erdos104
