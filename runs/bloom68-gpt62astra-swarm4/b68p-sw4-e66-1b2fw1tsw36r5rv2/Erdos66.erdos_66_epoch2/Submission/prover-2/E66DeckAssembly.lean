import Submission.E66Assemble
import Submission.E66ProfileBridge
import Submission.E66DeckFit

/-! The profile-count field before eligibility pruning, with the same clipped physical plan. -/
set_option autoImplicit false
noncomputable section
namespace E66DeckAssembly
open E66Cohort E66Layout E66ProfilePhysical E66NearKey E66Certificate Finset Filter
open scoped Classical

/-- This is the `hprof` binder of `E66Assemble.settle` for the installed policy. -/
theorem profile (F : Factory ({} : Requests)) (z : Policy)
    (mon : ℕ → Finset Link) (span : ℕ → ℕ)
    (hm : ∀ t, (mon t).card ≤ 32) (hs : ∀ t, span t ≤ 128*F.width (F.schedule.roundOf t)) :
    let P := F.physical (installed F z mon span)
    ∀ x : P.Master, ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (E66Assemble.ProfileCount P (Smooth P) x k : ℝ) ≤ Real.exp (δ*k) := by
  let P := F.physical (installed F z mon span)
  dsimp only
  intro x δ hδ
  filter_upwards [E66DeckFit.numeric_profile F z mon span hm hs δ hδ] with k hk
  apply le_trans _ (hk (P.shift x))
  apply Nat.cast_le.mpr
  change ((band k).image _).card ≤ ((band k).image _).card
  apply le_of_eq; apply congrArg Finset.card; apply image_congr
  intro n hn
  apply congrArg (Finset.image ((P.host (P.shift x)).edge n))
  ext a
  simp only [E66Assemble.realised,E66Assemble.mainSites,E66Assemble.H,E66Assemble.near,
    Bridge.near_eq, band_log hn, mem_filter,mem_inter,Bridge.smooth_iff]
  tauto
end E66DeckAssembly
