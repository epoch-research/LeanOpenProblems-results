import Submission.E66DeckAssembly
import Submission.E66PaidMediumNative

/-! The deterministic near masks and the four corresponding inputs to `E66Assemble.settle`.
The masks are chosen before the shift; only `realised` intersects them with the host pool. -/
set_option autoImplicit false
noncomputable section
namespace E66NearClipAssembly
open E66Layout E66Cohort E66NearKey E66Assemble E66Certificate E66RowTags Filter
open E66ProfilePhysical.Predicate (smooth collision)
open E66ProfilePhysical.Bridge (smooth_iff)

section Masks
variable (P : SitePlan) (n : ℕ)

theorem near_eq_trim : near P n = E66NearGlue.trim P n n.log2 := rfl

theorem mainSites_eq : mainSites P (Smooth P) n = mainClip P n (near P n) := rfl

theorem badSites_eq : badSites P (Smooth P) n = badClip P n (near P n) := rfl

theorem profile_mainSites_eq :
    mainSites P (smooth P (collision P)) n = mainClip P n (near P n) := by
  ext a; simp only [mainSites, Finset.mem_filter, mem_mainClip, smooth_iff]

theorem profile_badSites_eq :
    badSites P (smooth P (collision P)) n = badClip P n (near P n) := by
  ext a; simp only [badSites, Finset.mem_filter, mem_badClip, smooth_iff]

theorem eligible_iff : Eligible P (Smooth P) n ↔ ∀ x : P.Master,
    ((mainClip P n (near P n) ∩ (H P x).pool n : Finset ℕ) : Set ℕ).PairwiseDisjoint
      ((H P x).support n) := Iff.rfl

/-- Transport the original physical degree bound without enlarging the bad window. -/
theorem degree_of_geometry {D : ℕ → ℕ}
    (geom : ∀ x : P.Master, ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k, ∃ T d,
      DegreeGeometry P n (realised P (near P) x n) T d ∧ 4 * T.card * 32^d ≤ D k) :
    ∀ x : P.Master, ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k, ∀ a ∈ realised P (badSites P (Smooth P)) x n,
      overlap (H P x) n (realised P (badSites P (Smooth P)) x n) a ≤ D k :=
  fun x ↦ bounded_bad_degree (P := P) (τ := P.shift x) (S := near P) (geom x)
end Masks

/-- `near_fields` persistence and factory tag/guard divisibility on both represented eras. -/
theorem frames (F : Factory {}) (mon : ℕ → Finset Link) (span : ℕ → ℕ) :
    let P := E66NearGlue.priced F mon span
    ∀ᶠ k : ℕ in atTop, ∀ x y, inBand k x → inBand k y →
      E66NativeInput.Covered P (P.era x) (P.era y) ∧ Frame P (P.era x) (P.era y) :=
  E66NearReal.near_frames F mon span (E66NearGlue.priced F mon span).chance

/-- `hprof` on the same installed plan as the matching and both defect bounds. -/
theorem profile (F : Factory {}) : let P := E66PaidMedium.plan F
    ∀ x : P.Master, ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (ProfileCount P (Smooth P) x k : ℝ) ≤ Real.exp (δ*k) :=
  E66DeckAssembly.profile F (E66PaidMedium.installedPolicy F) (E66PaidMedium.monitors F)
    (E66RowLocal.Policy.span F.schedule)
    (fun t ↦ (E66Incidence.card_firstLinks (F.schedule.layout_regular t) 32).le.trans (min_le_left ..))
    (fun _ ↦ le_rfl)

section Tuned
variable (inner : ℕ → ℕ) (outer : Charge {})
local notation "F" => tuned inner outer
local notation "P" => E66PaidMedium.plan F

theorem eligible : ∀ᶠ n : ℕ in atTop, Eligible P (Smooth P) n :=
  E66NearGlue.eligible inner outer (E66PaidMedium.monitors F) (E66RowLocal.Policy.span (F).schedule)

theorem degree : ∀ x : (P).Master, ∀ᶠ k : ℕ in atTop, ∀ n ∈ band k,
    ∀ a ∈ realised P (badSites P (Smooth P)) x n,
      overlap (H P x) n (realised P (badSites P (Smooth P)) x n) a ≤ E66NearReal.D₀ F k :=
  E66NearGlue.degree inner outer (E66PaidMedium.monitors F) (E66RowLocal.Policy.span (F).schedule)

theorem tinyMean : TinyMean P (Smooth P) (E66NearReal.D₀ F) :=
  E66NearGlue.tinyMean inner outer (E66PaidMedium.monitors F) (E66RowLocal.Policy.span (F).schedule)
end Tuned
end E66NearClipAssembly
