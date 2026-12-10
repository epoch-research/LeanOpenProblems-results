import Submission.E66ProfilePolicy
import Submission.E66NearCuts
import Submission.E66NearClass

/-! Production receiver using the literal f101/f118 names. No assumptions
identifying host outputs, reconstructed carries, or pre-gate tests. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical.Bridge
open E66Cohort E66Layout E66Certificate E66NearRow Filter Finset
open scoped Classical E66NearRow

/-- f101 and the deterministic producer take the same first-site cut, even
in the initial era. -/
theorem near_eq (P : SitePlan) (n k : ℕ) : E66ProfilePhysical.near P n k=E66Near.leftnear P n k E66Near.nearStart := rfl

theorem protect_eq (P : SitePlan) (s : ℕ) : Predicate.protect P s=E66NearKey.protect P s := by
  ext e; simp [Predicate.protect,E66NearKey.Raw,Predicate.covered,E66NearMeta.CoveredBy]

theorem smooth_iff (P : SitePlan) (n a : ℕ) : Predicate.smooth P (Predicate.collision P) n a ↔ E66NearKey.Smooth P n a := by
  simp only [Predicate.smooth,Predicate.side,protect_eq,E66NearKey.Smooth,E66NearKey.Side]; rfl

theorem physical_good (P : SitePlan) (τ : Shift) (n k : ℕ) : good P τ (Predicate.collision P) k n=
    (E66NearKey.mainClip P n (E66Near.leftnear P n k E66Near.nearStart)) ∩ (P.host τ).pool n := by
  ext a; simp only [E66NearKey.mainClip,good,near_eq,mem_inter,mem_filter,smooth_iff]; tauto

theorem physical_bad (P : SitePlan) (n k : ℕ) : outside P (Predicate.collision P) k n=E66NearKey.badClip P n (E66Near.leftnear P n k E66Near.nearStart) := by
  ext a; simp only [outside,E66NearKey.badClip,near_eq,mem_filter,smooth_iff]

variable {req : Requests} (F : Factory req) (z : Policy)

theorem bounds : ∀ᶠ k : ℕ in atTop, ∀ τ : Shift, let P := F.physical z
    ((band k).image (fun n => (((E66Near.leftnear P n k E66Near.nearStart ∩ (P.host τ).pool n).filter (E66NearKey.Smooth P n)).image ((P.host τ).edge n)))).card ≤ budget F z k := by
  filter_upwards [physical_bound F z] with k h τ
  have eq (n : ℕ) : let P := F.physical z
      (near P n k ∩ (P.host τ).pool n).filter (Predicate.smooth P (Predicate.collision P) n) =
      (E66Near.leftnear P n k E66Near.nearStart ∩ (P.host τ).pool n).filter (E66NearKey.Smooth P n) := by
    dsimp only; ext a; simp only [near_eq,mem_filter,smooth_iff]
  simpa only [eq] using h τ

theorem decode_clip (τ : Shift) {n k : ℕ} (hk : Ready F z k) (hn : n∈band k) :
    let P := F.physical z; let S := E66Near.leftnear P n k E66Near.nearStart
    (((S \ E66NearKey.badClip P n S) ∩ (P.host τ).pool n).image ((P.host τ).edge n)) =
      (pairs P k).biUnion (fun st => decode F z τ (Predicate.collision P) k st.1 st.2 ((chart F z st.1 st.2).encode F z (Predicate.collision P) (2^(k+1)) n)) := by
  dsimp only; rw [←physical_bad,←near_eq]; exact literal_decode F z τ (Predicate.collision (F.physical z)) hk hn

theorem for_parts (τ : Shift) (B : Parts ((F.physical z).host τ))
    (h : ∀ᶠ n : ℕ in atTop, let P := F.physical z; let S := E66Near.leftnear P n n.log2 E66Near.nearStart
      B.good n=E66NearKey.mainClip P n S ∩ (P.host τ).pool n)
    (fit : ∀ δ > (0:ℝ), ∀ᶠ k : ℕ in atTop, (budget F z k : ℝ) ≤ Real.exp (δ*k)) :
    ∀ δ > (0:ℝ), ∀ᶠ k : ℕ in atTop, ((profiles ((F.physical z).host τ) B k).card : ℝ) ≤ Real.exp (δ*k) := by
  apply compressed F z τ B _ fit
  filter_upwards [h] with n hn
  exact hn.trans ((physical_good ..).symm.trans (good_eq_sdiff ..))
end E66ProfilePhysical.Bridge
