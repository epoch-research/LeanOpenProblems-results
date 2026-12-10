import Submission.Proof.Work12.SiegelWalfisz
import Submission.Proof.BVSWAdapter30
import Submission.Proof.BVPrimeIoc30
import Submission.Proof.BVPhysical30

/-! # Unconditional interval estimates in reduced residue classes -/

namespace BVComplete30
open Finset Filter
open scoped BigOperators

/-- The maximal Siegel–Walfisz theorem supplies both small-conductor prefix bounds. -/
theorem smallPrefixes : BVProgressions30.SmallPrefixes :=
  BVSWAdapter30.smallPrefixes_of_maxSW SW12.smallPrefixes

/-- Prime-log interval errors at the inclusive level `(v * D)^13 ≤ Y`. -/
theorem eventual_bvt_thetaIoc (A : ℕ) : ∀ᶠ Y : ℕ in atTop,
    ∀ v D : ℕ, 1 ≤ v * D → (v * D)^13 ≤ Y → ∀ a : (d : ℕ) → (ZMod (v * d))ˣ,
      ∀ u t : ℕ → ℕ, (∀ d, u d ≤ t d) → (∀ d, t d ≤ Y) →
        (∑ d ∈ Icc 1 D, |BVInd30.APthetaIoc (v * d) (a d) (u d) (t d) -
          ((t d : ℝ) - u d) / (v * d).totient|) ≤ 2 * ((Y : ℝ) / BVMeanWrapper30.logWeight Y ^ A) :=
  BVProgressionsIoc30.eventual_bvt_thetaIoc smallPrefixes A

/-- Prime-log interval errors on the physical scale `X`, uniformly in both endpoints. -/
theorem eventual_thetaIoc (A B J : ℕ) {α : ℝ} (hα : α < 1 / 13) :
    ∀ᶠ X : ℕ in atTop, ∀ v D : ℕ, 0 < v → (v : ℝ) ≤ Real.log X ^ B →
      0 < D → (D : ℝ) ≤ (X : ℝ) ^ α → ∀ a : (d : ℕ) → (ZMod (v * d))ˣ,
      ∀ lo hi : ℕ → ℕ, (∀ d, lo d ≤ hi d) → (∀ d, (hi d : ℝ) ≤ (X : ℝ) * Real.log X ^ J) →
        (∑ d ∈ Icc 1 D, |BVInd30.APthetaIoc (v * d) (a d) (lo d) (hi d) -
          ((hi d : ℝ) - lo d) / (v * d).totient|) ≤ (X : ℝ) / Real.log X ^ A :=
  BVPhysical30.eventual_thetaIoc smallPrefixes A B J hα

/-- Unweighted prime counts on the same intervals, centered at the discrete logarithmic integral. -/
theorem eventual_piIoc (A B J : ℕ) {α : ℝ} (hα : α < 1 / 13) :
    ∀ᶠ X : ℕ in atTop, ∀ v D : ℕ, 0 < v → (v : ℝ) ≤ Real.log X ^ B →
      0 < D → (D : ℝ) ≤ (X : ℝ) ^ α → ∀ a : (d : ℕ) → (ZMod (v * d))ˣ,
      ∀ lo hi : ℕ → ℕ, (∀ d, lo d ≤ hi d) → (∀ d, (hi d : ℝ) ≤ (X : ℝ) * Real.log X ^ J) →
        (∑ d ∈ Icc 1 D, |(BVPrimeIoc30.piIoc (v * d) (a d) (lo d) (hi d) : ℝ) -
          BVPrimeIoc30.liIoc (lo d) (hi d) / (v * d).totient|) ≤ (X : ℝ) / Real.log X ^ A :=
  BVPrimeIoc30.eventual_piIoc smallPrefixes A B J hα

end BVComplete30
