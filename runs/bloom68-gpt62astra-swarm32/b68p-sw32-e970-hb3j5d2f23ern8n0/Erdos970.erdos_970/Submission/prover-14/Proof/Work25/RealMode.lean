import Submission.Proof.Work25.PoissonCRT
import Submission.Proof.RealRoundOne

/-! # Real oscillation in an aligned dyadic Fourier mode -/

namespace Erdos970.Work25

open AbelOne CRTPhase2 Finset
open scoped SchwartzMap

/-- Pool the signed real phase over the residue classes at the reduced conductor,
then apply partial summation only to the Schwartz amplitude. -/
theorem pqMode_oscillation {s t : Finset ℕ} {v d P Q : ℕ} [NeZero v] [NeZero d] {a u h : ℤ}
    (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ Ico P (2 * P)) (ht : t ⊆ Ico Q (2 * Q))
    (ha : PairAligned s t v d a u) (ψ : 𝓢(ℝ, ℂ)) (hh : h ≠ 0) (X : ℝ) :
    let m := CRTPhase2.conductor (v * d) (h * delta v a u)
    let f := (h : ℝ) * u / ((v : ℝ) * d * P * Q)
    (hf : 1 ≤ |f|) → (hSP : |f| ^ 2 ≤ (P : ℝ) / m) → (hSQ : |f| ^ 2 ≤ (Q : ℝ) / m) →
      BilinearBound s t (pqMode ψ X d a h)
        ((243 * (P : ℝ) * Q / Real.sqrt |f|) * ((5 / 2) * amplitudeConstant ψ / |(h : ℝ)|)) := by
  intro m f hf hSP hSQ
  have hP' : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hs' : s ⊆ dyadic (P : ℝ) := dyadic_natCast P ▸ hs.trans Ico_subset_Icc_self
  have ht' : t ⊆ dyadic (Q : ℝ) := dyadic_natCast Q ▸ ht.trans Ico_subset_Icc_self
  refine pqMode_of_oscillation hP' hQ' hs' ht' ha ?_ ψ hh X
  let W (x y : ZMod m) : ℂ :=
    ZMod.stdAddChar ((reducedNum (v * d) (h * delta v a u) : ZMod m) * x⁻¹ * y⁻¹)
  have hW (x y : ZMod m) : ‖W x y‖ ≤ 1 := (Circle.norm_coe _).le
  have hr (p q : ℕ) : f * ((P : ℝ) / p) * ((Q : ℝ) / q) =
      (h : ℝ) * u / ((v : ℝ) * d * p * q) := by
    rw [mul_assoc]
    exact scale_mul_ratios hP'.ne' hQ'.ne' _ _ _ _
  simpa only [hr, RealRoundOne.e, W, zKernel, rKernel] using
    RealRoundOne.pooled_real_sqrt hf hSP hSQ hs' ht' W hW

end Erdos970.Work25
