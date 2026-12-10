import Submission.R970.FundamentalUnitsEuler
import Submission.R970.Fundamental10

/-!
# The finite product law on hit masks

The symbolic evaluation at `model den` is exactly the expectation of the
same site polynomial under independent hits at rates `1 / den p`.
-/
namespace Erdos970.FundamentalUnits
open Finset
open Fundamental (sgn eval allHit misses)
noncomputable section

/-- Product-law mass on a mask `H ⊆ P`. -/
def maskMass (den : ℕ → ℕ) (P H : Finset ℕ) : ℝ :=
  (∏ p ∈ H, g den p) * ∏ p ∈ P \ H, (1 - g den p)

def mean (den : ℕ → ℕ) (P : Finset ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ H ∈ P.powerset, maskMass den P H * F H

lemma maskMass_nonneg {P : Finset ℕ} {den : ℕ → ℕ} (hd : ∀ p ∈ P, 1 < den p)
    (H : Finset ℕ) : 0 ≤ maskMass den P H := by
  apply mul_nonneg (prod_nonneg (fun p _ => by unfold g EulerBridge.recip; positivity))
  exact prod_nonneg (fun p hp => (one_sub_recip_pos_of_gt (hd p (mem_sdiff.mp hp).1)).le)

/-- Force just one set of coordinates: its product-law probability is the
product of the local hit probabilities, regardless of repeated denominators. -/
theorem mean_allHit (den : ℕ → ℕ) (P : Finset ℕ) (d : ℕ) (hd : d.primeFactors ⊆ P) :
    mean den P (fun H => allHit H d) = model den d := by
  let D := d.primeFactors
  let m (p : ℕ) : ℝ := if p ∈ D then 0 else 1 - g den p
  have hterm (H : Finset ℕ) : maskMass den P H * allHit H d =
      (∏ p ∈ H, g den p) * ∏ p ∈ P \ H, m p := by
    by_cases h : D ⊆ H
    · rw [show allHit H d = 1 from if_pos h, mul_one, maskMass]
      apply congrArg (_ * ·); apply prod_congr rfl; intro p hp
      exact (if_neg (fun hp' => (mem_sdiff.mp hp).2 (h hp'))).symm
    · obtain ⟨p, hp, hp'⟩ := not_subset.mp h
      have hz : ∏ q ∈ P \ H, m q = 0 := prod_eq_zero (mem_sdiff.mpr ⟨hd hp,hp'⟩) (if_pos hp)
      rw [show allHit H d = 0 from if_neg h, hz, mul_zero, mul_zero]
  calc mean den P (fun H => allHit H d) =
      ∑ H ∈ P.powerset, (∏ p ∈ H, g den p) * ∏ p ∈ P \ H, m p := sum_congr rfl (fun H _ => hterm H)
    _ = ∏ p ∈ P, (g den p + m p) := (prod_add _ _ _).symm
    _ = ∏ p ∈ P, (if p ∈ D then g den p else 1) := by
      apply prod_congr rfl; intro p _; by_cases hp : p ∈ D <;> simp [m,hp]
    _ = model den d := by rw [prod_ite_mem, inter_eq_right.mpr hd]; rfl

theorem maskMass_sum (den : ℕ → ℕ) (P : Finset ℕ) : ∑ H ∈ P.powerset, maskMass den P H = 1 := by
  simpa [mean, allHit] using mean_allHit den P 1 (by simp)

theorem mean_misses (den : ℕ → ℕ) (P : Finset ℕ) : mean den P (misses P) = euler den P := by
  unfold mean; rw [sum_eq_single ∅]
  · simp [maskMass, misses, euler]
  · intro H hH hne
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hne
    have hh : ¬Disjoint P H := fun h => disjoint_left.mp h (mem_powerset.mp hH hp) hp
    simp [misses, hh]
  · simp

/-- The expectation of the actual signed site polynomial. -/
theorem mean_eval (den : ℕ → ℕ) (P S : Finset ℕ) (hs : ∀ d ∈ S, d.primeFactors ⊆ P) :
    mean den P (fun H => eval S (allHit H)) = eval S (model den) := by
  simp only [mean, eval, mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro d hd
  calc ∑ H ∈ P.powerset, maskMass den P H * (sgn d * allHit H d) =
       sgn d * mean den P (fun H => allHit H d) := by
         unfold mean; rw [mul_sum]; apply sum_congr rfl; intro H _; ring
    _ = _ := by rw [mean_allHit den P d (hs d hd)]

end
end Erdos970.FundamentalUnits
