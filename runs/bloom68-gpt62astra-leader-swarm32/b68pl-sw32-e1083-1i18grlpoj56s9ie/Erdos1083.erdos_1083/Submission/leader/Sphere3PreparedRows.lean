import Submission.Spherical3Retained
import Submission.Sphere3RowSupply

/-! # Spherical three-space: one retained cloud, frame and tested graph -/

namespace Erdos1083.Sphere3RowSupply
open Filter SphericalCoordinates Spherical3Retained PhysicalRadialRows

/-- Start with the original unit cloud and palette gap. Keep all the pruning margins
on the same `Q` on which the row graph is tested, and keep its mass on the original scale. -/
theorem prepared_tested_of_good (pins : GoodPinSupply) {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset (E 4), P.card = n → UnitCloud P →
      (distinctDistances P : ℝ) < (n : ℝ)^((2:ℝ)/3 - δ) →
      ∃ (Q : Finset (E 4)) (R : Frame 3) (S : Finset (E 4 × E 4)),
        Prepared P Q R ∧
        (distinctDistances Q : ℝ) < (Q.card : ℝ)^((2:ℝ)/3 - min (δ/2) (1/3)) ∧
        (distinctDistances Q + 1)^3 ≤ Q.card^2 ∧ 256 * (distinctDistances Q + 1) ≤ Q.card ∧
        (distinctDistances Q : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) ∧
        Tested Q S radial ⌈(n : ℝ)^(2/3 + ξ)⌉₊ ∧ n^2 ≤ 64 * S.card := by
  filter_upwards [eventually_prepared hδ, tested_of_good pins hξ, eventually_ge_atTop 1]
    with n hprep rows hn P hcard hunit hgap
  obtain ⟨Q,R,hQ,hgapQ,hcube,h256⟩ := hprep P hcard hunit hgap
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (distinctDistances Q : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) :=
    (Nat.cast_le.mpr hQ.palette).trans (hgap.le.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)))
  have hq : Q.card ≤ n := hcard ▸ Finset.card_le_card hQ.subset
  have hsize : n ≤ 4 * Q.card := hcard ▸ hQ.size
  obtain ⟨S,hS⟩ := rows Q R hQ.unit hQ.noAntipodes hQ.good hQ.injOn hq hsize hs h256
  refine ⟨Q,R,S,hQ,hgapQ,hcube,h256,hs,hS,?_⟩
  calc n^2 ≤ (4 * Q.card)^2 := Nat.pow_le_pow_left hsize 2
       _ = 16 * Q.card^2 := by ring
       _ ≤ 16 * (4 * S.card) := Nat.mul_le_mul_left _ hS.dense
       _ = 64 * S.card := by ring

end Erdos1083.Sphere3RowSupply
