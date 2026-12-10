import Submission.E101.Weld.TileWeld
import Submission.E101.Weld.TileMoment

/-! # Rates for the stationary producer

All requested tolerances precede the side and the catalogue. `rare_unpaid`
turns first moments on the enlarged crop into a radius-independent bound
on the probability that the deterministic endpoint cannot be used. -/
namespace E101.Weld
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Patch

theorem slack_of_rates {s r N e d : ℕ} {a B ε η : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hη : η ≤ 1) (rows : a*(s:ℝ)^2 ≤ r) (size : (N:ℝ) ≤ B*s) (few : (e:ℝ) ≤ ε*s)
    (gap : (areaFactor d:ℝ)*(B*ε+η) < a^2*((1-η)/64)) : Slack s r N e d η := by
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hB : 0 ≤ B*s := (Nat.cast_nonneg _).trans size
  have ec := mul_le_mul size few (Nat.cast_nonneg _) hB
  have rc := mul_self_le_mul_self (mul_nonneg ha (sq_nonneg (s:ℝ))) rows
  unfold Slack
  calc _ ≤ (s:ℝ)^4*((areaFactor d:ℝ)*(B*ε+η)) := by
          linarith only [mul_le_mul_of_nonneg_left ec (mul_nonneg (sq_nonneg (s:ℝ)) (Nat.cast_nonneg (areaFactor d)))]
       _ < (s:ℝ)^4*(a^2*((1-η)/64)) := mul_lt_mul_of_pos_left gap (pow_pos hp 4)
       _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right rc (by linarith : 0 ≤ (1-η)/64)]

/-- A simultaneous choice of positive slice and bad-bill tolerances. Rates
`a,B` and geometry precede this choice; no catalogue or `S` occurs in it. -/
theorem exists_slack_rates {a B : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ ε > (0:ℝ), ∃ η > (0:ℝ), η ≤ 1/32 ∧ (areaFactor d:ℝ)*(B*ε+η) < a^2*((1-η)/64) := by
  obtain ⟨u,hu,h⟩ := exists_pos_mul_lt (by positivity : 0 < a^2/128) ((areaFactor d:ℝ)*(B+1))
  let η := min u (1/32:ℝ)
  have ep : 0 < η := lt_min hu (by norm_num)
  have e1 : η ≤ u := min_le_left ..; have e2 : η ≤ 1/32 := min_le_right ..
  refine ⟨u,hu,η,ep,e2,?_⟩
  linarith only [mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg (areaFactor d)),h,
    mul_le_mul_of_nonneg_left e2 (sq_nonneg a),sq_nonneg a]

def haloFactor (d : ℕ) := (1+9*(d+2))^2

theorem halo_area (o : Tile) (R d : ℕ) : (square o (R+halo d R)).card ≤ haloFactor d * (square o R).card := by
  simp only [card_square,haloFactor,← mul_pow,halo]; apply Nat.pow_le_pow_left; nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- With `9*haloFactor d*β ≤ η*τ²` the failure probability is ≤ τ for
**every** crop radius. It suffices to dominate the finite nonnegative bill
by another array (e.g. the untruncated crossing kernel at each translate).
The random indexed arrays need not be independent or grid-ergodic. -/
theorem rare_unpaid {Y : Tile → Ω → ℝ} {o : Tile} {R d : ℕ} {η τ β : ℝ}
    (hη : 0 < η) (ht : 0 < τ) (hb : 0 ≤ β) (budget : 9*(haloFactor d:ℝ)*β ≤ η*τ^2)
    (hi : ∀ u ∈ square o (R+halo d R), Integrable (Y u) μ)
    (hn : ∀ u ∈ square o (R+halo d R), ∀ᵐ x ∂μ, 0 ≤ Y u x)
    (hm : ∀ u ∈ square o (R+halo d R), ∫ x, Y u x ∂μ ≤ β) :
    μ.real {x | η*(τ*(square o R).card) < 9 * ∑ u ∈ square o (R+halo d R), Y u x} ≤ τ := by
  let n : ℝ := (square o R).card
  have pos : 0 < n := Nat.cast_pos.mpr (card_square_pos ..)
  let t := η*(τ*n)/9
  have pt : 0 < t := by dsimp [t]; positivity
  have sub : {x | η*(τ*(square o R).card) < 9 * ∑ u ∈ square o (R+halo d R), Y u x} ⊆
      {x | t < ∑ u ∈ square o (R+halo d R), Y u x}  := by
    intro x hx; change η*(τ*n) < 9 * ∑ u ∈ square o (R+halo d R), Y u x at hx
    exact (div_lt_iff₀ (by norm_num)).mpr (by simpa only [mul_comm _ (9:ℝ)] using hx : η*(τ*n) < _)
  apply (measureReal_mono sub).trans ((halo_failure_prob pt hi hn hm).trans ?_)
  apply (div_le_iff₀ pt).mpr
  have area : ((square o (R+halo d R)).card:ℝ) ≤ (haloFactor d:ℝ)*n := by dsimp only [n]; exact_mod_cast halo_area o R d
  dsimp only [t]; linarith only [mul_le_mul_of_nonneg_right area hb, mul_le_mul_of_nonneg_right budget pos.le]

end Patch
end
end E101.Weld
