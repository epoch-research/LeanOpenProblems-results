import Submission.PencilCharge713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The finite near-equality budget for *at most* `q²` vertices

Retain the nonnegative slack for absent vertices as well as the degree-variance
and missing-partner charge. This avoids adding isolates during the estimates.
-/

namespace Erdos713.BaseFinish713
open SimpleGraph Finset PencilCharge
open scoped Classical

noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- With degree deficit `η`, the total charge including the absent-vertex term
is at most `2 η q⁴ + q³`. The estimate is uniform in the number of isolates. -/
theorem charge_with_slack (hu : CodegUnique G) {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η)
    (hn : (Fintype.card V : ℝ) ≤ q^2) (hd : (1-η)*q^3 ≤ ∑ v, (G.degree v : ℝ)) :
    (∑ v, w G q v) + (q^2 - (Fintype.card V : ℝ))*q^2 ≤ 2*η*q^4 + q^3 := by
  have hn2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) hn 2
  have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*q-1 by linarith only [hq])
  rw [sum_w_eq G hu]
  nlinarith only [hn2, hd', mul_nonneg hη (pow_nonneg (by linarith only [hq] : 0 ≤ q) 3)]

/-- On the exceptional set the charge pays for the *degree*, not just for the
number of vertices. Here `bad` is the set with charge greater than `q²/10²⁴`. -/
theorem bad_mass_charge (q : ℝ) : q * (∑ v ∈ bad G q, (G.degree v : ℝ)) ≤
    (2 * 10^24 + 1) * ∑ v, w G q v := by
  have hw : ∀ v ∈ bad G q, q*(G.degree v : ℝ) ≤ (2*10^24+1)*w G q v := by
    intro v hv
    have ht := (mem_bad G).mp hv
    linarith only [ht,mul_degree_le G q v,sq_le_w G q v]
  calc
    _ = ∑ v ∈ bad G q, q*(G.degree v : ℝ) := mul_sum ..
    _ ≤ ∑ v ∈ bad G q, (2*10^24+1)*w G q v := sum_le_sum hw
    _ = (2*10^24+1) * ∑ v ∈ bad G q, w G q v := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => w_nonneg G q v)) (by norm_num)

local notation "δ" => (1 / 10^150 : ℝ)

/-- Consequences of the joint budget at the peeled density: a lower bound on
order, a maximum degree bound on *all* labels, and a bound on bad degree mass. -/
theorem peeled_estimates (hu : CodegUnique G) {q : ℝ} (hq : 10^160 ≤ q)
    (hn : (Fintype.card V : ℝ) ≤ q^2) (hd : (1-2*δ)*q^3 ≤ ∑ v, (G.degree v : ℝ)) :
    (1-5*δ)*q^2 ≤ (Fintype.card V : ℝ) ∧ (∀ v, (G.degree v : ℝ) ≤ q^2/10^74) ∧
    (∑ v ∈ bad G q, (G.degree v : ℝ)) ≤ q^3/10^42 := by
  have hq₀ : 0 < q := by linarith only [hq]
  have hq₁ : 1 ≤ q := by linarith only [hq]
  have hscale : 1 ≤ δ*q := by linarith only [hq]
  have hlower : q^3 ≤ δ*q^4 := by nlinarith only [mul_le_mul_of_nonneg_right hscale (pow_nonneg hq₀.le 3)]
  have hb := charge_with_slack G hu hq₁ (show 0 ≤ 2*δ by norm_num) hn hd
  have htot : 0 ≤ ∑ v, w G q v := sum_nonneg fun v _ => w_nonneg G q v
  have hvar : ∑ v, w G q v ≤ 5*δ*q^4 := by
    linarith only [hb, hlower, mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg q)]
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right (a := q^2) _ (sq_pos_of_pos hq₀)
    nlinarith only [hb, hlower, htot, pow_nonneg hq₀.le 4]
  · intro v
    have hv := single_le_sum (f := w G q) (fun i _ => w_nonneg G q i) (mem_univ v)
    have hsq : ((G.degree v : ℝ) - q)^2 ≤ (q^2/(2*10^74))^2 := by
      nlinarith only [sq_le_w G q v, hv, hvar, pow_nonneg hq₀.le 4]
    have hdev := le_of_sq_le_sq hsq (by positivity)
    have hlin : 2*10^74*q ≤ q^2 := by
      nlinarith only [mul_nonneg hq₀.le (show 0 ≤ q-2*10^74 by linarith only [hq])]
    linarith only [hdev,hlin]
  · apply le_of_mul_le_mul_left _ hq₀
    calc
      _ ≤ (2*10^24+1) * ∑ v, w G q v := bad_mass_charge G q
      _ ≤ (2*10^24+1) * (5*δ*q^4) := mul_le_mul_of_nonneg_left hvar (by norm_num)
      _ ≤ _ := by nlinarith only [pow_nonneg hq₀.le 4]

end
end Erdos713.BaseFinish713
