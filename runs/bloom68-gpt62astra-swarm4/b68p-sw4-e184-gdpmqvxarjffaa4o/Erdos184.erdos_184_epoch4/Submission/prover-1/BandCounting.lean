import FormalConjecturesUtil

/-!
# Counting dyadic packet bands

A positive packet size belongs to the band starting at `2 ^ (100 * j)`.
The exponent `99` in the cost estimate leaves a factor of `1 / 2 ^ j`
when the per-packet cost is compared with the band size. The resulting
weights `(j + 1) ^ 2 / 2 ^ j` telescope, giving the absolute constant `12`.
-/

namespace Erdos184

/-- Index of the band containing the positive packet size `q`. -/
def packetBand (q : ℕ) : ℕ := Nat.log 2 q / 100

/-- The lower endpoint is included and the upper endpoint is excluded. -/
theorem packetBand_spec {q : ℕ} (hq : 0 < q) :
    2 ^ (100 * packetBand q) ≤ q ∧ q < 2 ^ (100 * (packetBand q + 1)) := by
  unfold packetBand
  constructor
  · exact Nat.pow_le_of_le_log hq.ne' (Nat.mul_div_le _ _)
  · apply Nat.lt_pow_of_log_lt (by decide : 1 < 2)
    omega

theorem one_le_packet_scale (j : ℕ) : 1 ≤ (2 : ℕ) ^ (j + 1) :=
  Nat.one_le_pow _ _ (by decide)

/-- Denominator-free scaling identity, valid in particular in `ℕ`. -/
theorem band_pow_factor {M : Type*} [Monoid M] (b : M) (j : ℕ) :
    (b ^ (j + 1)) ^ 99 * b ^ j = b ^ 99 * b ^ (100 * j) := by
  rw [← pow_mul, ← pow_add, ← pow_add,
    show (j + 1) * 99 + j = 99 + 100 * j by omega]

/-- The ratio of the two scales is exact, not just an asymptotic estimate. -/
theorem band_scale_ratio (j : ℕ) :
    ((2 : ℝ) ^ (j + 1)) ^ 99 / 2 ^ (100 * j) = 2 ^ 99 / 2 ^ j :=
  (div_eq_div_iff (by positivity) (by positivity)).2 (band_pow_factor (2 : ℝ) j)

/-- With natural division both sides of the ratio are rounded down. -/
theorem band_scale_ratio_nat (j : ℕ) :
    ((2 : ℕ) ^ (j + 1)) ^ 99 / 2 ^ (100 * j) = 2 ^ 99 / 2 ^ j := by
  calc
    _ = (((2 : ℕ) ^ (j + 1)) ^ 99 * 2 ^ j) / (2 ^ (100 * j) * 2 ^ j) :=
      (Nat.mul_div_mul_right _ _ (by positivity)).symm
    _ = _ := by
      rw [band_pow_factor, Nat.mul_comm (2 ^ (100 * j)) (2 ^ j)]
      exact Nat.mul_div_mul_right _ _ (by positivity)

/-- Use any exponent bound for the constant `D`, e.g. `d = Nat.clog 2 D`. -/
theorem band_clog_le_of_le_pow {D d m j : ℕ} (hD : D ≤ 2 ^ d)
    (hm : m ≤ D * 2 ^ (99 * (j + 1))) :
    Nat.clog 2 m + 2 ≤ (d + 101) * (j + 1) := by
  have h : Nat.clog 2 m ≤ d + 99 * (j + 1) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact hm.trans (Nat.mul_le_mul_right _ hD)
  calc
    Nat.clog 2 m + 2 ≤ d + 99 * (j + 1) + 2 := Nat.add_le_add_right h 2
    _ ≤ (d + 101) * (j + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega

/-- A purely arithmetic choice `c_D = D + 101`, including `D = 0`. -/
theorem band_clog_le {D m j : ℕ} (hm : m ≤ D * 2 ^ (99 * (j + 1))) :
    Nat.clog 2 m + 2 ≤ (D + 101) * (j + 1) :=
  band_clog_le_of_le_pow Nat.lt_two_pow_self.le hm

/-- The dyadic quadratic weights have mass at most `12` on any finite set of bands. -/
theorem sum_band_weights_le (J : Finset ℕ) :
    ∑ j ∈ J, ((j : ℝ) + 1) ^ 2 / 2 ^ j ≤ 12 := by
  -- The weight at `j` is exactly the difference of two successive tails.
  let tail (j : ℕ) : ℝ := (2 * ((j : ℝ) + 2) ^ 2 + 4) / 2 ^ j
  have hstep (j : ℕ) : ((j : ℝ) + 1) ^ 2 / 2 ^ j = tail j - tail (j + 1) := by
    simp only [tail, Nat.cast_add_one, pow_succ (2 : ℝ) j]
    field_simp
    ring
  let N := (J.sup id).succ
  calc
    _ ≤ ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 / 2 ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg J.subset_range_sup_succ (by intros; positivity)
    _ = tail 0 - tail N := by
      simp_rw [hstep]
      exact Finset.sum_range_sub' tail N
    _ ≤ tail 0 := sub_le_self _ (by dsimp [tail]; positivity)
    _ = 12 := by norm_num [tail]

/-- A single nonnegative real budget `A` can absorb any constant factors.
Only the bands in `J` need cost estimates. -/
theorem sum_band_cost_le_real {cost : ℕ → ℝ} {A : ℝ} (J : Finset ℕ) (hA : 0 ≤ A)
    (hcost : ∀ j ∈ J, 2 ^ j * cost j ≤ A * ((j : ℝ) + 1) ^ 2) :
    ∑ j ∈ J, cost j ≤ 12 * A := by
  calc
    _ ≤ ∑ j ∈ J, A * (((j : ℝ) + 1) ^ 2 / 2 ^ j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      simpa only [mul_comm (2 ^ j) (cost j)] using hcost j hj
    _ = A * ∑ j ∈ J, ((j : ℝ) + 1) ^ 2 / 2 ^ j := (Finset.mul_sum ..).symm
    _ ≤ A * 12 := mul_le_mul_of_nonneg_left (sum_band_weights_le J) hA
    _ = _ := mul_comm _ _

/-- Natural costs, with an arbitrary natural budget and hypotheses local to `J`. -/
theorem sum_band_cost_le_on {cost : ℕ → ℕ} {A : ℕ} (J : Finset ℕ)
    (hcost : ∀ j ∈ J, 2 ^ j * cost j ≤ A * (j + 1) ^ 2) :
    ∑ j ∈ J, cost j ≤ 12 * A := by
  have h := sum_band_cost_le_real (cost := fun j ↦ (cost j : ℝ)) (A := (A : ℝ)) J
    (by positivity) (fun j hj ↦ by exact_mod_cast hcost j hj)
  exact_mod_cast h

/-- A pointwise `C * n` budget controls the total independently of the finite set `J`. -/
theorem sum_band_cost_le {cost : ℕ → ℕ} {C n : ℕ}
    (hcost : ∀ j, 2 ^ j * cost j ≤ C * n * (j + 1) ^ 2) (J : Finset ℕ) :
    ∑ j ∈ J, cost j ≤ 12 * C * n := by
  simpa only [mul_assoc] using sum_band_cost_le_on J (fun j _ ↦ hcost j)

/-- Combine the bad-packet count and per-packet cost at a single band,
without dividing or rounding either estimate. -/
theorem bad_packet_weighted_cost_le {j B maxCost c c' n : ℕ}
    (hB : B * 2 ^ (100 * j) ≤ c * n * (j + 1))
    (hcost : maxCost ≤ c' * (2 ^ (j + 1)) ^ 99 * (j + 1)) :
    2 ^ j * (B * maxCost) ≤ c * c' * 2 ^ 99 * n * (j + 1) ^ 2 := by
  calc
    _ ≤ 2 ^ j * (B * (c' * (2 ^ (j + 1)) ^ 99 * (j + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcost)
    _ = ((2 ^ (j + 1)) ^ 99 * 2 ^ j) * B * c' * (j + 1) := by ac_rfl
    _ = (B * 2 ^ (100 * j)) * (c' * 2 ^ 99 * (j + 1)) := by rw [band_pow_factor]; ac_rfl
    _ ≤ (c * n * (j + 1)) * (c' * 2 ^ 99 * (j + 1)) := Nat.mul_le_mul_right _ hB
    _ = _ := by rw [pow_two]; ac_rfl

/-- Dyadic bad-packet cleanup for arbitrary finite `J`, with absolute constant `12`. -/
theorem sum_bad_packet_cost_le {B maxCost : ℕ → ℕ} {c c' n : ℕ} (J : Finset ℕ)
    (hB : ∀ j ∈ J, B j * 2 ^ (100 * j) ≤ c * n * (j + 1))
    (hcost : ∀ j ∈ J, maxCost j ≤ c' * (2 ^ (j + 1)) ^ 99 * (j + 1)) :
    ∑ j ∈ J, B j * maxCost j ≤ 12 * c * c' * 2 ^ 99 * n := by
  calc
    _ ≤ 12 * (c * c' * 2 ^ 99 * n) :=
      sum_band_cost_le_on (cost := fun j ↦ B j * maxCost j) J
        (fun j hj ↦ bad_packet_weighted_cost_le (hB j hj) (hcost j hj))
    _ = _ := by ac_rfl

#print axioms packetBand
#print axioms packetBand_spec
#print axioms one_le_packet_scale
#print axioms band_pow_factor
#print axioms band_scale_ratio
#print axioms band_scale_ratio_nat
#print axioms band_clog_le_of_le_pow
#print axioms band_clog_le
#print axioms sum_band_weights_le
#print axioms sum_band_cost_le_real
#print axioms sum_band_cost_le_on
#print axioms sum_band_cost_le
#print axioms bad_packet_weighted_cost_le
#print axioms sum_bad_packet_cost_le

end Erdos184
