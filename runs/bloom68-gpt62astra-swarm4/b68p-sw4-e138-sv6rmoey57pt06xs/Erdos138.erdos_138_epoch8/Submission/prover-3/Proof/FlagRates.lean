import Mathlib

/-! Exponential room for sparse and dense collections of addresses, including all
integer roundings. Based on the rounded product-weight bounds of `RefitRates`. -/
namespace Erdos138.FlagSampling
open Filter Topology
noncomputable section

abbrev EventBudget (large small : ℝ) (k w h l : ℕ) (ρ z budget : ℝ) : Prop :=
  large * (1 - ρ + ρ * z) ^ k / z ^ h +
    small * 2 * (2 : ℝ) ^ l * (1 - ρ / 2) ^ w + ρ / budget < 1

theorem EventBudget.mono {large small large' small' ρ z budget : ℝ} {k w h l : ℕ}
    (H : EventBudget large small k w h l ρ z budget)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 2) (hz : 1 ≤ z)
    (hlarge : large' ≤ large) (hsmall : small' ≤ small) :
    EventBudget large' small' k w h l ρ z budget := by
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hu : 0 ≤ 1 - ρ + ρ * z := by linarith [mul_nonneg hρ hz0.le]
  have hv : 0 ≤ 1 - ρ / 2 := by linarith
  apply lt_of_le_of_lt _ H
  gcongr

private theorem le_floor_pow {z : ℝ} (hz : 1 ≤ z) (x : ℝ) :
    z ^ x / z ≤ z ^ ⌊x⌋₊ := by
  have h : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  simpa only [Real.rpow_sub (zero_lt_one.trans_le hz), Real.rpow_one, Real.rpow_natCast]
    using Real.rpow_le_rpow_of_exponent_le hz h

private theorem floor_pow_le {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (x : ℝ) :
    q ^ ⌊x⌋₊ ≤ q ^ x / q := by
  have h : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  simpa only [Real.rpow_sub hq, Real.rpow_one, Real.rpow_natCast]
    using Real.rpow_le_rpow_of_exponent_ge hq hq' h

private theorem ceil_pow_le {z x : ℝ} (hz : 1 ≤ z) (hx : 0 ≤ x) :
    z ^ ⌈x⌉₊ ≤ z ^ x * z := by
  simpa only [Real.rpow_add_one (zero_lt_one.trans_le hz).ne', Real.rpow_natCast]
    using Real.rpow_le_rpow_of_exponent_le hz (Nat.ceil_lt_add_one hx).le

private theorem eventual_budget {A β eps budget ρ z η b : ℝ}
    (hA : 1 ≤ A) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 2) (hz : 1 ≤ z)
    (hη : 0 ≤ η) (hb : 0 < b) (hcost : ρ / budget < 1)
    (hbig : A ^ 2 * (1 - ρ + ρ * z) / z ^ eps < 1)
    (hsmall : b * (2 : ℝ) ^ η * (1 - ρ / 2) ^ β < 1) :
    ∀ᶠ k : ℕ in atTop, EventBudget ((2 * A^k + 1) ^ 2) (2*b^k) k
      ⌊β * (k : ℝ)⌋₊ ⌊eps * (k : ℝ)⌋₊ ⌈η * (k : ℝ)⌉₊ ρ z budget := by
  let M := 1 - ρ + ρ * z
  let q := 1 - ρ / 2
  let u := A ^ 2 * M / z ^ eps
  let v := b * (2 : ℝ) ^ η * q ^ β
  have hA0 := zero_lt_one.trans_le hA
  have hz0 := zero_lt_one.trans_le hz
  have hM : 0 < M := by dsimp [M]; linarith [mul_nonneg hρ hz0.le]
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : q ≤ 1 := by dsimp [q]; linarith
  have hu : 0 < u := by dsimp only [u]; positivity
  have hv : 0 < v := by dsimp only [v]; positivity
  have h₁ : Tendsto (fun k : ℕ => (9 * z) * u ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu.le hbig).const_mul (9 * z)
  have h₂ : Tendsto (fun k : ℕ => (8 / q) * v ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hv.le hsmall).const_mul (8 / q)
  have H := (h₁.add h₂).add_const (ρ / budget)
  simp only [zero_add] at H
  filter_upwards [H.eventually_lt_const hcost] with k hk
  have hL : 2*A^k + 1 ≤ 3*A^k := by linarith [(one_le_pow₀ hA : 1 ≤ A ^ k)]
  have hh := le_floor_pow hz (eps * k)
  have hw := floor_pow_le hq hq' (β * k)
  have hl := ceil_pow_le (z := (2 : ℝ)) one_le_two (mul_nonneg hη (k.cast_nonneg (α := ℝ)))
  rw [Real.rpow_mul_natCast hz0.le] at hh
  rw [Real.rpow_mul_natCast hq.le] at hw
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at hl
  have hlarge : (2*A^k+1)^2 * M ^ k / z ^ ⌊eps * (k : ℝ)⌋₊ ≤ (9 * z) * u ^ k := calc
    _ ≤ (3 * A ^ k) ^ 2 * M ^ k / ((z ^ eps) ^ k / z) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hh
      gcongr
    _ = _ := by
      dsimp only [u]
      rw [div_pow, mul_pow (A ^ 2), mul_pow (3 : ℝ), pow_right_comm A k 2]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
  have hsm : 2*b^k * 2 * (2 : ℝ) ^ ⌈η * (k : ℝ)⌉₊ * q ^ ⌊β * (k : ℝ)⌋₊ ≤ (8/q)*v^k := calc
    _ ≤ 2*b^k * 2 * (((2 : ℝ) ^ η) ^ k * 2) * ((q ^ β) ^ k / q) := by gcongr
    _ = _ := by dsimp only [v]; simp only [mul_pow]; ring
  exact (add_le_add (add_le_add hlarge hsm) (le_refl (ρ / budget))).trans_lt hk

/-- Rates for the two moment bounds. The exponential small-family base `b>1`
and the lower margin density `η` are independent of the row/label data and `k`. -/
theorem exists_flag_rates {A β eps budget : ℝ} (hA : 1 < A) (hβ : 0 < β)
    (heps : 0 < eps) (hb : 0 < budget) :
    ∃ (ρ z η b : ℝ), 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 1 ≤ z ∧ 0 < η ∧ 1 < b ∧ ∀ᶠ k : ℕ in atTop,
      EventBudget ((2 * A^k + 1) ^ 2) (2*b^k) k
        ⌊β * (k : ℝ)⌋₊ ⌊eps * (k : ℝ)⌋₊ ⌈η * (k : ℝ)⌉₊ ρ z budget := by
  obtain ⟨z, hz, hze⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop heps).eventually_gt_atTop (A ^ 2 * 2))).exists
  have hz0 := zero_lt_one.trans hz
  let ρ := min (budget / 2) (min (1 / 2) (1 / z))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hbudget : ρ ≤ budget / 2 := min_le_left _ _
  have hρ' : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρz : ρ ≤ 1 / z := (min_le_right _ _).trans (min_le_right _ _)
  have hM : 1 - ρ + ρ * z ≤ 2 := by linarith [(le_div_iff₀ hz0).mp hρz]
  have hbig : A ^ 2 * (1 - ρ + ρ * z) / z ^ eps < 1 := by
    apply (div_lt_one₀ (Real.rpow_pos_of_pos hz0 eps)).2
    exact (mul_le_mul_of_nonneg_left hM (sq_nonneg A)).trans_lt hze
  have hq : 0 < 1 - ρ / 2 := by linarith
  have hqβ : (1 - ρ / 2) ^ β < 1 := Real.rpow_lt_one hq.le (by linarith) hβ
  let f (t : ℝ) := (2 : ℝ) ^ t * (2 : ℝ) ^ t * (1 - ρ / 2) ^ β
  have hf : Continuous f := by dsimp [f]; fun_prop (disch := norm_num)
  have hf0 : f 0 < 1 := by simpa [f] using hqβ
  have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 1 :=
    hf.continuousAt.continuousWithinAt.tendsto.eventually_lt_const hf0
  have Hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨η, hηpos, hη'⟩ := (Hpos.and H).exists
  refine ⟨ρ, z, η, (2 : ℝ) ^ η, hρ, hρ', hz.le, hηpos,
    Real.one_lt_rpow one_lt_two hηpos, ?_⟩
  exact eventual_budget hA.le hρ.le hρ' hz.le hηpos.le (by positivity)
    ((div_lt_one₀ hb).2 (by linarith)) hbig hη'

end
end Erdos138.FlagSampling
