import FormalConjecturesUtil
import Submission.Proof.ZetaMass10

/-!
# The Laplace integral of the truncated prime Euler mass

Each prime `p` contributes on the half-line `v ≥ log p / (n + 1)`.
Integrating the exponential kernel on that half-line gives its smoothing factor.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Third10

open MeasureTheory Real Set

/-- Total logarithmic Euler mass of the primes up to and including `x`. -/
noncomputable def massAt (x : ℝ) : ℝ :=
  ∑' p : Nat.Primes, if ((p : ℕ) : ℝ) ≤ x then -Real.log (1 - ((p : ℕ) : ℝ)⁻¹) else 0

@[fun_prop]
theorem measurable_massAt : Measurable massAt := by
  unfold massAt
  exact Measurable.tsum fun _ ↦ Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Finite natural-index description, with the same endpoint convention as `massAt`. -/
theorem massAt_natSum (x : ℝ) (hx : 0 ≤ x) :
    massAt x = ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹) := by
  let s : Finset Nat.Primes := (Finset.Icc 0 ⌊x⌋₊).subtype Nat.Prime
  have hs (p : Nat.Primes) : p ∈ s ↔ (p : ℝ) ≤ x := by
    change (⟨p.val, p.prop⟩ : Subtype Nat.Prime) ∈ (Finset.Icc 0 ⌊x⌋₊).subtype Nat.Prime ↔ _
    simp [Nat.le_floor_iff hx]
  unfold massAt
  rw [tsum_eq_sum (s := s) (fun p hp ↦ if_neg (mt (hs p).2 hp))]
  calc
    _ = ∑ p ∈ s, -Real.log (1 - (p : ℝ)⁻¹) :=
      Finset.sum_congr rfl fun p hp ↦ if_pos ((hs p).1 hp)
    _ = _ := Finset.sum_subtype_eq_sum_filter (fun p : ℕ ↦ -Real.log (1 - (p : ℝ)⁻¹))

private lemma massWeight_nonneg (p : Nat.Primes) : 0 ≤ -Real.log (1 - (p : ℝ)⁻¹) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  exact neg_nonneg.mpr <| log_nonpos (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp))
    (sub_le_self _ (by positivity))

theorem massAt_nonneg (x : ℝ) : 0 ≤ massAt x := by
  unfold massAt
  exact tsum_nonneg fun p ↦ ite_nonneg (massWeight_nonneg p) le_rfl

theorem massAt_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : massAt x = 0 := by
  have h (p : Nat.Primes) : ¬ (p : ℝ) ≤ x :=
    not_le.mpr (hx.trans_le (by exact_mod_cast p.prop.two_le))
  simp [massAt, h]

theorem monotone_massAt : Monotone massAt := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · rw [massAt_natSum _ hx, massAt_natSum _ (hx.trans hxy)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        (Finset.mem_Icc.mp hpI).2.trans (Nat.floor_le_floor hxy)⟩, hprime⟩
    · intro p hp _
      exact massWeight_nonneg ⟨p, (Finset.mem_filter.mp hp).2⟩
  · rw [massAt_eq_zero_of_lt_two (by linarith : x < 2)]
    exact massAt_nonneg _

/-- At any positive dilation `a`, the Laplace average applies the weight `p ^ (-1/a)`
to the logarithmic Euler mass at each prime. -/
theorem massAt_exp_integral_of_pos {a : ℝ} (ha : 0 < a) :
    (∫ v : ℝ in Ioi 0, exp (-v) * massAt (exp (v * a))) =
      ∑' p : Nat.Primes, (-log (1 - ((p : ℕ) : ℝ)⁻¹)) * exp (-(1 / a) * log (p : ℕ)) := by
  let w (p : Nat.Primes) : ℝ := -log (1 - (p : ℝ)⁻¹)
  let c (p : Nat.Primes) : ℝ := log (p : ℕ) / a
  let F (p : Nat.Primes) := (Ici (c p)).indicator (fun v ↦ w p * exp (-v))
  have hc (p : Nat.Primes) : 0 < c p :=
    div_pos (log_pos (by exact_mod_cast p.prop.one_lt)) ha
  have hcut (p : Nat.Primes) (v : ℝ) : (p : ℝ) ≤ exp (v * a) ↔ c p ≤ v := by
    rw [← log_le_iff_le_exp (by exact_mod_cast p.prop.pos : 0 < (p : ℝ)),
      show c p = log (p : ℕ) / a from rfl, div_le_iff₀ ha]
  have hF (p : Nat.Primes) : IntegrableOn (F p) (Ioi 0) :=
    ((integrableOn_exp_neg_Ioi 0).const_mul (w p)).indicator measurableSet_Ici
  have hnonneg (p : Nat.Primes) (v : ℝ) : 0 ≤ F p v :=
    indicator_nonneg (fun y _ ↦ mul_nonneg (massWeight_nonneg p) (exp_pos (-y)).le) v
  have hval (p : Nat.Primes) : (∫ v in Ioi 0, F p v) = w p * exp (-(1 / a) * log (p : ℕ)) := by
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr (hc p)),
      integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_neg_Ioi]
    congr 2
    dsimp only [c]
    ring
  have hsum : Summable (fun p : Nat.Primes ↦ ∫ v in Ioi 0, ‖F p v‖) := by
    simp_rw [Real.norm_of_nonneg (hnonneg _ _), hval]
    exact smooth_summable (one_div_pos.mpr ha)
  have hmass (v : ℝ) : exp (-v) * massAt (exp (v * a)) = ∑' p, F p v := by
    rw [massAt, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    by_cases h : (p : ℝ) ≤ exp (v * a)
    · rw [if_pos h, show F p v = w p * exp (-v) from
        indicator_of_mem (show v ∈ Ici (c p) from (hcut p v).1 h) _]
      exact mul_comm _ _
    · simp [h, F, mt (hcut p v).2 h]
  simp_rw [hmass]
  rw [← integral_tsum_of_summable_integral_norm hF hsum]
  exact tsum_congr hval

/-- The Laplace integral at the integer-indexed scales used for the smoothed prime sum. -/
theorem massAt_exp_integral (n : ℕ) :
    (∫ v : ℝ in Ioi 0, exp (-v) * massAt (exp (v * ((n : ℝ) + 1)))) =
      ∑' p : Nat.Primes, (-log (1 - ((p : ℕ) : ℝ)⁻¹)) *
        exp (-(1 / ((n : ℝ) + 1)) * log (p : ℕ)) :=
  massAt_exp_integral_of_pos (by positivity)

end Erdos970.Third10
