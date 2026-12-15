import Submission.Erdos975Linear

/-!
# Translates of the linear polynomial `X`

An unconditional proof of the original normalized divisor-sum limit for
`X + C b`, for every integer `b`. Negative polynomial values are truncated
at zero exactly as in the specification.
-/

open Filter Real Polynomial Finset Asymptotics
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975Translate

/-- A fixed real translation does not change the denominator asymptotically. -/
theorem translated_denominator (r : ℝ) :
    (fun x : ℝ ↦ (x + r) * log (x + r)) ~[atTop]
      (fun x : ℝ ↦ x * log x) := by
  have hshift : (fun x : ℝ ↦ x + r) ~[atTop] (fun x : ℝ ↦ x) := by
    exact Asymptotics.IsEquivalent.add_const_of_norm_tendsto_atTop
      (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦ x))
      (by simpa only [Function.comp_def] using (tendsto_norm_atTop_atTop :
        Tendsto (fun x : ℝ ↦ ‖x‖) atTop atTop))
  exact hshift.mul (hshift.log tendsto_id)

/-- The normalized `X` sum stays convergent when its argument is translated
by a fixed real number, even though the denominator is left unshifted. -/
theorem tendsto_X_translated_argument (r : ℝ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X : ℤ[X]) (x + r) /
      (x * log x)) atTop (𝓝 1) := by
  have hs : Tendsto (fun x : ℝ ↦ x + r) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have h := Erdos975Linear.tendsto_X.comp hs
  have heq := (Asymptotics.IsEquivalent.refl
      (u := fun x : ℝ ↦ Erdos975.Erdos975Sum (X : ℤ[X]) (x + r))).div
    (translated_denominator r)
  exact heq.tendsto_nhds h

/-- Adding a fixed, nonnegative integer to the argument removes a fixed head
of the ordinary summatory divisor function. -/
theorem sum_positive_translate (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Erdos975.Erdos975Sum (X + C (k : ℤ)) x +
      (∑ j ∈ range k, ((σ 0) j : ℝ)) =
    Erdos975.Erdos975Sum (X : ℤ[X]) (x + k) := by
  simp only [Erdos975.Erdos975Sum, eval_add, eval_X, eval_C,
    Nat.floor_int, Int.toNat_add (Int.natCast_nonneg _) (Int.natCast_nonneg _),
    Int.toNat_natCast, Nat.floor_add_natCast hx, ← Nat.range_succ_eq_Iic]
  conv_rhs =>
    rw [show ⌊x⌋₊ + k + 1 = k + (⌊x⌋₊ + 1) by omega,
      Finset.sum_range_add]
  simp only [Nat.add_comm k]
  ring

/-- For a negative translate, the initial nonpositive values contribute zero
and the remaining sequence is exactly `1,2,…` (with an extra zero). -/
theorem sum_negative_translate (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Erdos975.Erdos975Sum (X - C (k : ℤ)) (x + k) =
      Erdos975.Erdos975Sum (X : ℤ[X]) x := by
  simp only [Erdos975.Erdos975Sum, eval_sub, eval_X, eval_C, Nat.floor_int,
    Int.toNat_sub, Int.toNat_natCast, Nat.floor_add_natCast hx,
    ← Nat.range_succ_eq_Iic]
  rw [show ⌊x⌋₊ + k + 1 = k + (⌊x⌋₊ + 1) by omega, Finset.sum_range_add]
  have hzero : (∑ j ∈ range k, ((σ 0) (j - k) : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≤ k := (Finset.mem_range.mp hj).le
    simp [Nat.sub_eq_zero_of_le hjk]
  simp [hzero]

/-- A fixed constant divided by `x log x` tends to zero. -/
theorem const_div_x_log (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c / (x * log x)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)

/-- Every nonnegative translate has the same actual limit as `X`. -/
theorem tendsto_positive_translate (k : ℕ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X + C (k : ℤ)) x /
      (x * log x)) atTop (𝓝 1) := by
  have h := (tendsto_X_translated_argument (k : ℝ)).sub
    (const_div_x_log (∑ j ∈ range k, ((σ 0) j : ℝ)))
  have heq : (fun x : ℝ ↦ Erdos975.Erdos975Sum (X : ℤ[X]) (x + k) / (x * log x) -
      (∑ j ∈ range k, ((σ 0) j : ℝ)) / (x * log x)) =ᶠ[atTop]
      (fun x : ℝ ↦ Erdos975.Erdos975Sum (X + C (k : ℤ)) x / (x * log x)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← sub_div, ← sum_positive_translate k x hx]
    congr 1
    ring
  simpa using h.congr' heq

/-- Every negative translate has the same actual limit as `X`. -/
theorem tendsto_negative_translate (k : ℕ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X - C (k : ℤ)) x /
      (x * log x)) atTop (𝓝 1) := by
  have h := tendsto_X_translated_argument (-(k : ℝ))
  have heq : (fun x : ℝ ↦ Erdos975.Erdos975Sum (X : ℤ[X]) (x + -(k : ℝ)) /
      (x * log x)) =ᶠ[atTop]
      (fun x : ℝ ↦ Erdos975.Erdos975Sum (X - C (k : ℤ)) x / (x * log x)) := by
    filter_upwards [eventually_ge_atTop (k : ℝ)] with x hx
    have hx' : 0 ≤ x - k := by linarith
    have hs := sum_negative_translate k (x - k) hx'
    simp only [sub_add_cancel] at hs
    simp only [← sub_eq_add_neg, ← hs]
  exact h.congr' heq

/-- The exact normalized limit for every integer translate of `X`. -/
theorem tendsto_translate (b : ℤ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X + C b) x /
      (x * log x)) atTop (𝓝 1) := by
  cases b with
  | ofNat k => exact tendsto_positive_translate k
  | negSucc k =>
      simpa only [Int.negSucc_eq, ← Int.natCast_succ, Nat.succ_eq_add_one, map_neg, sub_eq_add_neg] using
        tendsto_negative_translate (k + 1)

/-- The same conclusion as the specification, for every `X + C b`. -/
theorem translate_case (b : ℤ) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X + C b) x /
      (x * log x)) atTop (𝓝 c) :=
  ⟨1, zero_lt_one, tendsto_translate b⟩

#print axioms tendsto_translate
#print axioms translate_case

end Erdos975Translate
