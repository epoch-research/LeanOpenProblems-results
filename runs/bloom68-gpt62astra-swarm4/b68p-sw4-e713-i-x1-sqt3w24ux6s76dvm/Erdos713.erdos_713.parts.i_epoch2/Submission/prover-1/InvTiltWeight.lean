import Submission.InvTiltSquare

/-!
# The two-shore upper bound and the strict ordinary-spine rate
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- Cauchy on the centers of one shore, with an additive square-root error. -/
theorem tilt_shore_le (G : SimpleGraph V) (U C : Finset V) (L r : ℕ) (hr : 0 < r)
    (hC : C = U ∨ C = Uᶜ) :
    (∑ x, ∑ v ∈ nb G x ∩ C, raiseWt G U L r x v) ≤
      Real.sqrt (Fintype.card V) * ((C.card : ℝ) + Real.sqrt (tiltErr G U L r)) := by
  let f (x : V) := ∑ v ∈ nb G x ∩ C, raiseWt G U L r x v
  have hsq : (∑ x, f x)^2 ≤ (Fintype.card V : ℝ) * (C.card^2 + (tiltErr G U L r : ℝ)) := by
    calc
      _ ≤ (Fintype.card V : ℝ) * ∑ x, (f x)^2 := by simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
      _ ≤ _ := mul_le_mul_of_nonneg_left (tilt_square_le G U C L r hr hC) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply hsq.trans
  gcongr
  rw [add_sq, Real.sq_sqrt (by positivity)]
  have h : 0 ≤ 2 * (C.card : ℝ) * Real.sqrt (tiltErr G U L r) := by positivity
  linarith

/-- Sharp finite directed weight upper bound; splitting by shore costs errors
only and does not double the main term. -/
theorem tilt_directed_le (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (hr : 0 < r) :
    tiltDirected G U L r ≤ Real.sqrt (Fintype.card V) *
      ((Fintype.card V : ℝ) + 2 * Real.sqrt (tiltErr G U L r)) := by
  have he (x : V) : (∑ v ∈ nb G x, raiseWt G U L r x v) =
      (∑ v ∈ nb G x ∩ U, raiseWt G U L r x v) + (∑ v ∈ nb G x ∩ Uᶜ, raiseWt G U L r x v) := by
    simpa only [sdiff_eq_inter_compl] using ((nb G x).sum_inter_add_sum_sdiff U _).symm
  unfold tiltDirected
  simp_rw [he, sum_add_distrib]
  apply (add_le_add (tilt_shore_le G U U L r hr (Or.inl rfl))
    (tilt_shore_le G U Uᶜ L r hr (Or.inr rfl))).trans
  have hc : (U.card : ℝ) + (Uᶜ.card : ℝ) = Fintype.card V := by exact_mod_cast card_add_card_compl U
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  linarith

/-- Main rate per directed incidence on a `UU` edge. -/
def tiltBase (r : ℕ) : ℝ := (Real.sqrt r)⁻¹

/-- Strictly larger average rate on a non-strong, non-overlapping spine. -/
def tiltRate (r : ℕ) : ℝ := (Real.sqrt ((r : ℝ) - 1/2))⁻¹

theorem tilt_rate_gt (r : ℕ) (hr : 0 < r) : tiltBase r < tiltRate r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < (r : ℝ) - 1/2 := by linarith
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_lt_sqrt hpos.le (by linarith))

theorem tilt_uu_weight_le (G : SimpleGraph V) (U : Finset V) (L r : ℕ) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) :
    2 * tiltBase r ≤ raiseWt G U L r x y + raiseWt G U L r y x := by
  have hw (a b : V) (hb : b ∈ U) : tiltBase r ≤ raiseWt G U L r a b := by
    unfold raiseWt
    rw [if_pos hb]; exact le_max_right ..
  linarith [hw x y hy, hw y x hx]

/-- The integer strictness of the union threshold saves a *half* unit in the
mean of `1+h` over the two directions. -/
theorem tilt_ordinary_h (G : SimpleGraph V) (L r : ℕ) {x y : V}
    (hs : ¬strong G L r x y) (hd : Disjoint (mates G L x y) (mates G L y x)) :
    h G L x y + h G L y x + 3 ≤ 2*r := by
  unfold strong at hs
  rw [card_union_of_disjoint hd] at hs
  unfold h
  omega

private theorem inv_sqrt_pair_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hsq : a^2 + b^2 ≤ 2*t^2) : 2 * t⁻¹ ≤ a⁻¹ + b⁻¹ := by
  have hs : a+b ≤ 2*t := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hsq, sq_nonneg (a-b)]
  have hfour : 4*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
  have hcross : 2*a*b ≤ (a+b)*t := by nlinarith only [hfour, mul_le_mul_of_nonneg_left hs (show 0 ≤ a+b by positivity)]
  rw [inv_add_inv ha.ne' hb.ne', ← div_eq_mul_inv, div_le_div_iff₀ ht (mul_pos ha hb)]
  linarith only [hcross]

/-- On every ordinary spine the two directions pay at least
`2 / sqrt(r-1/2)` even without using their floors. -/
theorem tilt_ordinary_weight_le (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (hr : 0 < r)
    {x y : V} (hs : ¬strong G L r x y) (hd : Disjoint (mates G L x y) (mates G L y x)) :
    2 * tiltRate r ≤ raiseWt G U L r x y + raiseWt G U L r y x := by
  have hh : (h G L x y : ℝ) + (h G L y x : ℝ) + 3 ≤ 2*(r : ℝ) := by
    exact_mod_cast tilt_ordinary_h G L r hs hd
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : 0 < (r : ℝ) - 1/2 := by linarith
  apply (inv_sqrt_pair_le (a := Real.sqrt (1+(h G L x y : ℝ)))
    (b := Real.sqrt (1+(h G L y x : ℝ))) (t := Real.sqrt ((r : ℝ) - 1/2))
    (by positivity) (by positivity) (Real.sqrt_pos.mpr hrpos) ?_).trans
    (add_le_add (le_max_left ..) (le_max_left ..))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hrpos.le]
  linarith

end
end Inv713
