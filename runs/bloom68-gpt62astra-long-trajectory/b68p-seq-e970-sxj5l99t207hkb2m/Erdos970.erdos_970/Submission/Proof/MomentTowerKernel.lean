import Submission.Proof.MomentTowerSpline

/-! # Positivity, support and unit integral of the log kernel

The iterated difference is not a signed trial weight: each increase of the
order is integration over a positive box. The order-one endpoint convention
is immaterial to Lebesgue mass, but matters for sampled atoms.
-/
namespace Erdos970.Research.Brun.Edge.Parity.Tower
open Finset Real MeasureTheory Function
open scoped fwdDiff
noncomputable section

private theorem ramp_int (j : ℕ) (a b : ℝ) : IntervalIntegrable (ramp j) volume a b := by
  change IntervalIntegrable ((Set.Ici 0).indicator (basis j)) volume a b
  exact intervalIntegrable_iff.mpr (((continuous_basis j).intervalIntegrable a b).def'.indicator measurableSet_Ici)

private theorem integral_ramp {a b : ℝ} (hab : a ≤ b) (j : ℕ) :
    (∫ v in a..b, ramp j v) = ramp (j+1) b - ramp (j+1) a := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  change (∫ v in Set.Icc a b, (Set.Ici 0).indicator (basis j) v) = _
  rw [setIntegral_indicator measurableSet_Ici,
    show Set.Icc a b ∩ Set.Ici 0 = Set.Icc (max a 0) b by ext x; simp [Set.mem_Icc]; tauto]
  rcases le_or_gt 0 b with hb | hb
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (max_le hab hb)]
    have hi (c : ℝ) : (∫ v in c..b, basis j v) = basis (j+1) b - basis (j+1) c := by
      simp [basis,intervalIntegral.integral_div,integral_pow,Nat.factorial_succ,sub_div,div_div]
    rw [hi]
    by_cases ha : 0 ≤ a
    · simp [ramp,hb,ha]
    · simp [ramp,hb,ha,max_eq_right (le_of_not_ge ha),basis]
  · rw [Set.Icc_eq_empty_of_lt (hb.trans_le (le_max_right ..))]
    simp [ramp,hb.not_ge,(hab.trans_lt hb).not_ge]

private theorem diff_fwd (r : ℕ) (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    diff r h f u = (Δ_[h]^[r] f) u := by
  simp [diff,signCoeff,fwdDiff_iter_eq_sum_shift,zsmul_eq_mul,nsmul_eq_mul]

private theorem diff_succ (r : ℕ) (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    diff (r+1) h f u = diff r h f (u+h) - diff r h f u := by
  simp only [diff_fwd, Function.iterate_succ_apply',fwdDiff]

private theorem integral_diff_ramp (j r : ℕ) (h : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ v in a..b, diff r h (ramp j) v) = diff r h (ramp (j+1)) b - diff r h (ramp (j+1)) a := by
  have hi (i : ℕ) : IntervalIntegrable (fun v => ramp j (v+i*h)) volume a b :=
    (IntervalIntegrable.comp_add_right_iff (f := ramp j) (a := a) (b := b) (c := i*h) (by finiteness)).mpr (ramp_int j _ _)
  simp only [diff, intervalIntegral.integral_finsetSum (fun i _ => (hi i).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_ramp (show a+i*h ≤ b+i*h by linarith only [hab]) j, mul_sub]

/-- Nonnegativity before normalization, by one box integration per order. -/
theorem box_diff_nonneg (j : ℕ) {h : ℝ} (hh : 0 ≤ h) : ∀ u : ℝ, 0 ≤ diff (j+1) h (ramp j) u := by
  induction j with
  | zero =>
    intro u
    change 0 ≤ diff 1 h (ramp 0) u
    rw [diff_fwd,iterate_one]
    simp only [fwdDiff,ramp,basis_zero]
    split_ifs <;> norm_num; linarith
  | succ j ih =>
    intro u
    rw [diff_succ, ← integral_diff_ramp j (j+1) h (le_add_of_nonneg_right hh)]
    exact intervalIntegral.integral_nonneg_of_forall (le_add_of_nonneg_right hh) ih

theorem spline_nonneg (j : ℕ) {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ spline j h x :=
  div_nonneg (box_diff_nonneg j hh.le _) (pow_pos hh _).le

private theorem diff_ramp_eq (j r : ℕ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) :
    diff r h (ramp j) u = diff r h (basis j) u :=
  sum_congr rfl fun _ _ => by simp [ramp, show ∀ i : ℕ, 0 ≤ u+i*h by intro; positivity]

/-- Outside the closed centered support, there is no sampled mass. -/
theorem support_spline (j : ℕ) {h : ℝ} (hh : 0 < h) :
    Function.support (spline j h) ⊆ Set.Icc (-radius j h) (radius j h) := by
  intro x hx
  constructor
  · by_contra! hx'
    apply hx
    rw [spline,diff_ramp_eq j _ (by linarith) hh.le]
    let P := Polynomial.C ((j.factorial:ℝ)⁻¹) * Polynomial.X^j
    have hP : basis j = P.eval := by funext u; simp only [basis,P,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,div_eq_mul_inv]; ring
    rw [hP,diff_poly_zero _ ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (Nat.lt_succ_self j)),zero_div]
  · by_contra! hx'
    apply hx
    rw [spline,diff, sum_eq_zero (fun i hi => ?_),zero_div]
    have hiR : (i:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hl := mul_le_mul_of_nonneg_right hiR hh.le
    have hrad : 2 * radius j h = ((j+1:ℕ):ℝ)*h := by unfold radius; ring
    rw [ramp,if_neg (by linarith),mul_zero]

/-- Density normalization, including the whole order-one box. -/
theorem integral_spline (j : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ x in -radius j h..radius j h, spline j h x) = 1 := by
  let b := radius j h
  have hb : 0 ≤ b := by dsimp [b,radius]; positivity
  have htop : ((j+1:ℕ):ℝ)*h = b+b := by unfold b radius; ring
  change (∫ x in -b..b, diff (j+1) h (ramp j) (-b-x) / h^(j+1)) = 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left, sub_self,
    integral_diff_ramp j (j+1) h (by linarith : -b-b ≤ 0), diff_ramp_eq _ _ le_rfl hh.le, diff_basis _ hh]
  have hz : diff (j+1) h (ramp (j+1)) (-b-b) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hiR : (i:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hle := mul_le_mul_of_nonneg_right hiR hh.le
    have hnode : -b-b+i*h ≤ 0 := by linarith
    rcases hnode.lt_or_eq with ht | ht
    · simp [ramp,ht.not_ge]
    · simp [ramp,ht,basis]
  rw [hz,sub_zero,div_self (pow_ne_zero _ hh.ne')]

end
end Erdos970.Research.Brun.Edge.Parity.Tower
