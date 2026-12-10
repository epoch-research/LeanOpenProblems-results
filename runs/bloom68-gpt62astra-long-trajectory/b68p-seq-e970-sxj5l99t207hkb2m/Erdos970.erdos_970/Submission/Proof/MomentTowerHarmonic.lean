import Submission.Proof.EdgeParityHarmonic

/-! # The entire harmonic moment tower in log height

On `u ≥ 0`, `H j u` is a polynomial of degree `j+1` with leading term
`u^(j+1)/(j+1)!`, up to **the same** `2 * exp (-u)` at every order.
We retain a new constant at each integration. A bounded (nondecaying)
remainder would not suffice for the next convolution.
-/

namespace Erdos970.Research.Brun.Edge.Parity.Tower
open Finset Real MeasureTheory
noncomputable section

/-- Divided powers; there is no positive-part operation in `basis`. -/
def basis (k : ℕ) (v : ℝ) : ℝ := v^k / (k.factorial : ℝ)

@[simp] theorem basis_zero (v : ℝ) : basis 0 v = 1 := by simp [basis]
@[simp] theorem basis_one (v : ℝ) : basis 1 v = v := by simp [basis]

theorem continuous_basis (k : ℕ) : Continuous (basis k) := by unfold basis; fun_prop

theorem integral_basis (k : ℕ) (u : ℝ) : (∫ v in 0..u, basis k v) = basis (k+1) u := by
  simp [basis, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ, div_div]

/-- `b` lists the coefficients below the leading divided power in increasing order. -/
def main (j : ℕ) (b : ℕ → ℝ) (v : ℝ) : ℝ :=
  basis (j+1) v + ∑ i ∈ range (j+1), b i * basis i v

theorem continuous_main (j : ℕ) (b : ℕ → ℝ) : Continuous (main j b) := by
  unfold main basis
  fun_prop

/-- `coeff (j+1) 0` is the constant lost if the primitive of the current
error is merely called `O(1)`. Other coefficients are shifted up by one. -/
def coeff : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then eulerMascheroniConstant else 0
  | j+1 => fun i => Nat.casesOn i (∫ v in Set.Ioi 0, H j v - main j (coeff j) v) (coeff j)

def harmonicPoly (j : ℕ) : ℝ → ℝ := main j (coeff j)

theorem harmonicPoly_zero (v : ℝ) : harmonicPoly 0 v = v + eulerMascheroniConstant := by
  simp [harmonicPoly, main, coeff]

/-- Polynomial recursion, with the new constant included (also at `u=0`). -/
theorem harmonicPoly_succ (j : ℕ) (u : ℝ) : harmonicPoly (j+1) u =
    (∫ v in 0..u, harmonicPoly j v) + ∫ v in Set.Ioi 0, H j v - harmonicPoly j v := by
  have hi (i : ℕ) : IntervalIntegrable (fun v => coeff j i * basis i v) volume 0 u :=
    ((continuous_basis i).intervalIntegrable ..).const_mul _
  have hiS : IntervalIntegrable (fun v => ∑ i ∈ range (j+1), coeff j i * basis i v) volume 0 u := by
    apply Continuous.intervalIntegrable; unfold basis; fun_prop
  unfold harmonicPoly main
  rw [intervalIntegral.integral_add ((continuous_basis _).intervalIntegrable ..) hiS,
    intervalIntegral.integral_finsetSum (fun i _ => hi i), integral_basis]
  simp only [intervalIntegral.integral_const_mul, integral_basis]
  rw [sum_range_succ' (fun i => coeff (j+1) i * basis i u)]
  simp [coeff, main, add_assoc]

/-- Measurability at all heights, including the jumps of the zeroth moment. -/
theorem measurable_moment (a : ℕ → ℝ) (j : ℕ) : Measurable (moment a j) := by
  let f := fun z : ℝ × ℕ => ∑ n ∈ Ioc 0 z.2, a n / n * basis j (z.1 - log n)
  have hf : Measurable f := measurable_from_prod_countable_left fun m => by
    apply Continuous.measurable
    dsimp [f, basis]
    fun_prop
  exact hf.comp (Measurable.prodMk measurable_id continuous_exp.measurable.nat_floor)

private theorem decay_int (v : ℝ) : IntegrableOn (fun x => 2 * exp (-x)) (Set.Ioi v) :=
  (integrableOn_exp_neg_Ioi v).const_mul 2

/-- Explicit, uniform in *both* the order and the log height. -/
theorem harmonic_error (j : ℕ) : ∀ {u : ℝ}, 0 ≤ u →
    |H j u - harmonicPoly j u| ≤ 2 * exp (-u) := by
  induction j with
  | zero => intro u hu; rw [harmonicPoly_zero]; exact H_zero_error hu
  | succ j ih =>
    intro u hu
    let E := fun v => H j v - harmonicPoly j v
    have hc := continuous_main j (coeff j)
    have hm : Measurable E := (measurable_moment _ j).sub hc.measurable
    have hdom {v : ℝ} (hv : 0 ≤ v) : ∀ᵐ x ∂volume.restrict (Set.Ioi v), ‖E x‖ ≤ 2 * exp (-x) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      exact ih (hv.trans (Set.mem_Ioi.mp hx).le)
    have hi {v : ℝ} (hv : 0 ≤ v) : IntegrableOn E (Set.Ioi v) :=
      (decay_int v).mono' hm.aestronglyMeasurable (hdom hv)
    have hs := intervalIntegral.integral_interval_add_Ioi (hi (v := 0) le_rfl) (hi hu)
    have hprim : (∫ v in 0..u, E v) = H (j+1) u - ∫ v in 0..u, harmonicPoly j v := by
      dsimp only [E]
      rw [intervalIntegral.integral_sub (f := H j) (g := harmonicPoly j) (moment_intervalIntegrable _ j hu) (hc.intervalIntegrable ..)]
      exact congrArg (· - ∫ v in 0..u, harmonicPoly j v) (integral_moment _ j hu)
    rw [hprim] at hs
    rw [harmonicPoly_succ, show H (j+1) u - ((∫ v in 0..u, harmonicPoly j v) +
      ∫ v in Set.Ioi 0, H j v - harmonicPoly j v) = -(∫ v in Set.Ioi u, E v) by linarith only [hs],
      abs_neg, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (decay_int u) (hdom hu)).trans_eq (by
      rw [integral_const_mul, integral_exp_neg_Ioi])

end
end Erdos970.Research.Brun.Edge.Parity.Tower
