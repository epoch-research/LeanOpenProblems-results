import Submission.Proof.Affine128Factors

/-! # Negligible large smooth parts: stop, then sum a reciprocal tail -/
namespace Erdos970.Research.Affine128
open Real Finset Filter
open scoped Topology
noncomputable section

private def powHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^s
  map_one' := by simp
  map_mul' m n := by simp [mul_rpow]

/-- A finite smooth divisor tail. The product costs only `exp(O(Y^θ log Y))`;
this slightly weaker elementary estimate suffices even when Y is a large log power. -/
theorem rankin {E D : Finset ℕ} {Y W θ : ℝ} (pr : ∀ q∈E,q.Prime) (bound : ∀ q∈E,(q:ℝ)≤Y)
    (y1 : 1≤Y) (wp : 0<W) (tp : 0<θ) (small : θ≤1/2)
    (rows : ∀ d∈D, d∈Nat.factoredNumbers E ∧ W≤(d:ℝ)) :
    ∑ d∈D, (d:ℝ)⁻¹ ≤ exp (4*Y^θ*(1+log Y)) / W^θ := by
  let f := powHom (θ-1)
  have smallp {q : ℕ} (hq : q.Prime) : f q ≤ 3/4 := by
    have b : (2:ℝ)≤q := by exact_mod_cast hq.two_le
    calc
      (q:ℝ)^(θ-1) ≤ (q:ℝ)^(-(1/2:ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (sqrt (q:ℝ))⁻¹ := by rw [rpow_neg (Nat.cast_nonneg _),sqrt_eq_rpow]
      _ ≤ 3/4 := by
        have h := sqrt_pos.mpr (Nat.cast_pos.mpr hq.pos); rw [inv_le_comm₀ h (by norm_num)]
        nlinarith only [sq_sqrt (Nat.cast_nonneg q),b,h]
  have fp (q : ℕ) : 0 ≤ f q := rpow_nonneg (Nat.cast_nonneg _) _
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=f) (fun {q} hq => by rw [norm_of_nonneg (fp q)]; linarith only [smallp hq]) E).2
  rw [filter_eq_self.mpr pr] at hs
  have budget : ∑ d∈D, f d ≤ ∏ q∈E,(1-f q)⁻¹ := by
    rw [← sum_subtype_of_mem f (fun d hd => (rows d hd).1)]; exact sum_le_hasSum _ (fun m _ => fp m) hs
  have hf (q : ℕ) (hq : q∈E) : f q ≤ Y^θ*(q:ℝ)⁻¹ := by
    change (q:ℝ)^(θ-1) ≤ _
    rw [rpow_sub_one (Nat.cast_ne_zero.mpr (pr q hq).ne_zero),div_eq_mul_inv]; gcongr; exact bound q hq
  have hsub : E⊆Icc 1 ⌊Y⌋₊ := fun q hq => mem_Icc.mpr ⟨(pr q hq).one_le,Nat.le_floor (bound q hq)⟩
  have hh : ∑ q∈E,(q:ℝ)⁻¹ ≤ 1+log Y := calc
    _ ≤ ∑ q∈Icc 1 ⌊Y⌋₊,(q:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = harmonic ⌊Y⌋₊ := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_floor_le_one_add_log _ y1
  have localb (q : ℕ) (hq : q∈E) : (1-f q)⁻¹ ≤ 1+4*f q := by
    have b := smallp (pr q hq); rw [inv_le_iff_one_le_mul₀ (by linarith : 0<1-f q)]
    nlinarith only [mul_le_mul_of_nonneg_right b (fp q)]
  apply (le_div_iff₀ (rpow_pos_of_pos wp _)).mpr
  rw [sum_mul]; calc
    _ ≤ ∑ d∈D, f d := sum_le_sum fun d hd => by
      have dp := wp.trans_le (rows d hd).2
      change _ ≤ (d:ℝ)^(θ-1); rw [rpow_sub_one dp.ne',div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow wp.le (rows d hd).2 tp.le) (inv_nonneg.mpr dp.le)
    _ ≤ _ := budget
    _ ≤ ∏ q∈E,(1+4*f q) := prod_le_prod (fun q hq => inv_nonneg.mpr (by linarith only [smallp (pr q hq)])) localb
    _ ≤ exp (∑ q∈E,4*f q) := prod_one_add_le_exp_sum E (fun q => mul_nonneg (by norm_num) (fp q))
    _ ≤ _ := by
      apply exp_le_exp.mpr; rw [← mul_sum,mul_assoc]; gcongr
      calc
        _ ≤ ∑ q∈E,Y^θ*(q:ℝ)⁻¹ := sum_le_sum hf
        _ ≤ _ := by rw [← mul_sum]; gcongr

end
end Erdos970.Research.Affine128
