import Submission.QuotientSlots

/-! The large-gate capacity bounds, and the negligible diagonal on a graph
whose maximum degree is at most a fixed multiple of `√n`. -/
namespace E713.Prepare
open Finset SimpleGraph Filter Gate
noncomputable section

/-- Both the excess of the cap over `r` and the external allowance are lower
order than `r`. Only fixed numerical polynomials in `k` enter this step. -/
theorem eventually_gate_bounds {e : ℝ} (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 1 ≤ (r k : ℝ) ∧ (r k : ℝ) ≤ cap k ∧
      (cap k : ℝ) ≤ (1+e)*r k ∧ (extra k : ℝ) ≤ e*r k := by
  obtain ⟨A,hA⟩ := exists_nat_ge (400000/e)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 1] with k hk hk₁
  have big : 400000 ≤ e*(k : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ he).mp (hA.trans (Nat.cast_le.mpr hk))
  have unit : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have h24 : (k : ℝ)^2 ≤ (k : ℝ)^4 := pow_le_pow_right₀ unit (by decide)
  have h04 : (1 : ℝ) ≤ (k : ℝ)^4 := one_le_pow₀ unit
  have h56 : (k : ℝ)^5 ≤ (k : ℝ)^6 := pow_le_pow_right₀ unit (by decide)
  have capeq : (cap k : ℝ) = (r k : ℝ) + 249996*(k : ℝ)^4 + 101600*(k : ℝ)^2 + 139 := by
    rw [Quotient.cap_formula]; simp only [Quotient.testsz,padding,mainCount,mu,extra,r,u]; push_cast; ring
  have req : (r k : ℝ) = 200*(k : ℝ)^6 := by simp [r]
  have exeq : (extra k : ℝ) = 12*(k : ℝ)^4+64 := by simp [extra,u]
  have bound : 400000*(k : ℝ)^4 ≤ e*r k := by
    rw [req]; nlinarith only [mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (k : ℝ)^4),
      mul_le_mul_of_nonneg_left h56 he.le, mul_nonneg he.le (pow_nonneg (Nat.cast_nonneg k) 6)]
  exact ⟨hk₁,by rw [req]; linarith [one_le_pow₀ (n := 6) unit],
    by nlinarith only [capeq,sq_nonneg (k : ℝ),h04],
    by nlinarith only [capeq,bound,h24,h04], by linarith only [exeq,bound,h04]⟩

/-- Uniform over all hosts with the same `K`, for fixed positive `e`. -/
theorem eventually_arcs_small {K e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (∀ x, ((nb G x).card : ℝ) ≤ K*Real.sqrt n) →
      (arcs G : ℝ) ≤ e*n^2 := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (K/e)] with n hn G hd
  have hs : K ≤ e*Real.sqrt n := by simpa only [mul_comm] using (div_le_iff₀ he).mp hn
  have dx (x : Fin n) : ((nb G x).card : ℝ) ≤ e*n := calc
    _ ≤ K * Real.sqrt n := hd x
    _ ≤ (e*Real.sqrt n)*Real.sqrt n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = e*n := by rw [mul_assoc,Real.mul_self_sqrt (by positivity)]
  unfold arcs; push_cast
  simpa [sq, mul_comm, mul_left_comm, mul_assoc] using sum_le_sum (s := univ) fun x _ => dx x

end
end E713.Prepare
