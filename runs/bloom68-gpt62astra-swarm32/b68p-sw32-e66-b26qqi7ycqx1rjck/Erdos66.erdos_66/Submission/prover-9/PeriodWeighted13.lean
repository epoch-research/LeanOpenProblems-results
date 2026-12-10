import FormalConjecturesUtil

/-! # Weighted interval estimates for multiscale periodization -/

namespace Erdos66.PeriodWeighted
open Finset Function

/-- Sum over a period, starting at an arbitrary location. -/
theorem sum_period_from {f : ℕ → ℝ} {q : ℕ} (h : Periodic f q) (a : ℕ) :
    ∑ i ∈ range q, f (a+i) = ∑ i ∈ range q, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have H := (sum_range_succ' (fun i => f (a+i)) q).symm.trans (sum_range_succ _ _)
    simp only [Nat.add_zero, h a, ← Nat.add_assoc] at H
    simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (add_right_cancel H).trans ih

theorem sum_periods_from {f : ℕ → ℝ} {q : ℕ} (h : Periodic f q) (a k : ℕ) :
    ∑ i ∈ range (k*q), f (a+i) = (k : ℝ) * ∑ i ∈ range q, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp_rw [← Nat.add_assoc a, sum_period_from h]
    push_cast; ring

/-- The discrepancy in any interval against the mean is bounded by one period's mass,
independent of interval length. Nonnegativity is important here. -/
theorem prefix_err {f : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (h : Periodic f q)
    (hf : ∀ i, 0 ≤ f i) (a m : ℕ) :
    |∑ i ∈ range m, (f (a+i) - (∑ j ∈ range q, f j) / q)| ≤ ∑ j ∈ range q, f j := by
  let M := ∑ j ∈ range q, f j
  have hM : 0 ≤ M := sum_nonneg fun _ _ => hf _
  have htail : ∀ (b r : ℕ), r ≤ q → 0 ≤ ∑ i ∈ range r, f (b+i) ∧ ∑ i ∈ range r, f (b+i) ≤ M := by
    intro b r hr
    exact ⟨sum_nonneg (fun _ _ => hf _), (sum_le_sum_of_subset_of_nonneg (range_mono hr)
      fun _ _ _ => hf _).trans_eq (sum_period_from h b)⟩
  have hr := Nat.mod_lt m hq
  have hpair := htail (a+(m/q)*q) (m%q) hr.le
  rcases hpair with ⟨hlo, hhi⟩
  have hblock : (∑ i ∈ range m, f (a+i)) = ((m/q : ℕ) : ℝ)*M +
      ∑ i ∈ range (m%q), f ((a+(m/q)*q)+i) := by
    conv_lhs => rw [← Nat.div_add_mod' m q, sum_range_add, sum_periods_from h]
    simp only [add_assoc, M]
  have hdecomp : (m : ℝ)*(M/q) = ((m/q : ℕ) : ℝ)*M + ((m%q : ℕ):ℝ)*(M/q) := by
    have ee : ((m/q : ℕ):ℝ)*(q : ℝ) + ((m%q:ℕ):ℝ) = (m:ℝ) := by
      exact_mod_cast Nat.div_add_mod' m q
    nth_rw 1 [← ee]; have hq' : (q:ℝ) ≠ 0 := by positivity
    field_simp
  have ht0 : 0 ≤ ((m%q:ℕ):ℝ)*(M/q) := by positivity
  have ht1 : ((m%q:ℕ):ℝ)*(M/q) ≤ M := by
    have hq' : (q : ℝ) > 0 := by positivity
    calc ((m%q:ℕ):ℝ)*(M/q) ≤ (q:ℝ)*(M/q) := by gcongr
         _ = M := by field_simp
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  change |(∑ i ∈ range m, f (a+i)) - (m:ℝ)*(M/q)| ≤ M
  rw [hblock, hdecomp, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Weight a bounded-discrepancy sequence by a product of opposite monotonicities.
The hypotheses just concern the finite interval and its prefixes. -/
theorem weight_prefix_err (g u v : ℕ → ℝ) (m : ℕ) {M U V : ℝ}
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (herr : ∀ k ≤ m, |∑ i ∈ range k, g i| ≤ M)
    (hu : ∀ i < m, 0 ≤ u i ∧ u i ≤ U) (hv : ∀ i < m, 0 ≤ v i ∧ v i ≤ V)
    (hum : ∀ i, i+1 < m → u (i+1) ≤ u i) (hvm : ∀ i, i+1 < m → v i ≤ v (i+1)) :
    |∑ i ∈ range m, u i * v i * g i| ≤ 3*M*U*V := by
  cases m with
  | zero => simp; positivity
  | succ n =>
    let G := fun k => ∑ i ∈ range k, g i
    have hbp := sum_range_by_parts (fun i => u i*v i) g (n+1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hbp
    rw [hbp]
    have H (i : ℕ) (hi : i < n) :
        |(u (i+1)*v (i+1) - u i*v i)*G (i+1)| ≤
        M * (V*(u i-u (i+1)) + U*(v (i+1)-v i)) := by
      have hi0 : i < n+1 := by omega
      have hi1 : i+1 < n+1 := by omega
      have huv : u (i+1)*v (i+1) - u i*v i =
          u (i+1)*(v (i+1)-v i) - v i*(u i-u (i+1)) := by ring
      have hdu := sub_nonneg.mpr (hum i hi1)
      have hdv := sub_nonneg.mpr (hvm i hi1)
      have huvi : |u (i+1)*v (i+1) - u i*v i| ≤
          V*(u i-u (i+1)) + U*(v (i+1)-v i) := by
        rw [huv]
        have x := mul_nonneg (hu (i+1) hi1).1 hdv
        have y := mul_nonneg (hv i hi0).1 hdu
        have ha := mul_le_mul_of_nonneg_right (hu (i+1) hi1).2 hdv
        have hb := mul_le_mul_of_nonneg_right (hv i hi0).2 hdu
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, mul_comm M]
      exact mul_le_mul huvi (herr _ (by omega)) (abs_nonneg _) (by positivity)
    have hsum : |∑ i ∈ range n, (u (i+1)*v (i+1) - u i*v i)*G (i+1)| ≤ 2*M*U*V := by
      calc _ ≤ ∑ i ∈ range n, |(u (i+1)*v (i+1) - u i*v i)*G (i+1)| := abs_sum_le_sum_abs _ _
           _ ≤ ∑ i ∈ range n, M * (V*(u i-u (i+1)) + U*(v (i+1)-v i)) :=
               sum_le_sum fun i hi => H i (mem_range.mp hi)
           _ = M * (V*(u 0-u n)+U*(v n-v 0)) := by
                rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub, sum_range_sub']
           _ ≤ 2*M*U*V := by
                have ha : u 0-u n ≤ U := by linarith [(hu 0 (by omega)).2, (hu n (by omega)).1]
                have hb : v n-v 0 ≤ V := by linarith [(hv n (by omega)).2, (hv 0 (by omega)).1]
                calc _ ≤ M * (V*U + U*V) := by gcongr
                     _ = _ := by ring
    calc _ ≤ |u n*v n*G (n+1)| + |∑ i ∈ range n, (u (i+1)*v (i+1) - u i*v i)*G (i+1)| :=
              abs_sub _ _
         _ ≤ M*U*V + 2*M*U*V := add_le_add (by
           rw [abs_mul, abs_of_nonneg (mul_nonneg (hu n (by omega)).1 (hv n (by omega)).1)]
           calc _ ≤ U*V*M := by
                 exact mul_le_mul (mul_le_mul (hu n (by omega)).2 (hv n (by omega)).2
                   (hv n (by omega)).1 hU) (herr _ le_rfl) (abs_nonneg _) (mul_nonneg hU hV)
                _ = _ := by ring) hsum
         _ = _ := by ring

/-- Weighted version of the usual unweighted integer-period decomposition. -/
theorem weighted_period_approx {f : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (hp : Periodic f q)
    (hf : ∀ i, 0 ≤ f i) (a m : ℕ) (u v : ℕ → ℝ) {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : ∀ i < m, 0 ≤ u i ∧ u i ≤ U) (hv : ∀ i < m, 0 ≤ v i ∧ v i ≤ V)
    (hum : ∀ i, i+1 < m → u (i+1) ≤ u i) (hvm : ∀ i, i+1 < m → v i ≤ v (i+1)) :
    |(∑ i ∈ range m, u i * v i * f (a+i)) -
       (∑ j ∈ range q, f j)/q * (∑ i ∈ range m, u i * v i)| ≤
         3*(∑ j ∈ range q, f j)*U*V := by
  let M := ∑ j ∈ range q, f j
  have he := weight_prefix_err (fun i => f (a+i) - M/q) u v m (show 0 ≤ M from sum_nonneg fun _ _ => hf _) hU hV
    (fun k _ => prefix_err hq hp hf a k) hu hv hum hvm
  convert he using 2
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, M, mul_comm ((∑ j ∈ range q, f j)/q)]

end Erdos66.PeriodWeighted
