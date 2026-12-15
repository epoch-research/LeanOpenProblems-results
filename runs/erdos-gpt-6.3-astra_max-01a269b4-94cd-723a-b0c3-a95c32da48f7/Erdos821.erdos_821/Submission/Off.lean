import Submission.Discrep

/-! The off-diagonal contribution to the dispersion energy. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

private def offRefAt (a : Frame) (N R c : ℕ) (α : ℕ → ℝ) (h : ℕ) :=
  ∑ n ∈ a.pool N, ∑ k ∈ a.pool N, tie R h n k * (α n * α k * (3*c:ℝ))

/-- Subtract the two moving prefixes. The interval has length `3*c*n*k`,
so the model denominator cancels for every pair in the pool. -/
private lemma off_base (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (D : Finset ℕ) (f : ℕ → ℝ) (hf : a.Tail N c D f) :
    |a.off N R H c α (a.val D f) -
      ∑ h ∈ Icc 1 H, a.base D f h * a.offRefAt N R c α h| ≤
    (H:ℝ) * (2 * ((R:ℝ)*c*N^2 / a.K^16000)) := by
  rw [off, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _h ∈ Icc 1 H, 2 * ((R:ℝ)*c*N^2 / a.K^16000) := by
      refine sum_le_sum fun h hh => ?_
      have hc : c ≤ 4*c := by omega
      have h₁ := slope s α ha D f hf h hh (4*c) (mem_Icc.mpr ⟨s.cp.trans hc, le_rfl⟩) hc
      have h₂ := slope s α ha D f hf h hh c (mem_Icc.mpr ⟨s.cp, hc⟩) le_rfl
      rw [two_mul]
      refine (le_of_eq ?_).trans ((abs_sub ..).trans (add_le_add h₁ h₂))
      congr 1
      rw [offRefAt, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun n hn => ?_
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hl : c*N^2 ≤ c*n*k := by
        rw [pow_two, ← mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left c (mem_Ico.mp (a.pool_dy N hn)).1)
          (mem_Ico.mp (a.pool_dy N hk)).1
      have hu := Nat.mul_le_mul_right k (Nat.mul_le_mul_right n hc)
      rw [← sum_Ico_consecutive _ hl hu, add_sub_cancel_left]
      simp only [discrepancy, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
        Nat.card_Ico, Nat.cast_sub hu, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_sub]
      congr 1
      have hn' := (a.pool_rough hn).1
      have hk' := (a.pool_rough hk).1
      field_simp
      ring
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- For fixed `h,r`, each index determines at most one partner in `n = k+h*r`. -/
private lemma tie_mass (I : Finset ℕ) (R h x : ℕ) (hh : 0 < h) :
    (∑ k ∈ I, tie R h x k) ≤ 2*(R:ℝ)^2 ∧ (∑ n ∈ I, tie R h n x) ≤ 2*(R:ℝ)^2 := by
  have hR : (∑ r ∈ dy R, (r:ℝ)) ≤ 2*(R:ℝ)^2 := calc
    _ ≤ ∑ _r ∈ dy R, 2*(R:ℝ) := sum_le_sum fun r hr => by exact_mod_cast (mem_Ico.mp hr).2.le
    _ = _ := by rw [sum_const, nsmul_eq_mul, dy_card]; ring
  simp only [tie_sum R h _ _ hh]
  constructor <;> rw [sum_comm] <;> refine le_trans (sum_le_sum fun r _ => ?_) hR
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
    norm_cast
    exact card_le_one.mpr fun i hi j hj =>
      Nat.add_right_cancel ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · rw [sum_ite_eq']
    split <;> simp

private lemma tie_abs (I : Finset ℕ) (R h : ℕ) (hh : 0 < h) (α : ℕ → ℝ) :
    (∑ n ∈ I, ∑ k ∈ I, tie R h n k * |α n * α k|) ≤
      2*(R:ℝ)^2 * ∑ n ∈ I, |α n|^2 := by
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  calc
    _ ≤ ∑ n ∈ I, ∑ k ∈ I, (tie R h n k * |α n|^2 + tie R h n k * |α k|^2) := by
      simp only [mul_sum]
      refine sum_le_sum fun n _ => sum_le_sum fun k _ => ?_
      rw [abs_mul, mul_left_comm, ← mul_assoc (2:ℝ), ← mul_add]
      exact mul_le_mul_of_nonneg_left (two_mul_le_add_sq _ _) (tie_bounds R h n k).1
    _ ≤ _ := by
      rw [two_mul]
      simp only [sum_add_distrib, mul_sum]
      refine add_le_add ?_ ?_
      · refine sum_le_sum fun n _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (tie_mass I R h n hh).1 (sq_nonneg _)
      · rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (tie_mass I R h k hh).2 (sq_nonneg _)

/-- Average the pole error against the uniformly bounded reference coefficient. -/
private lemma base_offRef (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (D : Finset ℕ) (f : ℕ → ℝ) (hf : a.Tail N c D f) :
    |(∑ h ∈ Icc 1 H, a.base D f h * a.offRefAt N R c α h) -
      (a.density D f 1)^2 * a.offRef N R H c α| ≤
    (H:ℝ)/a.K^3900 * (2*(R:ℝ)^2 * ((a.K:ℝ)^2 * (2*N*a.K)) * (2^2*c:ℝ)) := by
  have he : a.offRef N R H c α = ∑ h ∈ Icc 1 H, a.offRefAt N R c α h := rfl
  rw [he, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (base_sum s D f hf) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun h hh => ?_
  rw [← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have ht := (tie_abs (a.pool N) R h (mem_Icc.mp hh).1 α).trans
    (mul_le_mul_of_nonneg_left (small_sum a N s.nx α ha 2 (by decide)) (by positivity))
  have hc : 3*(c:ℝ) ≤ 2^2*c := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine le_trans ?_ (mul_le_mul ht hc (by positivity) (by positivity))
  rw [offRefAt, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (tie_bounds R h n k).1, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 3*c), ← mul_assoc]

theorem off_bound (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (D : Finset ℕ) (f : ℕ → ℝ) (hf : a.Tail N c D f) :
    |a.off N R H c α (a.val D f) - (a.density D f 1)^2 * a.offRef N R H c α| ≤
      scale N M / (a.K:ℝ)^2000 := by
  refine (abs_sub_le _ _ _).trans ((add_le_add (off_base s α ha D f hf)
    (base_offRef s α ha D f hf)).trans ?_)
  have hk := a.kr
  have hr : 0 < R := s.rp
  have hc : 0 < c := s.cp
  have hh := s.hp
  have hu : (H:ℝ) ≤ (a.K:ℝ)^12000 := by exact_mod_cast s.hhi
  rw [scale, s.nr, s.mr]
  push_cast
  refine le_trans ?_ (add_halves _).le
  exact add_le_add (by grow [a.k2, hu]) (by grow [a.k2])

end E821.Frame
