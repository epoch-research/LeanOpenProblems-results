import Submission.Pieces

/-! Truncation of the mixed grid and the totient density of a rough modulus. -/
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

/-- For fixed `y`, the congruence makes `y` a unit and determines `r` modulo `n`.
The interval `dy R` contains at most one representative. -/
private lemma grid_fiber {n : ℕ} (hR : R ≤ n) (q y : ℕ) :
    #{r ∈ mult R q | n ∣ r*y+1} ≤ 1 := by
  refine card_le_one.mpr ?_
  intro r hr r' hr'
  simp only [mult, dy, mem_filter, mem_Ico] at hr hr'
  have hc : n.Coprime y := Nat.Coprime.of_dvd_left hr.2 (by simp)
  have hm : r ≡ r' [MOD n] := Nat.ModEq.cancel_right_of_coprime hc
    (Nat.ModEq.add_right_cancel' 1 (hr.2.modEq_zero_nat.trans hr'.2.zero_modEq_nat))
  exact le_antisymm (hm.le_of_lt_add (by omega)) (hm.symm.le_of_lt_add (by omega))

private lemma grid_range (s : a.Span N M R H c) {n : ℕ} (hn : n ∈ a.pool N) :
    4*c*n ≤ a.X^8 := by
  calc
    _ ≤ 4*M*(2*N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ s.leM)
      (mem_Ico.mp (a.pool_dy N hn)).2.le
    _ = 8*(N*M) := by ring
    _ ≤ a.X*a.X := Nat.mul_le_mul (le_trans (by decide) (a.kbig.trans a.kx)) s.hi
    _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right a.xpos (by decide)

theorem grid_error (s : a.Span N M R H c) (n : ℕ) (hn : n ∈ a.pool N) (q : ℕ) :
    |grid R c n q a.single - grid R c n q (a.blank {1})| ≤ (c:ℝ)*R/(a.K:ℝ)^90000 := by
  have hn₀ := (a.pool_rough hn).1
  have hdy := mem_Ico.mp (a.pool_dy N hn)
  have hs : Ico (c*n) (4*c*n) ⊆ Icc 1 (4*c*n) := fun y hy =>
    mem_Icc.mpr ⟨(Nat.mul_pos s.cp hn₀).trans_le (mem_Ico.mp hy).1, (mem_Ico.mp hy).2.le⟩
  calc
    _ = |∑ y ∈ Ico (c*n) (4*c*n), ∑ r ∈ mult R q with n ∣ r*y+1,
          (a.single y - a.blank {1} y)| := by
      simp only [grid, ← sum_sub_distrib]
      congr 1
      apply sum_comm'
      intro r y
      simp only [mem_filter, and_assoc, and_left_comm, and_comm]
    _ ≤ ∑ y ∈ Ico (c*n) (4*c*n), (a.K:ℝ)*tau y^4/2^a.t := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
      rw [sum_const, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Nat.cast_le_one.mpr
        (grid_fiber (s.leN.trans hdy.1) q y))).trans ?_
      exact a.blank_error {1} (by simp [a.large_one]) y (mem_Icc.mp (hs hy)).1
    _ ≤ (a.K:ℝ) * (((4*c*n:ℕ):ℝ) * a.K) / 2^a.t := by
      rw [← sum_div, ← mul_sum]
      gcongr
      refine le_trans ?_ (a.moments.sum _ (grid_range s hn) 4 (by decide))
      exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ ≤ _ := by
      have hR : 0 < R := s.rp
      have hc : 0 < c := s.cp
      have hk := a.kr
      have hnR : (n:ℝ) ≤ 2*(R:ℝ)*(a.K:ℝ)^12000 := by
        have hn' := hdy.2.le
        rw [s.nr, ← mul_assoc] at hn'
        exact_mod_cast hn'.trans (Nat.mul_le_mul_left _ s.hhi)
      have ht : (a.K:ℝ)^200000 ≤ 2^a.t := by exact_mod_cast a.kt
      push_cast
      rw [show (4:ℝ) = 2^2 by norm_num]
      grow [a.k2, hnR, ht]

/-- Inserting one Euler factor increases the loss by at most its reciprocal prime. -/
private lemma prod_loss (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    1 - ∏ p ∈ S, (1 - (p:ℝ)⁻¹) ≤ ∑ p ∈ S, (p:ℝ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hs : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hprod : (∏ q ∈ S, (1 - (q:ℝ)⁻¹)) ≤ 1 :=
      prod_le_one (fun q hq => sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (hs q hq))))
        fun _ _ => sub_le_self _ (by positivity)
    rw [prod_insert hp, sum_insert hp, sub_mul, one_mul, sub_sub_eq_add_sub,
      add_comm 1, add_sub_assoc]
    exact add_le_add (mul_le_of_le_one_right (by positivity) hprod) (ih hs)

theorem tot_error (s : a.Span N M R H c) (n : ℕ) (hn : n ∈ a.pool N) :
    |(n.totient:ℝ)/n - 1| ≤ 1/(a.K:ℝ)^90000 := by
  obtain ⟨hn₀, hrough⟩ := a.pool_rough hn
  have hnX : n ≤ a.X^8 := by
    refine le_trans ?_ (grid_range s hn)
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) s.cp)
  have ht : (n.totient:ℝ)/n ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (Nat.totient_le n))
  have hfac : (n.totient:ℝ) = (n:ℝ) * ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht), hfac, mul_div_cancel_left₀ _ (by positivity)]
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (p:ℝ)⁻¹ :=
      prod_loss _ fun _ hp => Nat.pos_of_mem_primeFactors hp
    _ ≤ ∑ _p ∈ n.primeFactors, (a.Y:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => inv_anti₀ (Nat.cast_pos.mpr a.ypos) ?_
      have h : a.Y < p := lt_of_not_ge fun h =>
        hrough p (Nat.prime_of_mem_primeFactors hp) h (Nat.dvd_of_mem_primeFactors hp)
      exact Nat.cast_le.mpr h.le
    _ ≤ (a.K:ℝ) * (a.Y:ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.card_factors hn₀ hnX)) (by positivity)
    _ ≤ _ := by
      have hk := a.kr
      have hy := a.ypos
      have hky : (a.K:ℝ)^200000 ≤ a.Y := by exact_mod_cast a.kle
      grow [a.k2, hky]

end E821.Frame
