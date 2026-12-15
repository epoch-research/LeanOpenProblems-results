import Submission.Weights
import Submission.PrimeSeries

namespace Erdos1057

theorem fact_remainder_rough {n y p : ℕ} (hn : 8 ≤ n) (hy : n^12 ≤ y) (hp : 1 < p)
    (hu : p-1 ≤ (n^n)^2) :
    Rough (n^8) (remainderPart y.factorial p) := by
  have hp' : 0 < p-1 := Nat.sub_pos_of_lt hp
  have hr : 0 < remainderPart y.factorial p :=
    Nat.div_pos (Nat.le_of_dvd hp' (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hp')
  refine ⟨hr, fun q hq hd => ?_⟩
  by_contra! hsmall
  -- At most 2*n² copies of q can occur in p-1.
  have he : (p-1).factorization q ≤ 2*n^2 := by
    apply (Nat.pow_le_pow_iff_right hq.one_lt).mp
    calc
      _ ≤ p-1 := Nat.le_of_dvd hp' (Nat.ordProj_dvd ..)
      _ ≤ (n^n)^2 := hu
      _ ≤ ((q^n)^n)^2 := Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (Nat.lt_pow_self hq.one_lt).le n) 2
      _ = q^(2*n^2) := by rw [← pow_mul, ← pow_mul]; ring
  -- There is room in y! for that many blocks of length q.
  have hsize : 2*n^2*q ≤ y := by
    calc
      _ ≤ n^2*n^2*n^8 := Nat.mul_le_mul (Nat.mul_le_mul_right _
        ((show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) n))) hsmall
      _ = n^12 := by ring
      _ ≤ y := hy
  have hf : q.factorial^(2*n^2) ∣ (2*n^2*q).factorial := by
    simpa using Nat.prod_factorial_dvd_factorial_sum (Finset.range (2*n^2)) (fun _ => q)
  have hval : (p-1).factorization q ≤ y.factorial.factorization q := by
    refine he.trans ((hq.pow_dvd_iff_le_factorization (Nat.factorial_pos y).ne').mp ?_)
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hq.pos le_rfl) _).trans
      (hf.trans (Nat.factorial_dvd_factorial hsize))
  have hpos := hq.factorization_pos_of_dvd hr.ne' hd
  rw [remainderPart, Nat.factorization_div (Nat.gcd_dvd_left ..),
    Nat.factorization_gcd hp'.ne' (Nat.factorial_pos y).ne', Finsupp.tsub_apply,
    Finsupp.inf_apply, inf_eq_left.mpr hval, tsub_self] at hpos
  exact (lt_irrefl _ hpos)

theorem gcd_weight_lower {A n y p w k : ℕ} (hA : 2 ≤ A) (hn : 8 ≤ n) (hp : 1 < p)
    (hu : p ≤ n^(A*k*w)) (hd : remainderPart y.factorial p ≤ (n^(2*w))^2) :
    (n:ℝ)^(k*w) ≤ gcdWeight A y.factorial p * (2 * (n:ℝ)^(A*k*w) * (n:ℝ)^(4*w)) := by
  have hp' : 0 < (p : ℝ) := by positivity
  have hbound : (p : ℝ) ≤ 2 * (Nat.gcd (p-1) y.factorial : ℝ) * (n:ℝ)^(4*w) := by
    have hmul : Nat.gcd (p-1) y.factorial * remainderPart y.factorial p = p-1 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    norm_cast
    calc
      p ≤ 2 * (p-1) := by omega
      _ = 2 * Nat.gcd (p-1) y.factorial * remainderPart y.factorial p := by
        rw [mul_assoc, hmul]
      _ ≤ 2 * Nat.gcd (p-1) y.factorial * n^(4*w) := by
        apply Nat.mul_le_mul_left
        exact hd.trans_eq (by rw [← pow_mul]; ring)
  have hroot : ((n:ℝ)^(A*k*w)) ^ (1 / (A:ℝ)) = (n:ℝ)^(k*w) := by
    rw [show A*k*w = k*w*A by ring, pow_mul, one_div,
      Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  have hneg : 1 / (A:ℝ) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (show 1 ≤ A by omega)
  calc
    _ = ((n:ℝ)^(A*k*w)) ^ (1 / (A:ℝ) - 1) * (n:ℝ)^(A*k*w) := by
      rw [Real.rpow_sub_one (by positivity), div_mul_cancel₀ _ (by positivity), hroot]
    _ ≤ (p:ℝ) ^ (1 / (A:ℝ) - 1) * (n:ℝ)^(A*k*w) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hp' (by exact_mod_cast hu) hneg)
        (by positivity)
    _ = (p:ℝ) ^ (1 / (A:ℝ) - 2) * p * (n:ℝ)^(A*k*w) := by
      rw [show 1 / (A:ℝ) - 2 = 1 / (A:ℝ) - 1 - 1 by ring,
        Real.rpow_sub_one hp'.ne' (1 / (A:ℝ) - 1), div_mul_cancel₀ _ hp'.ne']
    _ ≤ (p:ℝ) ^ (1 / (A:ℝ) - 2) * (2 * (Nat.gcd (p-1) y.factorial : ℝ) * (n:ℝ)^(4*w)) *
        (n:ℝ)^(A*k*w) := by gcongr
    _ = _ := by unfold gcdWeight; ring

end Erdos1057
