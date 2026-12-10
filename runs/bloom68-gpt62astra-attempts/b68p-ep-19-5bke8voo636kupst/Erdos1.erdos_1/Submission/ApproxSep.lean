import Submission.NormalKernel

/-! # Separation for integral perturbations of dilates of a separating matrix -/

namespace E1

open Matrix
open scoped BigOperators Matrix

/-- A natural upper bound for the absolute row sums controls every coordinate of `M *ᵥ y`. -/
private lemma exists_mulVec_bound {ι : Type*} [Fintype ι] [Nonempty ι] (M : Matrix ι ι ℚ) :
    ∃ H : ℕ, ∀ (y : ι → ℚ) (p : ι), (∀ j, |y j| ≤ |y p|) →
      ∀ i, |(M *ᵥ y) i| ≤ (H : ℚ) * |y p| := by
  obtain ⟨r, hr⟩ := Finite.exists_max (fun i => ∑ j, |M i j|)
  obtain ⟨H, hH⟩ := exists_nat_ge (∑ j, |M r j|)
  refine ⟨H, fun y p hp i => ?_⟩
  calc
    |(M *ᵥ y) i| ≤ ∑ j, |M i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * |y p| := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hp j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * |y p| := (Finset.sum_mul ..).symm
    _ ≤ (H : ℚ) * |y p| := mul_le_mul_of_nonneg_right ((hr i).trans hH) (abs_nonneg _)

private lemma scale_bound (n q H : ℕ) (hq : 0 < q) :
    n + H ≤ (n / q + H + 1) * q := by
  calc
    n + H ≤ (n / q * q + q) + H * q :=
      Nat.add_le_add (Nat.lt_div_mul_add hq).le (Nat.le_mul_of_pos_right H hq)
    _ = _ := by ring

/-- One additive offset in the dilation suffices to exclude short normal relations at every scale. -/
theorem approx_sep {d : ℕ} (T : Matrix (Fin (d+1)) (Fin d) ℚ)
    (hsep : ∀ z : Fin d → ℤ, (∀ i, |(T *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0)
    (L : Matrix (Fin d) (Fin (d+1)) ℚ) (hL : L * T = 1)
    (A F : Matrix (Fin (d+1)) (Fin d) ℤ) (q : ℕ) (hq : 0 < q)
    (hA : ∀ i j, (A i j : ℚ) = (q : ℚ) * T i j)
    (hF : ∀ t : ℕ, ∃ J : Matrix (Fin d) (Fin (d+1)) ℤ, J * (t • A + F) = 1) :
    ∃ H : ℕ, ∀ k : ℕ, NoShort (normal (((2^k / q + H + 1) : ℕ) • A + F)) (2^k) := by
  let FQ := F.map (fun a => (a : ℚ))
  let M := FQ * L
  obtain ⟨H, hH⟩ := exists_mulVec_bound M
  refine ⟨H, ?_⟩
  intro k
  let n : ℕ := 2 ^ k
  let t := n / q + H + 1
  change NoShort (normal (t • A + F)) n
  intro z hz hshort
  obtain ⟨J, hJ⟩ := hF t
  let x := J *ᵥ z
  have hx : (t • A + F) *ᵥ x = z := normal_kernel hJ z hz
  by_cases hx0 : x = 0
  · simpa only [hx0, mulVec_zero] using hx.symm
  let xQ : Fin d → ℚ := fun j => x j
  let y := T *ᵥ xQ
  obtain ⟨p, hp⟩ := Finite.exists_max (fun i => |y i|)
  have h1 : 1 ≤ |y p| := le_of_not_gt fun h => hx0 (hsep x fun i => (hp i).trans_lt h)
  -- Recover `xQ` as `L *ᵥ y`, so the error in the scaled vector is `M *ᵥ y`.
  have he : M *ᵥ y = FQ *ᵥ xQ := by
    simp only [M, y, mulVec_mulVec, Matrix.mul_assoc, hL, Matrix.mul_one]
  have hzp : (z p : ℚ) = (t : ℚ) * q * y p + (M *ᵥ y) p := by
    rw [← hx, he, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, mulVec_apply_eq_sum, Int.cast_sum, hA, FQ, xQ, y, Matrix.map_apply,
      Finset.mul_sum, mul_assoc]
  have htri := abs_sub_abs_le_abs_add ((t : ℚ) * q * y p) ((M *ᵥ y) p)
  rw [← hzp, abs_mul, abs_of_nonneg (show 0 ≤ (t : ℚ) * q by positivity)] at htri
  have ht : (n : ℚ) ≤ (t : ℚ) * q - H := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast scale_bound n q H hq
  have hzshort : |(z p : ℚ)| < (n : ℚ) := by exact_mod_cast hshort p
  exfalso
  apply hzshort.not_ge
  calc
    (n : ℚ) ≤ (n : ℚ) * |y p| := le_mul_of_one_le_right (Nat.cast_nonneg n) h1
    _ ≤ ((t : ℚ) * q - H) * |y p| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    _ ≤ |(z p : ℚ)| := by
      rw [sub_mul]
      exact (sub_le_sub_left (hH y p hp p) _).trans htri

end E1
