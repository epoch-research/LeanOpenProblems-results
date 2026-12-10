import Submission.ScalarRadix

/-! Uniform exclusion of short relations for the signed Horner row. -/

namespace E1.Scalar

open Matrix
open scoped BigOperators

/-- If the input digits are at most `A*q`, the extra unit in each radix covers
    the previous carry. No sign restriction on the Smith factors is needed. -/
private lemma bound_carries {m : ℕ} {q t A : ℤ} (ht : 0 < t) (hqt : q+1 ≤ t) (hA : 0 ≤ A)
    {d y : Fin m → ℤ} (hd : ∀ i, d i ≠ 0) (hy : ∀ i, |y i| ≤ A*q)
    {c : Fin (m+1) → ℤ} (hc : c 0 = 0)
    (rec : ∀ i : Fin m, c i.castSucc = y i + t * d i * c i.succ) : ∀ j, |c j| ≤ A := by
  apply Fin.induction
  · simpa [hc] using hA
  · intro i ih
    apply le_of_mul_le_mul_left _ ht
    calc t * |c i.succ| ≤ (t * |d i|) * |c i.succ| :=
           mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht.le (Int.one_le_abs (hd i)))
             (abs_nonneg _)
         _ = |t * d i * c i.succ| := by simp only [abs_mul, abs_of_pos ht]
         _ = |c i.castSucc - y i| := by rw [rec i]; abel_nf
         _ ≤ |c i.castSucc| + |y i| := abs_sub ..
         _ ≤ A + A * q := add_le_add ih (hy i)
         _ = (q+1) * A := by ring
         _ ≤ t * A := mul_le_mul_of_nonneg_right hqt hA

/-- `E` is fixed before `q` is chosen. A short integer relation splits as a
    multiple of a lattice vector plus the restored vector of bounded carries. -/
lemma kernel_offset {m : ℕ} (U : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ))
    (d : Fin m → ℤ) (hd : ∀ i, d i ≠ 0)
    (gap : ∀ z : Fin m → ℤ, (∀ i, |U (fun j => d j * z j) i| ≤ 1) →
      |∑ i, U (fun j => d j * z j) i| ≤ 1 → z = 0) :
    ∃ E : ℤ, ∀ q : ℤ, 0 < q → ∀ x : Fin (m+1) → ℤ,
      functional U d (q+E) x = 0 → (∀ i, |x i| < 2*q) → x = 0 := by
  obtain ⟨C, hC, hDigits⟩ := map_bound (digits U)
  obtain ⟨D, hD, hRestore⟩ := map_bound (restore U)
  let A := 2 * C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let E := D * A + 1
  have hE : 1 ≤ E := by dsimp [E]; linarith [mul_nonneg hD hA]
  refine ⟨E, ?_⟩
  intro q hq x hf hx
  let t := q+E
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨c, hc, hl, rec⟩ := horner_carries t d (digits U x) (∑ i, x i)
  have h0 : c 0 = 0 := hc.trans ((functional_apply U d t x).symm.trans hf)
  have hy (i : Fin m) : |digits U x i| ≤ A*q := by
    calc |digits U x i| ≤ C*(2*q) := hDigits x (2*q) (by positivity) (fun j => (hx j).le) i
         _ = A*q := by dsimp [A]; ring
  have hb : ∀ j, |c j| ≤ A := bound_carries ht (by dsimp [t]; omega) hA hd hy h0 rec
  let z := fun i : Fin m => -c i.succ
  let v : Fin (m+1) → ℤ := Fin.snoc (fun j => d j * z j) 0
  have hcut : cut v = fun j => d j * z j := by
    funext j; simp [cut, v, Fin.snoc_castSucc]
  have hvlast : v (Fin.last m) = 0 := Fin.snoc_last ..
  have hrep : restore U (t • v + c) = x := by
    apply restore_eq
    · funext i
      change t * v i.castSucc + c i.castSucc = digits U x i
      rw [rec i, show v i.castSucc = d i * z i from congrFun hcut i]
      dsimp only [z]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, hvlast, smul_zero, zero_add, hl]
  rw [map_add, map_smul] at hrep
  have hsmall (i : Fin (m+1)) : |restore U v i| ≤ 1 := by
    have hrep_i : t * restore U v i + restore U c i = x i := congrFun hrep i
    have he : |restore U c i| ≤ D * A := hRestore c A hA hb i
    have hh : t * |restore U v i| < t * 2 := by
      calc t * |restore U v i| = |t * restore U v i| := by rw [abs_mul, abs_of_pos ht]
           _ = |x i - restore U c i| := by rw [← hrep_i, add_sub_cancel_right]
           _ ≤ |x i| + |restore U c i| := abs_sub ..
           _ < 2*q + D*A := add_lt_add_of_lt_of_le (hx i) he
           _ ≤ t * 2 := by dsimp [t, E]; linarith [mul_nonneg hD hA]
    have := lt_of_mul_lt_mul_left hh ht.le
    omega
  have hz : z = 0 := gap z
    (fun i => by simpa only [restore_castSucc, hcut] using hsmall i.castSucc)
    (by simpa only [restore_last, hcut, hvlast, zero_sub, abs_neg] using hsmall (Fin.last m))
  have hc0 : c = 0 := by
    funext j
    refine Fin.cases h0 (fun i => ?_) j
    exact neg_eq_zero.mp (congrFun hz i)
  have hv0 : v = 0 := by
    funext i
    refine Fin.lastCases hvlast (fun j => ?_) i
    simp [v, hz, Fin.snoc_castSucc]
  simpa only [hc0, hv0, map_zero, smul_zero, zero_add] using hrep.symm

end E1.Scalar
