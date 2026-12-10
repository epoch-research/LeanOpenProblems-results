import Submission.Perturbation

/-! A guard for all dyadic radices, with a single additive offset in the scale. -/

namespace DSS

open Matrix

/-- Column `j` of the perturbation contributes column `j.succ` of `V` to the error. -/
private lemma mul_pert_entry {n : ℕ} (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (H : Matrix (Fin (n + 1)) (Fin n) ℤ) (t : ℤ) (i : Fin (n + 1)) (j : Fin n) :
    (V * pert H t) i j = t * (V * H) i j + V i j.succ := by
  simp [mul_apply, pert, mul_add, mul_ite, mul_left_comm, Finset.sum_add_distrib, Finset.mul_sum]

/-- Bound a row of `B *ᵥ x` at a maximal coordinate of `|x|`. The bound on the
absolute row sums depends only on `B`. -/
private lemma exists_row_bound {ι : Type*} [Fintype ι] [Nonempty ι] (B : Matrix ι ι ℚ) :
    ∃ L : ℕ, ∀ (x : ι → ℚ) (i : ι), (∀ j, |x j| ≤ |x i|) →
      |(B *ᵥ x) i| ≤ (L : ℚ) * |x i| := by
  obtain ⟨r, hr⟩ := Finite.exists_max (fun r => ∑ j, |B r j|)
  obtain ⟨L, hL⟩ := exists_nat_ge (∑ j, |B r j|)
  refine ⟨L, fun x i hi => ?_⟩
  calc
    |(B *ᵥ x) i| ≤ ∑ j, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B i j| * |x i| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j) (abs_nonneg _)
    _ = (∑ j, |B i j|) * |x i| := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hr i).trans hL) (abs_nonneg _)

/-- The extra `1` in the offset compensates for rounding `2^k / h` down. -/
private lemma radix_le_scale {h : ℕ} (hh : 0 < h) (L k : ℕ) :
    (2 : ℚ) ^ k + L ≤ (factor h (L + 1) k : ℚ) * h := by
  have bound : 2 ^ k + L ≤ (2 ^ k / h + (L + 1)) * h := calc
    2 ^ k + L ≤ h * (2 ^ k / h + 1) + L * h :=
      Nat.add_le_add (Nat.lt_mul_div_succ _ hh).le (Nat.le_mul_of_pos_right _ hh)
    _ = _ := by ring
  unfold factor
  exact_mod_cast bound

private lemma abs_lt_one_of_small {q L s a e : ℚ} (hq : 0 < q) (hs : q + L ≤ s)
    (he : |e| ≤ L * |a|) (hout : |s * a + e| < q) : |a| < 1 := by
  have h : q * |a| < q := calc
    q * |a| ≤ (s - L) * |a| := mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hs) (abs_nonneg _)
    _ ≤ |s * a| - |e| := by
      rw [sub_mul, abs_mul]
      exact sub_le_sub (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) he
    _ ≤ |s * a + e| := abs_sub_abs_le_abs_add _ _
    _ < q := hout
  exact (mul_lt_mul_iff_right₀ hq).mp (by simpa using h : q * |a| < q * 1)

/-- A single offset in the perturbation factor preserves the guard at every radix `2^k`. -/
theorem perturbed_guard {n : ℕ} (P : Pack (Fin (n + 1))) (hp : P.p = Fin.last n)
    (h : ℕ) (hh : 0 < h) (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (H : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (heq : ∀ i j, (((V * H) i j : ℤ) : ℚ) = (h : ℚ) * P.M i j.castSucc) :
    ∃ c : ℕ, ∀ (k : ℕ) (v : Fin n → ℤ),
      (∀ i, |((V * pert H (factor h c k)) *ᵥ v) i| < (2 : ℤ) ^ k) → v = 0 := by
  -- Append a zero column to the error and express its input in the `P.M` coordinates.
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    of fun i => Fin.snoc (fun j : Fin n => (V i j.succ : ℚ)) 0
  let B := E * P.M⁻¹
  obtain ⟨L, hL⟩ := exists_row_bound B
  refine ⟨L + 1, ?_⟩
  intro k v hv
  let t := factor h (L + 1) k
  let z : Fin (n + 1) → ℤ := Fin.snoc v 0
  let zq := fun j => (z j : ℚ)
  let x := P.M *ᵥ zq
  have herror : B *ᵥ x = E *ᵥ zq := by
    dsimp only [B, x]
    rw [mulVec_mulVec, P.M.nonsing_inv_mul_cancel_right E (isUnit_iff_ne_zero.mpr P.det_ne)]
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => |x j|)
  have hout : |(t : ℚ) * h * x i + (B *ᵥ x) i| < (2 : ℚ) ^ k := by
    have hid : (((V * pert H t) *ᵥ v) i : ℚ) = (t : ℚ) * h * x i + (B *ᵥ x) i := by
      rw [herror]
      simp only [mulVec, dotProduct, mul_pert_entry, x, zq, z, E, of_apply,
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Int.cast_zero, mul_zero, add_zero,
        Int.cast_sum, Int.cast_mul, Int.cast_add, heq, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    rw [← hid]
    exact_mod_cast hv i
  have hsmall := abs_lt_one_of_small (pow_pos (by norm_num : (0 : ℚ) < 2) k)
    (radix_le_scale hh L k) (hL x i hi) hout
  have hz := P.guard z (by simp [z, hp]) (fun j => (hi j).trans_lt hsmall)
  funext j
  simpa [z] using congrFun hz j.castSucc

end DSS
