import Submission.Logarithmic

/-!
# Polylogarithmic lower bounds for representation counts

We use `Erdos322Cubic.representationCount`, the number of ordered positive
representations by `k` positive `k`th powers. Coprime moduli multiply the
modular lower bounds from `Submission.Unbounded`. The bounded pigeonhole
argument from `Submission.Logarithmic` then controls the height of a witness.

This file concerns only polylogarithmic lower bounds. It does not assert the
positive-power bound `n^c` in the full Erdős problem 322.
-/

namespace Erdos322Polylogarithmic

open Erdos322Cubic Erdos322Unbounded Erdos322Logarithmic

/-- Coordinatewise CRT injects pairs of zero-sum tuples into zero-sum tuples
modulo the product. No primality assumption is needed. -/
theorem modular_count_mul_le {k m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    Fintype.card (ModularTuple k m) * Fintype.card (ModularTuple k n) ≤
      Fintype.card (ModularTuple k (m * n)) := by
  classical
  let v (x : ModularTuple k m × ModularTuple k n) (i : Fin k) :=
    Nat.chineseRemainder hcop (x.1.val i : ℕ) (x.2.val i : ℕ)
  let f (x : ModularTuple k m × ModularTuple k n) : ModularTuple k (m * n) :=
    ⟨fun i ↦ ⟨(v x i).val,
      Nat.chineseRemainder_lt_mul hcop _ _ hm.ne' hn.ne'⟩, by
      apply hcop.mul_dvd_of_dvd_of_dvd
      · apply Nat.modEq_zero_iff_dvd.mp
        exact (Nat.ModEq.sum fun i _ ↦ ((v x i).property.1).pow k).trans
          x.1.property.modEq_zero_nat
      · apply Nat.modEq_zero_iff_dvd.mp
        exact (Nat.ModEq.sum fun i _ ↦ ((v x i).property.2).pow k).trans
          x.2.property.modEq_zero_nat⟩
  have hf : Function.Injective f := by
    intro x y h
    have he (i : Fin k) : (v x i).val = (v y i).val :=
      congrArg (fun z : ModularTuple k (m * n) ↦ (z.val i).val) h
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      have hc := ((v x i).property.1).symm
      rw [he i] at hc
      exact (hc.trans (v y i).property.1).eq_of_lt_of_lt
        (x.1.val i).isLt (y.1.val i).isLt
    · apply Subtype.ext
      funext i
      apply Fin.ext
      have hc := ((v x i).property.2).symm
      rw [he i] at hc
      exact (hc.trans (v y i).property.2).eq_of_lt_of_lt
        (x.2.val i).isLt (y.2.val i).isLt
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f hf

/-- Given the old product `M`, the modulus `((d+2)*M)^(d+2)+1`
is coprime to both `M` and `d+2`. Its seed is `(1,(d+2)*M,0,...)`.
The modulus is not required to be prime. -/
theorem exists_coprime_modulus_growth (d M : ℕ) (hM : 0 < M) :
    ∃ m : ℕ, 1 < m ∧ M.Coprime m ∧ ∀ t : ℕ,
      (t + 1) * m ^ ((d + 1) * ((d + 2) * t + (d + 1))) ≤
        Fintype.card (ModularTuple (d + 2) (m ^ ((d + 2) * (t + 1)))) := by
  let B := (d + 2) * M
  let m := B ^ (d + 2) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hm : 1 < m := by dsimp [m]; have := pow_pos hB (d + 2); omega
  have hcop : M.Coprime m := by
    apply (Nat.coprime_add_iff_right
      ((dvd_mul_left M (d + 2)).trans (dvd_pow_self B (by omega)))).mpr
    simp
  have hkm : (d + 2).Coprime m := by
    apply (Nat.coprime_add_iff_right
      ((dvd_mul_right (d + 2) M).trans (dvd_pow_self B (by omega)))).mpr
    simp
  let b : Fin (d + 1) → ℕ := Fin.cons B (fun _ ↦ 0)
  have hb : ∀ i, b i < m := by
    intro i
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · change B < B ^ (d + 2) + 1
      exact Nat.lt_succ_of_le (Nat.le_self_pow (by omega) _)
    · change 0 < m
      omega
  have hseed : m ∣ 1 + ∑ i, b i ^ (d + 2) := by
    have hs : ∑ i, b i ^ (d + 2) = B ^ (d + 2) := by
      simp [b, Fin.sum_univ_succ]
    rw [hs, add_comm 1]
  exact ⟨m, hm, hcop, fun t ↦ modular_count_growth hm hkm b hb hseed t⟩

/-- Products of successively coprime moduli give any fixed polynomial growth
in the number of lifting blocks. The denominator in the density is `M^(d+1)`;
this statement avoids division by writing the bound with natural powers. -/
theorem exists_modular_count_polynomial (d A : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ t : ℕ,
      (t + 1) ^ A * M ^ ((d + 1) * ((d + 2) * t + (d + 1))) ≤
        Fintype.card (ModularTuple (d + 2) (M ^ ((d + 2) * (t + 1)))) := by
  induction A with
  | zero =>
      refine ⟨1, by decide, ?_⟩
      intro t
      simp [ModularTuple]
  | succ A ih =>
      obtain ⟨M, hM, hgrowth⟩ := ih
      obtain ⟨m, hm, hcop, hgrowth'⟩ := exists_coprime_modulus_growth d M hM
      refine ⟨M * m, by positivity, ?_⟩
      intro t
      calc
        (t + 1) ^ (A + 1) * (M * m) ^ ((d + 1) * ((d + 2) * t + (d + 1))) =
            ((t + 1) ^ A * M ^ ((d + 1) * ((d + 2) * t + (d + 1)))) *
              ((t + 1) * m ^ ((d + 1) * ((d + 2) * t + (d + 1)))) := by
          rw [pow_succ, mul_pow]
          ring
        _ ≤ Fintype.card (ModularTuple (d + 2) (M ^ ((d + 2) * (t + 1)))) *
              Fintype.card (ModularTuple (d + 2) (m ^ ((d + 2) * (t + 1)))) :=
          Nat.mul_le_mul (hgrowth t) (hgrowth' t)
        _ ≤ Fintype.card (ModularTuple (d + 2)
              ((M * m) ^ ((d + 2) * (t + 1)))) := by
          rw [mul_pow]
          exact modular_count_mul_le (pow_pos hM _) (pow_pos (by omega) _)
            (hcop.pow _ _)

/-- The polynomial modular bound gives a witness with more than `R^A`
representations, at a height whose logarithm is affine in `R`. -/
theorem bounded_count_of_modular_polynomial {d A M : ℕ} (hM : 0 < M) (hA : 0 < A)
    (hgrowth : ∀ t : ℕ,
      (t + 1) ^ A * M ^ ((d + 1) * ((d + 2) * t + (d + 1))) ≤
        Fintype.card (ModularTuple (d + 2) (M ^ ((d + 2) * (t + 1))))) (R : ℕ) :
    let C := (d + 2) * 2 ^ (d + 2) * M ^ (d + 1)
    let q := M ^ ((d + 2) * (C * R + 1))
    ∃ n, q ≤ n ∧ n ≤ (d + 2) * 2 ^ (d + 2) * q ^ (d + 2) ∧
      R ^ A < representationCount (d + 2) n := by
  let C := (d + 2) * 2 ^ (d + 2) * M ^ (d + 1)
  let t := C * R
  let q := M ^ ((d + 2) * (t + 1))
  have he : q ^ (d + 1) =
      M ^ (d + 1) * M ^ ((d + 1) * ((d + 2) * t + (d + 1))) := by
    dsimp [q]
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hpoly : C * R ^ A < (t + 1) ^ A := by
    calc
      C * R ^ A ≤ C ^ A * R ^ A :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow hA.ne' C)
      _ = t ^ A := (mul_pow C R A).symm
      _ < (t + 1) ^ A :=
        pow_lt_pow_left₀ (Nat.lt_succ_self t) (Nat.zero_le t) hA.ne'
  apply large_modular_count_forces_count_bounded (d := d + 1) (q := q) (pow_pos hM _)
  calc
    ((d + 1 + 1) * 2 ^ (d + 1 + 1) * q ^ (d + 1)) * R ^ A =
        (C * R ^ A) * M ^ ((d + 1) * ((d + 2) * t + (d + 1))) := by
      rw [he]
      dsimp [C]
      ring
    _ < (t + 1) ^ A * M ^ ((d + 1) * ((d + 2) * t + (d + 1))) :=
      Nat.mul_lt_mul_of_pos_right hpoly (pow_pos hM _)
    _ ≤ Fintype.card (ModularTuple (d + 2) q) := hgrowth t

/-- An extra power of `R` absorbs the fixed affine height constants. Choosing
`R` also above all counts up to an arbitrary cutoff proves infinitude.
This includes `A = 0` without a separate case. -/
theorem polylogarithmic_infinite_of_affine_bound {k A : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ R : ℕ, ∃ n : ℕ, 0 < n ∧ R ^ (A + 1) < representationCount k n ∧
      Real.log (n : ℝ) ≤ α * (R : ℝ) + β) :
    {n : ℕ | (Real.log (n : ℝ)) ^ A < (representationCount k n : ℝ)}.Infinite := by
  let D := α + β + 1
  have hD : 0 < D := by dsimp [D]; linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (D ^ A)
  apply Set.infinite_of_forall_exists_gt
  intro M
  let R := r + 1 + ∑ i ∈ Finset.range (M + 1), representationCount k i
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hrR : (r : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (show r ≤ R by dsimp [R]; omega)
  have hDR : D ^ A ≤ (R : ℝ) := hr.le.trans hrR
  obtain ⟨n, hn, hcount, hlog⟩ := h R
  refine ⟨n, ?_, ?_⟩
  · have hlog0 : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hn))
    have hlogR : Real.log (n : ℝ) ≤ D * (R : ℝ) := by
      have hβR : β ≤ β * (R : ℝ) := le_mul_of_one_le_right hβ hRreal
      dsimp [D]
      nlinarith
    calc
      (Real.log (n : ℝ)) ^ A ≤ (D * (R : ℝ)) ^ A :=
        pow_le_pow_left₀ hlog0 hlogR A
      _ = D ^ A * (R : ℝ) ^ A := mul_pow _ _ _
      _ ≤ (R : ℝ) * (R : ℝ) ^ A :=
        mul_le_mul_of_nonneg_right hDR (pow_nonneg (Nat.cast_nonneg R) A)
      _ = (R : ℝ) ^ (A + 1) := by rw [pow_succ]; ring
      _ < (representationCount k n : ℝ) := by exact_mod_cast hcount
  · by_contra! hnM
    have hle : representationCount k n ≤
        ∑ i ∈ Finset.range (M + 1), representationCount k i :=
      Finset.single_le_sum (f := representationCount k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hRcount := (Nat.le_self_pow (by omega : A + 1 ≠ 0) R).trans_lt hcount
    dsimp [R] at hRcount
    omega

/-- For every `k ≥ 2` and every natural exponent `A`, infinitely many `n`
have more than `(log n)^A` ordered positive representations by `k` positive
`k`th powers. This is only a polylogarithmic, not a positive-power, bound. -/
theorem representationCount_gt_log_pow_infinite (k : ℕ) (hk : 2 ≤ k) (A : ℕ) :
    {n : ℕ | (Real.log (n : ℝ)) ^ A < (representationCount k n : ℝ)}.Infinite := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  obtain ⟨M, hM, hgrowth⟩ := exists_modular_count_polynomial d (A + 1)
  let C := (d + 2) * 2 ^ (d + 2) * M ^ (d + 1)
  let α : ℝ := ((d + 2 : ℕ) : ℝ) ^ 2 * (C : ℝ) * Real.log (M : ℝ)
  let β : ℝ := Real.log (((d + 2) * 2 ^ (d + 2) : ℕ) : ℝ) +
    ((d + 2 : ℕ) : ℝ) ^ 2 * Real.log (M : ℝ)
  have hlogM : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hM))
  have hlogK : 0 ≤ Real.log (((d + 2) * 2 ^ (d + 2) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.succ_le_of_lt (by positivity : 0 < (d + 2) * 2 ^ (d + 2)))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  apply polylogarithmic_infinite_of_affine_bound hα hβ
  intro R
  obtain ⟨n, hlo, hhi, hcount⟩ :=
    bounded_count_of_modular_polynomial hM (by omega : 0 < A + 1) hgrowth R
  have hn : 0 < n := (pow_pos hM _).trans_le hlo
  exact ⟨n, hn, hcount, log_le_of_bounded (by omega) hM hn hhi⟩

/-- The requested weaker form, with a positive coefficient; in fact `c = 1`
works for each fixed exponent. -/
theorem representationCount_polylogarithmic_infinite (k : ℕ) (hk : 2 ≤ k) (A : ℕ) :
    ∃ c > (0 : ℝ),
      {n : ℕ | c * (Real.log (n : ℝ)) ^ A < (representationCount k n : ℝ)}.Infinite := by
  refine ⟨1, by norm_num, ?_⟩
  simpa only [one_mul] using representationCount_gt_log_pow_infinite k hk A

/-- The all-`k`, all-natural-exponent polylogarithmic conclusion, using exactly
the original ordered positive representation count. -/
theorem all_k_polylogarithmic :
    ∀ k : ℕ, 2 ≤ k → ∀ A : ℕ, ∃ c > (0 : ℝ),
      {n : ℕ | c * (Real.log (n : ℝ)) ^ A < (representationCount k n : ℝ)}.Infinite := by
  intro k hk A
  exact representationCount_polylogarithmic_infinite k hk A

end Erdos322Polylogarithmic
