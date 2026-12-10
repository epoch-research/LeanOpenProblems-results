import Submission.GrowthCriterion

/-!
# A moment criterion for subpower growth

A natural-valued sequence has subpower growth if and only if every fixed
positive integer moment has a quadratic prefix-sum bound. The constant may
depend on the moment order; the exponent two does not. This supplies an exact
alternative formulation, not a moment estimate for the power representation
counts.
-/

namespace GrowthCriterion

/-- The positive-input prefix moment; the value at zero is deliberately omitted. -/
def prefixMoment (r : ℕ → ℕ) (q N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (r n : ℝ) ^ q

/-- Individual subpower bounds give a quadratic prefix bound for every fixed
positive moment, by applying the individual bound at exponent `1 / q`. -/
theorem quadratic_prefix_moments_of_subpower (r : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → (r n : ℝ) ≤ C * (n : ℝ) ^ ε) :
    ∀ q : ℕ, 0 < q → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → prefixMoment r q N ≤ C * (N : ℝ) ^ 2 := by
  intro q hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨C, hC, hbound⟩ := h (1 / (q : ℝ)) (by positivity)
  refine ⟨C ^ q, pow_pos hC _, ?_⟩
  intro N _hN
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (r n : ℝ) ^ q ≤ C ^ q * (N : ℝ) := by
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (r n)) (hbound n hn1) q
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      div_mul_cancel₀ _ hqR.ne', Real.rpow_one] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left hnN (pow_nonneg hC.le q))
  calc
    prefixMoment r q N ≤ ∑ _n ∈ Finset.Icc 1 N, C ^ q * (N : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (N : ℝ) * (C ^ q * (N : ℝ)) := by simp [Nat.card_Icc]
    _ = C ^ q * (N : ℝ) ^ 2 := by ring

/-- A uniform exponent for arbitrarily high moments controls each individual
value. In particular, quadratic prefix bounds for all positive moments imply
subpower growth. -/
theorem subpower_of_quadratic_prefix_moments (r : ℕ → ℕ)
    (h : ∀ q : ℕ, 0 < q → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → prefixMoment r q N ≤ C * (N : ℝ) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → (r n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
  have hqε : 2 ≤ ε * (q : ℝ) := by
    simpa only [mul_comm] using (le_of_lt ((div_lt_iff₀ hε).mp hq))
  have hq0 : q ≠ 0 := by
    rintro rfl
    norm_num at hqε
  obtain ⟨C, hC, hbound⟩ := h q (Nat.pos_of_ne_zero hq0)
  let D : ℝ := C + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hCD : C ≤ D ^ q :=
    (by dsimp [D]; linarith : C ≤ D).trans (le_self_pow₀ hD hq0)
  refine ⟨D, lt_of_lt_of_le zero_lt_one hD, ?_⟩
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsingle : (r n : ℝ) ^ q ≤ prefixMoment r q n := by
    unfold prefixMoment
    exact Finset.single_le_sum (f := fun m : ℕ => (r m : ℝ) ^ q)
      (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hn_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ε) ^ q := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    simpa only [Real.rpow_two] using
      (Real.rpow_le_rpow_of_exponent_le hnR hqε)
  apply le_of_pow_le_pow_left₀ hq0 (by positivity)
  calc
    (r n : ℝ) ^ q ≤ C * (n : ℝ) ^ 2 := hsingle.trans (hbound n hn)
    _ ≤ D ^ q * ((n : ℝ) ^ ε) ^ q :=
      mul_le_mul hCD hn_le (sq_nonneg (n : ℝ)) (pow_nonneg (zero_le_one.trans hD) q)
    _ = (D * (n : ℝ) ^ ε) ^ q := (mul_pow _ _ _).symm

/-- The moment condition is equivalent to, rather than a proof of, subpower
individual growth. -/
theorem subpower_iff_quadratic_prefix_moments (r : ℕ → ℕ) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → (r n : ℝ) ≤ C * (n : ℝ) ^ ε) ↔
    (∀ q : ℕ, 0 < q → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → prefixMoment r q N ≤ C * (N : ℝ) ^ 2) :=
  ⟨quadratic_prefix_moments_of_subpower r, subpower_of_quadratic_prefix_moments r⟩

end GrowthCriterion
