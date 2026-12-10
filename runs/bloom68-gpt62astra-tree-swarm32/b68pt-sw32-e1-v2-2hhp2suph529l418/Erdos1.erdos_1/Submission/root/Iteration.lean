import Submission.Model

/-!
# Iterating a block replacement

We keep a (not necessarily sharp) upper bound on the absolute values of the
weights. A block replacement contracts this bound divided by the number of
subset sums. The bound is kept at least 12 to absorb the rounding error of
the block construction.
-/

namespace DistinctSum

structure Row where
  ι : Type
  [fi : Fintype ι]
  [inh : Nonempty ι]
  a : ι → ℤ
  free : Free a
  cap : ℕ
  cap_large : 12 ≤ cap
  bounded : ∀ i, |a i| ≤ (cap : ℤ)

attribute [instance] Row.fi Row.inh

noncomputable def Row.ratio (r : Row) : ℝ := r.cap / (2:ℝ) ^ Fintype.card r.ι

/-- The product of the CRT moduli is the common scale factor.  The estimate
on this product leaves a contraction factor `27/32` after rounding. -/
theorem pack_row (r : Row) (t : r.ι → ℕ)
    (hprod : (∏ i, (modulus (t i) : ℝ)) ≤ (9 / 8 : ℝ) * 2 ^ (∑ i, t i))
    (b : (Σ i, Fin (t i + 1)) → ℤ) (hb : Free b)
    (hbound : ∀ p, 3 * |b p| ≤ ((∏ i, modulus (t i) : ℕ) : ℤ) * (2 * |r.a p.1| + 3)) :
    ∃ s : Row, s.ratio ≤ (27 / 32 : ℝ) * r.ratio := by
  classical
  let M := ∏ i, modulus (t i)
  let D := M * (2 * r.cap + 3) / 3
  have hM : 2 ≤ M := by
    obtain ⟨i₀⟩ := r.inh
    calc
      2 ≤ modulus (t i₀) := by unfold modulus; have := Nat.one_le_two_pow (n := t i₀); omega
      _ ≤ M := Finset.single_le_prod' (f := fun i ↦ modulus (t i)) (fun i _ ↦ by simp [modulus]) (Finset.mem_univ i₀)
  have hD : 12 ≤ D := by
    dsimp [D]
    apply (Nat.le_div_iff_mul_le (by decide)).2
    have := Nat.mul_le_mul hM (show 27 ≤ 2 * r.cap + 3 by have := r.cap_large; omega)
    omega
  have hbounded (p) : |b p| ≤ (D : ℤ) := by
    have h1 := hbound p
    change 3 * |b p| ≤ (M : ℤ) * (2 * |r.a p.1| + 3) at h1
    have h2 : (M : ℤ) * (2 * |r.a p.1| + 3) ≤ (M : ℤ) * (2 * r.cap + 3) :=
      mul_le_mul_of_nonneg_left (by linarith [r.bounded p.1]) (by positivity)
    have h3 : (D : ℤ) = ((M : ℤ) * (2 * r.cap + 3)) / 3 := by
      dsimp only [D]; push_cast; rfl
    rw [h3]
    omega
  let : Nonempty (Σ i, Fin (t i + 1)) := ⟨⟨Classical.choice r.inh, 0⟩⟩
  let s : Row := { ι := Σ i, Fin (t i + 1), a := b, free := hb, cap := D,
                   cap_large := hD, bounded := hbounded }
  refine ⟨s, ?_⟩
  have hcard : Fintype.card (Σ i, Fin (t i + 1)) = (∑ i, t i) + Fintype.card r.ι := by
    simp [Fintype.card_sigma, Finset.sum_add_distrib]
  have hM' : (M : ℝ) ≤ (9 / 8 : ℝ) * 2 ^ (∑ i, t i) := by
    simpa only [M, Nat.cast_prod] using hprod
  have hround : D * 3 ≤ M * (2 * r.cap + 3) := Nat.div_mul_le_self _ _
  have hround' : (D : ℝ) * 3 ≤ (M : ℝ) * (2 * (r.cap : ℝ) + 3) := by exact_mod_cast hround
  have hclarge : (12 : ℝ) ≤ r.cap := by exact_mod_cast r.cap_large
  have ht1 : (2 * (r.cap : ℝ) + 3) ≤ (9 / 4 : ℝ) * r.cap := by linarith
  have ht2 : (M : ℝ) * (2 * (r.cap : ℝ) + 3) ≤
      ((9 / 8 : ℝ) * 2 ^ (∑ i, t i)) * ((9 / 4 : ℝ) * r.cap) :=
    mul_le_mul hM' ht1 (by positivity) (by positivity)
  change (D : ℝ) / (2 : ℝ) ^ Fintype.card (Σ i, Fin (t i+1)) ≤
      (27 / 32 : ℝ) * ((r.cap : ℝ) / 2 ^ Fintype.card r.ι)
  rw [hcard, pow_add, ← div_div, mul_div_assoc']
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^Fintype.card r.ι)).2
  apply (div_le_iff₀ (by positivity)).2
  linarith only [hround', ht2]

private def seed : Row where
  ι := Unit
  a := fun _ ↦ 12
  free := by
    intro x _ hs i
    simp at hs
    cases i
    omega
  cap := 12
  cap_large := le_rfl
  bounded := by intro i; norm_num

/-- A fixed contraction can be iterated past any proposed positive constant. -/
theorem small_row_of_step
    (step : ∀ r : Row, ∃ s : Row, s.ratio ≤ (27 / 32 : ℝ) * r.ratio)
    (C : ℝ) (hC : 0 < C) : ∃ r : Row, (r.cap : ℝ) < C * 2 ^ Fintype.card r.ι := by
  have hpow (k : ℕ) : ∃ r : Row, r.ratio ≤ (27/32 : ℝ) ^ k * seed.ratio := by
    induction k with
    | zero => exact ⟨seed, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨s, hs⟩ := step r
      refine ⟨s, hs.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (by norm_num)
  have hseed : 0 < seed.ratio := by norm_num [Row.ratio, seed]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hC hseed) (by norm_num : (27/32 : ℝ) < 1)
  obtain ⟨r, hr⟩ := hpow k
  exact ⟨r, (div_lt_iff₀ (by positivity)).1 (hr.trans_lt ((lt_div_iff₀ hseed).1 hk))⟩

end DistinctSum
