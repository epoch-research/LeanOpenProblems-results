import Submission.ZMomentBounds

/-!
# The moment estimate for sparse Fourier sums

After orthogonality, reverse the order of summation over primes and tuples.
On the diagonal we pay for every prime and apply `Diag`; off the diagonal
the prime has to divide a nonzero integer, so we can afford to sum the
weights over *all* tuples. This gives the required estimate even when `P`
is small compared to the bound on the denominators.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip
open Finset Filter

namespace MomentAux

variable {P T : ℝ} {c k n : ℕ}

private lemma block_card (hP : 1 < P) : ((block P).card : ℝ) ≤ 2 * P := by
  have hsub : block P ⊆ seg (2 * P) := by
    intro p hp
    have h := mem_pr.mp hp
    exact mem_seg.mpr ⟨h.1.pos, h.2.2⟩
  calc
    _ ≤ ((seg (2 * P)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (⌊2 * P⌋₊ : ℝ) := by simp [seg]
    _ ≤ _ := Nat.floor_le (by linarith)

/-- For fixed tuple weight `Y` and numerator of absolute value `u`,
charge `2P Y` for each prime left by orthogonality. -/
private lemma tuple_charge {u : ℕ} {Y B : ℝ} (hP : 1 < P) (hY : 0 ≤ Y)
    (hB : (((block P).filter fun p ↦ p ∣ u).card : ℝ) ≤ B) :
    (∑ p ∈ block P, if p ∣ u then (p : ℝ) * Y else 0) ≤ 2 * P * B * Y := by
  have hP0 := zero_lt_one.trans hP
  rw [← sum_filter]
  calc
    _ ≤ ∑ _p ∈ (block P).filter (fun p ↦ p ∣ u), 2 * P * Y := by
      refine sum_le_sum fun p hp ↦ ?_
      exact mul_le_mul_of_nonneg_right (mem_pr.mp (mem_filter.mp hp).1).2.2 hY
    _ = (((block P).filter fun p ↦ p ∣ u).card : ℝ) * (2 * P * Y) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ B * (2 * P * Y) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by ring

/-- Separate the diagonal and off-diagonal costs after summing the
one-prime estimate. In the second cost the unrestricted tuple sum factors. -/
private lemma moment_split {I : Finset (ℕ × ℤ)} {v : ℕ → ℝ} {w : ℕ → ℕ × ℤ → ℂ}
    (hn : Even n) (hP : 1 < P) (hT : 0 ≤ T) (hv : ∀ i ∈ I, 0 ≤ wt v i)
    (hfew : ∀ f ∈ tuple I n, (∑ i, freq (f i)) ≠ 0 →
      (((block P).filter fun p ↦ p ∣ (numer f).natAbs).card : ℝ) ≤ T)
    (hw : ∀ p ∈ block P, ∀ i ∈ I, ‖w p i‖ ≤ wt v i ∧ (p ∣ i.1 → w p i = 0))
    (hr : ∀ p ∈ block P, ∀ b ∈ range p, (∑ i ∈ I, w p i * ph p b i).im = 0) :
    ∑ p ∈ block P, ∑ b ∈ range p, ‖∑ i ∈ I, w p i * ph p b i‖^n ≤
      2 * P * (2 * P) * (∑ f ∈ tuple I n with (∑ i, freq (f i)) = 0, ∏ i, wt v (f i)) +
      2 * P * T * (∑ i ∈ I, wt v i)^n := by
  have hP0 := zero_lt_one.trans hP
  have hwt (f) (hf : f ∈ tuple I n) : 0 ≤ ∏ i, wt v (f i) :=
    prod_nonneg fun i _ ↦ hv _ (Fintype.mem_piFinset.mp hf i)
  calc
    _ ≤ ∑ p ∈ block P, ∑ f ∈ tuple I n,
          if p ∣ (numer f).natAbs then (p : ℝ) * ∏ i, wt v (f i) else 0 := by
      exact sum_le_sum fun p hp ↦
        moment_prime (mem_pr.mp hp).1 hn I v (w p) (hw p hp) (hr p hp)
    _ ≤ _ := by
      rw [sum_comm, ← sum_filter_add_sum_filter_not (tuple I n) (fun f ↦ (∑ i, freq (f i)) = 0)]
      apply add_le_add
      · -- On the diagonal the trivial prime count suffices.
        rw [mul_sum]
        refine sum_le_sum fun f hf ↦ tuple_charge hP (hwt f (mem_filter.mp hf).1) ?_
        exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (block_card hP)
      · -- Otherwise use the divisor count and then forget the restriction on tuples.
        calc
          _ ≤ ∑ f ∈ tuple I n with ¬(∑ i, freq (f i)) = 0, 2 * P * T * ∏ i, wt v (f i) := by
            refine sum_le_sum fun f hf ↦ ?_
            obtain ⟨hf, hne⟩ := mem_filter.mp hf
            exact tuple_charge hP (hwt f hf) (hfew f hf hne)
          _ ≤ ∑ f ∈ tuple I n, 2 * P * T * ∏ i, wt v (f i) := by
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun f hf _ ↦ mul_nonneg (by positivity) (hwt f hf))
          _ = _ := by rw [← mul_sum, sum_pow']; rfl

/-- The relation `c ≤ k*n` absorbs the extra factor of `P` on the diagonal. -/
private lemma combine_bounds (hT : 6 ≤ T) (hP : 1 < P) (hPT : P ≤ T^c) (hn : 0 < n)
    (hck : c ≤ k*n) :
    2 * P * (2 * P) * (T^5 / T^k)^n + 2 * P * T * (T^3)^n ≤ P * T^(8*n) := by
  have hP0 := zero_lt_one.trans hP
  have hT1 : 1 ≤ T := by linarith
  have hT0 := zero_lt_one.trans_le hT1
  have hPK : P ≤ (T^k)^n := by
    rw [← pow_mul]
    exact hPT.trans (pow_le_pow_right₀ hT1 hck)
  have hdiag : P * (T^5 / T^k)^n ≤ T^(5*n) := by
    calc
      _ ≤ (T^k)^n * (T^5 / T^k)^n := mul_le_mul_of_nonneg_right hPK (by positivity)
      _ = _ := by rw [div_pow, mul_div_cancel₀ _ (by positivity), pow_mul]
  have hoff : T * (T^3)^n ≤ T^(5*n) := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ hT1 (by omega)
  calc
    _ = 4 * P * (P * (T^5 / T^k)^n) + 2 * P * (T * (T^3)^n) := by ring
    _ ≤ 4 * P * T^(5*n) + 2 * P * T^(5*n) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hdiag (by positivity))
        (mul_le_mul_of_nonneg_left hoff (by positivity))
    _ = P * (6 * T^(5*n)) := by ring
    _ ≤ P * (T * T^(5*n)) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by omega)) hP0.le

end MomentAux
open MomentAux

/-- The sparse Fourier moment estimate, conditional only on the diagonal estimate. -/
theorem moments (hd : Diag) : Moments := by
  intro c k n hn hnpos hck
  filter_upwards [hd c k n, few_primes c n, eventually_ge_atTop (6 + 2 * (c : ℝ))]
    with T hdiag hfew hc
  intro P hP hPT S hS hk v hv w hw hr
  have hT : 6 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hT1 : 1 ≤ T := by linarith
  have hT0 := zero_lt_one.trans_le hT1
  have hP0 := zero_lt_one.trans hP
  have hwt : ∀ i ∈ terms S P, 0 ≤ wt v i := fun _ hi ↦ weight_nonneg hv hi
  refine (moment_split hn hP hT0.le hwt (hfew P hP hPT S hS) hw hr).trans ?_
  refine le_trans ?_ (combine_bounds hT hP hPT hnpos hck)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hdiag P hP hPT S hS hk v hv) (by positivity))
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg hwt) (weight_bound hT1 hc hP hPT hv) n) (by positivity))

end E970.Zip
