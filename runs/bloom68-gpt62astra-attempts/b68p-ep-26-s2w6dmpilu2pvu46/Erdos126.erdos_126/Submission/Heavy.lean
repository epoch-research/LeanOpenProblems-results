import Submission.Local
import Submission.Color
import Submission.LogBounds

/-! # Cardinality bound for a set with a common heavy prime -/

namespace Erdos126

/-- At the smaller of the two anchor exponents, concentration makes the negative
cost at least as large as the weight coming from that exponent. -/
private theorem log_le_mul_neg_cost {p a x y : ℕ} {L s : ℝ}
    (hp : p.Prime) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (hL : 0 < L) (hs : 0 ≤ s)
    (hxw : L ≤ s * weight p a x) (hyw : L ≤ s * weight p a y) :
    L ≤ s * -cost p x y := by
  let t (b : ℕ) := (redPlus a b).factorization p
  let k := min (t x) (t y)
  let d := (2 : ℕ).factorization p
  have hw : L ≤ s * (((k - d : ℕ) : ℝ) * Real.log p) := by
    rcases le_total (t x) (t y) with h | h
    · simpa only [k, min_eq_left h, weight] using hxw
    · simpa only [k, min_eq_right h, weight] using hyw
  have hk : d < k := by
    by_contra! hkd
    have : L ≤ 0 := by
      simpa only [Nat.sub_eq_zero_of_le hkd, Nat.cast_zero, zero_mul, mul_zero] using hw
    exact hL.not_ge this
  obtain ⟨hm, hplus⟩ := color_concentration hp ha hx hy hne hk
    (min_le_left (t x) (t y)) (min_le_right (t x) (t y))
  have he : ((k - d : ℕ) : ℝ) ≤
      ((redMinus x y).factorization p : ℝ) - ((redPlus x y).factorization p : ℝ) := by
    rw [Nat.cast_sub hk.le]
    exact sub_le_sub (by exact_mod_cast hm) (by exact_mod_cast hplus)
  calc
    L ≤ s * (((k - d : ℕ) : ℝ) * Real.log p) := hw
    _ ≤ s * ((((redMinus x y).factorization p : ℝ) - ((redPlus x y).factorization p : ℝ)) *
        Real.log p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg p)) hs
    _ = s * -cost p x y := by rw [cost, ← neg_mul, neg_sub]

/-- The negative total cost of one prime must be covered by the other primes.
Each of them has total cost at most `C.card * log M`. -/
private theorem neg_sum_cost_offDiag_le {C S : Finset ℕ} {p M : ℕ}
    (hpos : ∀ x ∈ C, 0 < x) (hprimes : ∀ q ∈ S, q.Prime)
    (hsupp : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (redPlus x y).primeFactors ⊆ S)
    (hbound : ∀ x ∈ C, ∀ y ∈ C, redPlus x y ≤ M) (hp : p ∈ S) (hM : 1 ≤ M) :
    -(∑ xy ∈ C.offDiag, cost p xy.1 xy.2) ≤ (S.card : ℝ) * ((C.card : ℝ) * Real.log M) := by
  classical
  let T (q : ℕ) := ∑ xy ∈ C.offDiag, cost q xy.1 xy.2
  have htotal : 0 ≤ ∑ q ∈ S, T q := by
    dsimp only [T]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro xy hxy
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact sum_cost_nonneg hne (hsupp _ hx _ hy hne)
  have hlocal (q : ℕ) (hq : q ∈ S.erase p) : T q ≤ (C.card : ℝ) * Real.log M := by
    have hq' := hprimes q (Finset.mem_of_mem_erase hq)
    exact sum_cost_offDiag_le hpos hq' hM hbound
      (fun x hx y hy _ _ hk ↦ redPlus_color_iff hq' hk (hpos x hx) (hpos y hy))
      (fun x hx y hy hne _ hk ↦ redMinus_color_iff hq' hk (hpos x hx) (hpos y hy) hne)
  calc
    -(T p) ≤ ∑ q ∈ S.erase p, T q := by
      rwa [neg_le_iff_add_nonneg, S.sum_erase_add T hp]
    _ ≤ ∑ _q ∈ S.erase p, (C.card : ℝ) * Real.log M := Finset.sum_le_sum hlocal
    _ = ((S.erase p).card : ℝ) * ((C.card : ℝ) * Real.log M) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg M))

/-- If the same prime is heavy at every member of `C` relative to the anchor `a`,
then the number of ordered distinct pairs is at most `4 * S.card ^ 2 * C.card`. -/
theorem card_heavy_le {C S : Finset ℕ} {a p M : ℕ}
    (hpos : ∀ x ∈ C, 0 < x) (ha : 0 < a) (hprimes : ∀ q ∈ S, q.Prime)
    (hsupp : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (redPlus x y).primeFactors ⊆ S)
    (hbound : ∀ x ∈ C, ∀ y ∈ C, redPlus x y ≤ M) (hp : p ∈ S) (hM : 1 < M)
    (hheavy : ∀ b ∈ C, Real.log M ≤ (4 * (S.card : ℝ)) * weight p a b) :
    C.card ≤ 1 + 4 * S.card ^ 2 := by
  classical
  have hlog : 0 < Real.log M := Real.log_pos (by exact_mod_cast hM)
  have hs : 0 ≤ 4 * (S.card : ℝ) := by positivity
  have hscaled : (C.offDiag.card : ℝ) * Real.log M ≤
      (C.card : ℝ) * (4 * (S.card : ℝ) ^ 2) * Real.log M := calc
    _ = ∑ _xy ∈ C.offDiag, Real.log M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ xy ∈ C.offDiag, (4 * (S.card : ℝ)) * -cost p xy.1 xy.2 := by
      apply Finset.sum_le_sum
      intro xy hxy
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
      exact log_le_mul_neg_cost (hprimes p hp) ha (hpos _ hx) (hpos _ hy) hne hlog hs
        (hheavy _ hx) (hheavy _ hy)
    _ = (4 * (S.card : ℝ)) * -(∑ xy ∈ C.offDiag, cost p xy.1 xy.2) := by
      rw [← Finset.mul_sum, Finset.sum_neg_distrib]
    _ ≤ (4 * (S.card : ℝ)) * ((S.card : ℝ) * ((C.card : ℝ) * Real.log M)) :=
      mul_le_mul_of_nonneg_left (neg_sum_cost_offDiag_le hpos hprimes hsupp hbound hp hM.le) hs
    _ = _ := by ring
  have hcount : C.offDiag.card ≤ C.card * (4 * S.card ^ 2) := by
    exact_mod_cast (mul_le_mul_iff_left₀ hlog).mp hscaled
  rw [Finset.offDiag_card, ← Nat.mul_sub_one] at hcount
  by_cases hm : C.card = 0
  · simp [hm]
  have hpred := Nat.le_of_mul_le_mul_left hcount (Nat.pos_of_ne_zero hm)
  omega

end Erdos126
