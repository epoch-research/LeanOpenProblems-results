import Mathlib

/-! # Finite KL and a likelihood-ratio tail bound

The formulas are real-valued. A zero-probability atom contributes zero. We use
`kl p q` only when `p` is supported on the positive support of `q`.
-/

set_option warningAsError true

namespace FlagWalk.FiniteEntropy
open Finset Real
set_option linter.style.openClassical false
open scoped Classical

variable {I : Type*} [Fintype I]

/-- Real-valued relative entropy on a common finite alphabet. -/
noncomputable def kl (p q : I → ℝ) : ℝ := ∑ i, p i * (log (p i) - log (q i))

/-- The scalar Gibbs inequality, including a zero atom (even if `q = 0` too). -/
theorem sub_le_kl_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    p - q ≤ p * (log p - log q) := by
  rcases hp.eq_or_lt with e | hp
  · simpa only [← e, zero_sub, zero_mul, neg_nonpos] using hq
  · have hq' := hs hp
    have h := log_le_sub_one_of_pos (div_pos hq' hp)
    rw [Real.log_div hq'.ne' hp.ne'] at h
    have hc : p * (q / p) = q := by field_simp
    nlinarith only [hc, mul_le_mul_of_nonneg_left h hp.le]

theorem kl_nonneg (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ kl p q := by
  calc
    0 = ∑ i, (p i - q i) := by rw [sum_sub_distrib, hp1, hq1, sub_self]
    _ ≤ kl p q := sum_le_sum fun i _ => sub_le_kl_term (hp i) (hq i) (hs i)

/-- Entropy of one probability row is between zero and the logarithm of the alphabet size. -/
theorem rowEntropy_bounds [Nonempty I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    0 ≤ -(∑ i, p i * log (p i)) ∧ -(∑ i, p i * log (p i)) ≤ log (Fintype.card I) := by
  constructor
  · apply neg_nonneg.mpr
    apply sum_nonpos
    intro i hi
    have hle : p i ≤ 1 := (single_le_sum (fun j _ => hp j) hi).trans_eq hp1
    exact mul_nonpos_of_nonneg_of_nonpos (hp i) (log_nonpos (hp i) hle)
  · have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have hq1 : ∑ _i : I, (Fintype.card I : ℝ)⁻¹ = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
    have h := kl_nonneg p (fun _ => (Fintype.card I : ℝ)⁻¹) hp
      (fun _ => (inv_pos.mpr hc).le) (fun _ _ => inv_pos.mpr hc) hp1 hq1
    simp only [kl, log_inv, mul_sub, sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul] at h
    linarith

/-- On the bad event we collect `log L`. Everywhere else, the possibly negative
KL contribution costs at most `q`, by the scalar Gibbs inequality. -/
private theorem tail_atom {L p q : ℝ} (hL : 1 < L) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    (if L * q < p then p else 0) * log L ≤ p * (log p - log q) + q := by
  by_cases ht : L * q < p
  · rw [if_pos ht]
    have hL' : 0 < L := zero_lt_one.trans hL
    have hq' := hs ((mul_nonneg hL'.le hq).trans_lt ht)
    have h := log_le_log (mul_pos hL' hq') ht.le
    rw [Real.log_mul hL'.ne' hq'.ne'] at h
    exact (mul_le_mul_of_nonneg_left (by linarith : log L ≤ log p - log q) hp).trans
      (le_add_of_nonneg_right hq)
  · rw [if_neg ht, zero_mul]
    linarith [sub_le_kl_term hp hq hs]

/-- Finite KL controls the mass for which the likelihood ratio exceeds `L`.
The normalization of `q` is exactly what gives the additive `1`. -/
theorem tail_mul_log_le (p q : I → ℝ) (L : ℝ) (hL : 1 < L)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (hq1 : ∑ i, q i = 1) :
    (∑ i, if L * q i < p i then p i else 0) * log L ≤ kl p q + 1 := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i, (p i * (log (p i) - log (q i)) + q i) :=
      sum_le_sum fun i _ => tail_atom hL (hp i) (hq i) (hs i)
    _ = kl p q + 1 := by rw [sum_add_distrib, hq1, kl]

end FlagWalk.FiniteEntropy
