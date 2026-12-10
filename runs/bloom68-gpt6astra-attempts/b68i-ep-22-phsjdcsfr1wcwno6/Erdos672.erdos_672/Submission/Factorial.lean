import Submission.Arithmetic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# An unconditional factorial reduction for primitive AP products

The product of the first `k` terms divides their lcm times `(k - 1)!`.
This is a necessary arithmetic constraint, not a nonexistence theorem for
perfect-power products and not a solution of Erdős problem 672.
-/

namespace Erdos672.Arithmetic

open Finset

/-- The product of the nonzero distances from index `r` in `range k`. -/
theorem prod_index_dist_eq_factorials {k r : ℕ} (hr : r < k) :
    (∏ i ∈ (range k).erase r, Nat.dist i r) =
      r.factorial * (k - 1 - r).factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hrk : r = k
      · subst r
        rw [range_add_one, erase_insert (notMem_range_self)]
        simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, mul_one]
        calc
          (∏ i ∈ range k, Nat.dist i k) = ∏ i ∈ range k, (k - 1 - i + 1) := by
            apply prod_congr rfl
            intro i hi
            rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt (mem_range.mp hi))]
            have := mem_range.mp hi
            omega
          _ = ∏ i ∈ range k, (i + 1) := prod_range_reflect (fun i => i + 1) k
          _ = k.factorial := prod_range_add_one_eq_factorial k
      · have hrk' : r < k := by omega
        have hkr : k ≠ r := Ne.symm hrk
        rw [range_add_one, erase_insert_of_ne hkr,
          prod_insert (by simp), ih hrk', Nat.dist_eq_sub_of_le_right hrk'.le]
        have heq : k - r = (k - 1 - r) + 1 := by omega
        simp only [Nat.add_sub_cancel]
        rw [heq, Nat.factorial_succ]
        ring

/-- Symmetric form of the primitive-progression gcd-gap bound. -/
theorem gcd_terms_dvd_dist {n d i r : ℕ} (h : n.Coprime d) :
    Nat.gcd (n + i * d) (n + r * d) ∣ Nat.dist i r := by
  rcases le_total i r with hir | hri
  · rw [Nat.dist_eq_sub_of_le hir]
    exact gcd_terms_dvd_gap h hir
  · rw [Nat.dist_eq_sub_of_le_right hri, Nat.gcd_comm]
    exact gcd_terms_dvd_gap h hri

/-- The lcm of progression terms divides their product, without extra hypotheses. -/
theorem ap_lcm_dvd_apProduct (n d k : ℕ) :
    (range k).lcm (fun i => n + i * d) ∣ apProduct n d k :=
  (range k).lcm_dvd_prod _

/-- After omitting a term with maximal `p`-valuation, the remaining valuations
sum to at most the valuation of `(k - 1)!`. No primality hypothesis is needed. -/
theorem sum_factorization_erase_le_factorial {n d k p r : ℕ} (hn : 0 < n)
    (hnd : n.Coprime d) (hr : r ∈ range k)
    (hmax : ∀ i ∈ range k, (n + i * d).factorization p ≤ (n + r * d).factorization p) :
    (∑ i ∈ (range k).erase r, (n + i * d).factorization p) ≤
      (k - 1).factorial.factorization p := by
  have ht : ∀ i : ℕ, n + i * d ≠ 0 := fun i => by omega
  have hF := Nat.factorial_ne_zero (k - 1)
  have hG : (∏ i ∈ (range k).erase r, Nat.gcd (n + i * d) (n + r * d)) ∣
      (k - 1).factorial := by
    apply dvd_trans (prod_dvd_prod_of_dvd _ (fun i => Nat.dist i r)
      (fun i _ => gcd_terms_dvd_dist hnd))
    rw [prod_index_dist_eq_factorials (mem_range.mp hr)]
    exact Nat.factorial_mul_factorial_dvd_factorial (by have := mem_range.mp hr; omega)
  have hG0 : ∀ i ∈ (range k).erase r, Nat.gcd (n + i * d) (n + r * d) ≠ 0 :=
    fun i _ => Nat.gcd_ne_zero_left (ht i)
  have hrest : (∑ i ∈ (range k).erase r, (n + i * d).factorization p) ≤
      (k - 1).factorial.factorization p := by
    calc
      _ = ∑ i ∈ (range k).erase r, (Nat.gcd (n + i * d) (n + r * d)).factorization p := by
        apply sum_congr rfl
        intro i hi
        rw [Nat.factorization_gcd (ht i) (ht r), Finsupp.inf_apply,
          inf_eq_left.mpr (hmax i (mem_of_mem_erase hi))]
      _ = (∏ i ∈ (range k).erase r, Nat.gcd (n + i * d) (n + r * d)).factorization p :=
        (Nat.factorization_prod_apply hG0).symm
      _ ≤ _ := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hG0) hF).mpr hG p
  exact hrest

/-- Exact, unconditional factorial bound for a positive primitive AP product. -/
theorem apProduct_dvd_lcm_mul_factorial {n d k : ℕ} (hn : 0 < n)
    (hnd : n.Coprime d) (hk : 0 < k) :
    apProduct n d k ∣ (range k).lcm (fun i => n + i * d) * (k - 1).factorial := by
  have ht : ∀ i : ℕ, n + i * d ≠ 0 := fun i => by omega
  have hP : apProduct n d k ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => ht i)
  have hL : (range k).lcm (fun i => n + i * d) ≠ 0 :=
    lcm_ne_zero_iff.mpr (fun i _ => ht i)
  have hF := Nat.factorial_ne_zero (k - 1)
  apply (Nat.factorization_le_iff_dvd hP (mul_ne_zero hL hF)).mp
  intro p
  obtain ⟨r, hr, hmax⟩ := (range k).exists_max_image
    (fun i => (n + i * d).factorization p) ⟨0, mem_range.mpr hk⟩
  have hrest := sum_factorization_erase_le_factorial hn hnd hr hmax
  have hrL : (n + r * d).factorization p ≤
      ((range k).lcm (fun i => n + i * d)).factorization p :=
    (Nat.factorization_le_iff_dvd (ht r) hL).mpr (dvd_lcm hr) p
  rw [Nat.factorization_mul hL hF, Finsupp.add_apply]
  change (∏ i ∈ range k, (n + i * d)).factorization p ≤ _
  rw [Nat.factorization_prod_apply (fun i _ => ht i),
    ← sum_erase_add (range k) (fun i => (n + i * d).factorization p) hr]
  exact (add_le_add hrest hrL).trans_eq (Nat.add_comm _ _)

/-- Dividing by the lcm is exact, and the resulting integer divides `(k - 1)!`. -/
theorem apProduct_div_lcm_dvd_factorial {n d k : ℕ} (hn : 0 < n)
    (hnd : n.Coprime d) (hk : 0 < k) :
    apProduct n d k / (range k).lcm (fun i => n + i * d) ∣ (k - 1).factorial := by
  have hL : 0 < (range k).lcm (fun i => n + i * d) :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun i _ => by omega))
  exact (Nat.div_dvd_iff_dvd_mul (ap_lcm_dvd_apProduct n d k) hL).mpr
    (apProduct_dvd_lcm_mul_factorial hn hnd hk)

/-- The extracted root divides every prime exponent by `l`, including `l = 0`. -/
theorem powerRoot_factorization (N l p : ℕ) :
    (powerRoot N l).factorization p = N.factorization p / l := by
  have hle : Finsupp.mapRange (fun e : ℕ => e / l) (Nat.zero_div l) N.factorization ≤
      N.factorization := by
    intro p
    simp only [Finsupp.mapRange_apply]
    exact Nat.div_le_self _ _
  have hh := Nat.factorization_prod_pow_eq_self_of_le_factorization hle
  rw [Finsupp.prod_mapRange_index (fun p => pow_zero p)] at hh
  simpa only [powerRoot, Finsupp.mapRange_apply] using congrArg (fun f => f p) hh

/-- If the AP product is an `l`-th power, its power-kernel coefficients have
product `B ^ l`, where the positive integer `B` divides `(k - 1)!`.
This is a necessary condition, not a contradiction. -/
theorem powerKernel_product_eq_pow_dvd_factorial {n d k q l : ℕ}
    (hn : 0 < n) (hnd : n.Coprime d) (hk : 0 < k) (hl : 0 < l)
    (hprod : apProduct n d k = q ^ l) :
    ∃ B : ℕ, 0 < B ∧
      (∏ i ∈ range k, powerKernel (n + i * d) l) = B ^ l ∧ B ∣ (k - 1).factorial := by
  let K := ∏ i ∈ range k, powerKernel (n + i * d) l
  have ht : ∀ i : ℕ, n + i * d ≠ 0 := fun i => by omega
  have hKt : ∀ i ∈ range k, powerKernel (n + i * d) l ≠ 0 :=
    fun i _ => ne_of_gt (powerKernel_pos _ _)
  have hK0 : K ≠ 0 := prod_ne_zero_iff.mpr hKt
  have hKfac : ∀ p : ℕ, K.factorization p =
      ∑ i ∈ range k, (n + i * d).factorization p % l := by
    intro p
    dsimp [K]
    rw [Nat.factorization_prod_apply hKt]
    simp only [powerKernel_factorization]
  have hdiv : ∀ p : ℕ, l ∣ K.factorization p := by
    intro p
    rw [Nat.dvd_iff_mod_eq_zero, hKfac, ← sum_nat_mod]
    have hPfac : (∑ i ∈ range k, (n + i * d).factorization p) = l * q.factorization p := by
      rw [← Nat.factorization_prod_apply (fun i _ => ht i)]
      change (apProduct n d k).factorization p = _
      rw [hprod]
      simp
    rw [hPfac]
    simp
  refine ⟨powerRoot K l, powerRoot_pos _ _, ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq hK0 (pow_ne_zero _ (ne_of_gt (powerRoot_pos _ _)))
    intro p
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul, powerRoot_factorization]
    exact (Nat.mul_div_cancel' (hdiv p)).symm
  · apply (Nat.factorization_le_iff_dvd (ne_of_gt (powerRoot_pos _ _))
      (Nat.factorial_ne_zero _)).mp
    intro p
    rw [powerRoot_factorization]
    obtain ⟨r, hr, hmax⟩ := (range k).exists_max_image
      (fun i => (n + i * d).factorization p) ⟨0, mem_range.mpr hk⟩
    have hrest := sum_factorization_erase_le_factorial hn hnd hr hmax
    have hmodrest : (∑ i ∈ (range k).erase r, (n + i * d).factorization p % l) ≤
        (k - 1).factorial.factorization p :=
      (sum_le_sum (fun i _ => Nat.mod_le _ _)).trans hrest
    have hbound : K.factorization p < (k - 1).factorial.factorization p + l := by
      rw [hKfac, ← sum_erase_add (range k) (fun i => (n + i * d).factorization p % l) hr]
      exact add_lt_add_of_le_of_lt hmodrest (Nat.mod_lt _ hl)
    apply (Nat.div_le_iff_le_mul_add_pred hl).mpr
    have hmul : (k - 1).factorial.factorization p ≤ l * (k - 1).factorial.factorization p := by
      simpa using Nat.mul_le_mul_right ((k - 1).factorial.factorization p) hl
    omega

/-- For exponents at least the length, the combined kernel root is squarefree.
This remains a necessary condition, not a nonexistence theorem. -/
theorem powerKernel_product_squarefree_root {n d k q l : ℕ}
    (hn : 0 < n) (hnd : n.Coprime d) (hk : 0 < k) (hkl : k ≤ l)
    (hprod : apProduct n d k = q ^ l) :
    ∃ B : ℕ, 0 < B ∧
      (∏ i ∈ range k, powerKernel (n + i * d) l) = B ^ l ∧
      B ∣ (k - 1).factorial ∧ Squarefree B := by
  have hl : 0 < l := lt_of_lt_of_le hk hkl
  obtain ⟨B, hB, heq, hdvd⟩ :=
    powerKernel_product_eq_pow_dvd_factorial hn hnd hk hl hprod
  refine ⟨B, hB, heq, hdvd, Nat.squarefree_of_factorization_le_one (ne_of_gt hB) ?_⟩
  intro p
  by_cases hp : p.Prime
  · have hF : (k - 1).factorial.factorization p < l := by
      have hle := (Nat.factorization_factorial_le_div_pred hp (k - 1)).trans
        (Nat.div_le_self (k - 1) (p - 1))
      omega
    obtain ⟨r, hr, hmax⟩ := (range k).exists_max_image
      (fun i => (n + i * d).factorization p) ⟨0, mem_range.mpr hk⟩
    have hrest := sum_factorization_erase_le_factorial hn hnd hr hmax
    have hmodrest : (∑ i ∈ (range k).erase r, (n + i * d).factorization p % l) ≤
        (k - 1).factorial.factorization p :=
      (sum_le_sum (fun i _ => Nat.mod_le _ _)).trans hrest
    have hsum : (∑ i ∈ range k, (n + i * d).factorization p % l) =
        l * B.factorization p := by
      calc
        _ = (∏ i ∈ range k, powerKernel (n + i * d) l).factorization p := by
          rw [Nat.factorization_prod_apply (fun i _ => ne_of_gt (powerKernel_pos _ _))]
          simp only [powerKernel_factorization]
        _ = _ := by rw [heq]; simp
    have hbound : l * B.factorization p < 2 * l := by
      rw [← hsum, ← sum_erase_add (range k)
        (fun i => (n + i * d).factorization p % l) hr]
      have hmod := Nat.mod_lt ((n + r * d).factorization p) hl
      omega
    by_contra h
    have ht : 2 ≤ B.factorization p := by omega
    nlinarith
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]


end Erdos672.Arithmetic
