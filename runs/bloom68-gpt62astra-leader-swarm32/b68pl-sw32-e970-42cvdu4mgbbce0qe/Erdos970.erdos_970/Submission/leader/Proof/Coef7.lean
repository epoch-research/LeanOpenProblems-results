import Submission.Proof.Deep7
import Submission.Proof.KernelCoeff1

/-!
# The actual Selberg coefficients on the rough cofactor bank

`BinKernel1.err` uses the *signed, unnormalised* coefficient
`KernelCoeff1.weight P R d.primeFactors` on `KernelCoeff1.moduli P R`.
The larger rough bank need not be squarefree. For `Deep7.arm_coef` on that
bank, use the zero extension `supportedWeight`, not the formula applied to
`d.primeFactors` at an arbitrary off-support `d`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Deep7

open Finset SelMass1 KernelCoeff1
open scoped Classical

/-- No small prime factor; this set itself does not impose squarefreeness. -/
abbrev coefRough (W : ℕ) : Set ℕ := {n : ℕ | ∀ p ∈ W.primesLE, ¬ p ∣ n}

private lemma prime_prod_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (prodIdx s) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
    (fun p hp ↦ (hs p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)

private lemma support_primes {P s : Finset ℕ} {R : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hs : s ∈ support P R) : ∀ p ∈ s, Nat.Prime p :=
  fun p hp ↦ hP p (mem_powerset.mp (mem_filter.mp hs).1 hp)

private lemma support_vol {P s : Finset ℕ} {R : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hs : s ∈ support P R) : vol P s = ((prodIdx s).totient : ℝ)⁻¹ := by
  have hp := support_primes hP hs
  have hpf : (prodIdx s).primeFactors = s := Nat.primeFactors_prod hp
  have hsub : (prodIdx s).primeFactors ⊆ P := by
    rw [hpf]
    exact mem_powerset.mp (mem_filter.mp hs).1
  simpa only [hpf] using vol_factors P (prime_prod_squarefree hp) hsub

private lemma kernel_G_eq {P : Finset ℕ} {r : ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    G P r = ∑ k ∈ moduli P r, (k.totient : ℝ)⁻¹ := by
  unfold G moduli
  rw [sum_image]
  · exact sum_congr rfl fun s hs ↦ support_vol hP hs
  · intro s hs t ht h
    simpa only [prodIdx, Nat.primeFactors_prod (support_primes hP hs),
      Nat.primeFactors_prod (support_primes hP ht)] using congrArg Nat.primeFactors h

/-- The genuine moduli are in the larger bank, including at a real cutoff. -/
theorem moduli_subset_coefBank {P : Finset ℕ} {r W : ℕ} {X : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hrough : ∀ p ∈ P, W < p) (hr : (r : ℝ) ≤ X) :
    moduli P r ⊆ bank (coefRough W) X := by
  intro k hk
  obtain ⟨hk0, hkr, hpf, -⟩ := moduli_spec P r hP hk
  refine mem_bank.mpr ⟨hk0, (Nat.cast_le.mpr hkr).trans hr, ?_⟩
  intro p hp hpk
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, hpk, hk0.ne'⟩
  exact (Nat.le_of_mem_primesLE hp).not_gt (hrough p (mem_powerset.mp (mem_filter.mp hpf).1 hmem))

/-- Arithmetic comparison for the *whole* residual kernel, with no dyadic or depth loss. -/
theorem kernel_G_le_bank {P : Finset ℕ} {r W : ℕ} {X : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hrough : ∀ p ∈ P, W < p) (hr : (r : ℝ) ≤ X) :
    G P r ≤ ∑ k ∈ bank (coefRough W) X, (k.totient : ℝ)⁻¹ := by
  rw [kernel_G_eq hP]
  exact sum_le_sum_of_subset_of_nonneg (moduli_subset_coefBank hP hrough hr)
    (fun _ _ _ ↦ by positivity)

/-- Pointwise bound for exactly the signed coefficient entering `BinKernel1.err`.
The cutoff in `residual_weight` is natural division, dominated by the real quotient here. -/
theorem selberg_weight_le_bank {P : Finset ℕ} {W R d : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hrough : ∀ p ∈ P, W < p) (hd : d ∈ moduli P R) :
    |weight P R d.primeFactors| ≤ ((d : ℝ) / d.totient) *
      ∑ k ∈ bank (coefRough W) ((R : ℝ) / d), (k.totient : ℝ)⁻¹ := by
  obtain ⟨-, -, ht, he⟩ := moduli_spec P R hP hd
  have h := residual_weight P d.primeFactors R ht hP
  rw [support_vol hP ht, he, ← div_eq_mul_inv] at h
  exact h.trans (mul_le_mul_of_nonneg_left (kernel_G_le_bank hP hrough Nat.cast_div_le)
    (by positivity))

/-- Fully instantiated palette of all primes in `(w², R]`. -/
theorem selberg_weight_le_bank_sq {w R d : ℕ}
    (hd : d ∈ moduli (R.primesLE \ (w ^ 2).primesLE) R) :
    |weight (R.primesLE \ (w ^ 2).primesLE) R d.primeFactors| ≤ ((d : ℝ) / d.totient) *
      ∑ k ∈ bank {n : ℕ | ∀ p ∈ (w ^ 2).primesLE, ¬ p ∣ n} ((R : ℝ) / d),
        (k.totient : ℝ)⁻¹ := by
  apply selberg_weight_le_bank (W := w ^ 2) (fun _ hp ↦ Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1) _ hd
  intro p hp
  obtain ⟨hpR, hpW⟩ := mem_sdiff.mp hp
  exact lt_of_not_ge fun h ↦ hpW (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hpR⟩)

/-- The signed coefficient, with its actual support. -/
noncomputable def supportedWeight (P : Finset ℕ) (R d : ℕ) : ℝ :=
  if d ∈ moduli P R then weight P R d.primeFactors else 0

@[simp] theorem supportedWeight_eq {P : Finset ℕ} {R d : ℕ} (hd : d ∈ moduli P R) :
    supportedWeight P R d = weight P R d.primeFactors := if_pos hd

/-- Gives the `hc` argument of `arm_coef`, uniformly even off the actual support. -/
theorem supportedWeight_le_bank {P : Finset ℕ} {W R : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hrough : ∀ p ∈ P, W < p) (d : ℕ) :
    |supportedWeight P R d| ≤ ((d : ℝ) / d.totient) *
      ∑ k ∈ bank (coefRough W) ((R : ℝ) / d), (k.totient : ℝ)⁻¹ := by
  by_cases hd : d ∈ moduli P R
  · simpa only [supportedWeight_eq hd] using selberg_weight_le_bank hP hrough hd
  · rw [supportedWeight, if_neg hd, abs_zero]
    positivity

/-- Ready for both arms in `pair_tail` / `small_tail`. -/
theorem supportedWeight_arm {P : Finset ℕ} {W R : ℕ} {D L U : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hrough : ∀ p ∈ P, W < p)
    (hD : 0 ≤ D) (hL : 1 ≤ L) (hR : 1 ≤ R) (hU : 0 ≤ U)
    (hC : Cumulative (coefRough W) (D / L))
    (hφ : ∀ n ∈ bank (coefRough W) R, (n : ℝ) / n.totient ≤ U)
    (d : ℕ) (hd : d ∈ bank (coefRough W) R) :
    |supportedWeight P R d| ≤ (U ^ 2 * (1 + D)) * (1 + depth L ((R : ℝ) / d)) :=
  arm_coef hD hL (by exact_mod_cast hR) hU hC hφ (supportedWeight P R)
    (fun n _ ↦ supportedWeight_le_bank hP hrough n) hd

private lemma totient_ratio_vol {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient = (prodIdx n.primeFactors : ℝ) * vol n.primeFactors n.primeFactors := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun p hp ↦ Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hprod : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) = ((∏ p ∈ n.primeFactors, (p - 1)) : ℕ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p hp ↦ by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [vol_prod _ _ (Subset.rfl), prod_inv_distrib, ← div_eq_mul_inv, hprod,
    div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne') (Nat.cast_ne_zero.mpr hpos.ne')]
  exact_mod_cast (Nat.totient_mul_prod_primeFactors n).symm.trans (Nat.mul_comm _ _)

/-- The uniform `hφ` bound holds on the entire (possibly nonsquarefree) rough bank. -/
theorem coefBank_totient {W R n : ℕ} (hW : 0 < W) (hn : n ∈ bank (coefRough W) R) :
    (n : ℝ) / n.totient ≤ Real.exp ((Nat.log 2 R : ℝ) / W) := by
  obtain ⟨hn0, hnr, hrough⟩ := mem_bank.mp hn
  have hnR : n ≤ R := by exact_mod_cast hnr
  have hpf : ∀ p ∈ n.primeFactors, W < p := fun p hp ↦ lt_of_not_ge fun h ↦
    hrough p (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primeFactors hp⟩) (Nat.dvd_of_mem_primeFactors hp)
  have hcard : n.primeFactors.card ≤ Nat.log 2 R := (Nat.le_log_iff_pow_le (by decide) (hn0.trans_le hnR).ne').mpr
    (((pow_card_le_prod n.primeFactors id 2 fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n))).trans hnR)
  rw [totient_ratio_vol hn0]
  exact (factor_bound n.primeFactors n.primeFactors W (Subset.rfl) hW hpf).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg W)))

/-- `hφ` is discharged arithmetically; a fixed log-scale bound gives a fixed arm constant. -/
theorem supportedWeight_arm_of_log {P : Finset ℕ} {W R : ℕ} {D L B : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hrough : ∀ p ∈ P, W < p) (hW : 0 < W)
    (hD : 0 ≤ D) (hL : 1 ≤ L) (hR : 1 ≤ R) (hlog : (Nat.log 2 R : ℝ) ≤ B * W)
    (hC : Cumulative (coefRough W) (D / L)) (d : ℕ) (hd : d ∈ bank (coefRough W) R) :
    |supportedWeight P R d| ≤ ((Real.exp B) ^ 2 * (1 + D)) * (1 + depth L ((R : ℝ) / d)) :=
  supportedWeight_arm hP hrough hD hL hR (Real.exp_pos B).le hC (fun _ hn ↦
    (coefBank_totient hW hn).trans (Real.exp_le_exp.mpr ((div_le_iff₀ (Nat.cast_pos.mpr hW)).mpr hlog))) d hd

/-- The unit coefficient is `G`, not `1`; each arm of a normalised pair is divided by `G`. -/
theorem selberg_weight_one (P : Finset ℕ) (R : ℕ) : weight P R (1 : ℕ).primeFactors = G P R := by
  simp [weight, prodIdx, G]

theorem selberg_one_le_G {P : Finset ℕ} {R : ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hR : 1 ≤ R) :
    1 ≤ G P R := by
  have h₁ : 1 ∈ moduli P R := mem_image.mpr ⟨∅, mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simpa only [prodIdx, prod_empty] using hR⟩, rfl⟩
  rw [kernel_G_eq hP]
  simpa only [Nat.totient_one, Nat.cast_one, inv_one] using
    single_le_sum (f := fun k : ℕ ↦ (k.totient : ℝ)⁻¹) (fun _ _ ↦ by positivity) h₁

/-- Bound for the normalised convention; it is not the convention of `BinKernel1.err`. -/
theorem normalized_selberg_weight_le_bank {P : Finset ℕ} {W R d : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hrough : ∀ p ∈ P, W < p) (hd : d ∈ moduli P R) :
    |weight P R d.primeFactors / G P R| ≤ (((d : ℝ) / d.totient) *
      ∑ k ∈ bank (coefRough W) ((R : ℝ) / d), (k.totient : ℝ)⁻¹) / G P R := by
  obtain ⟨hd0, hdR, -⟩ := moduli_spec P R hP hd
  have hG := (show (0 : ℝ) ≤ 1 by norm_num).trans (selberg_one_le_G hP (hd0.trans_le hdR))
  rw [abs_div, abs_of_nonneg hG]
  exact div_le_div_of_nonneg_right (selberg_weight_le_bank hP hrough hd) hG

end Erdos970.Deep7
