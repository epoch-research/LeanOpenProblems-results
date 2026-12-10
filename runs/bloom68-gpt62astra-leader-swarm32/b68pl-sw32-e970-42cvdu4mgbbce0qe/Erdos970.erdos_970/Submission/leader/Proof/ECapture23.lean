import Submission.Proof.EZ23
import Submission.Proof.EFinite23

/-! Capture of the inverse Euler product by squarefree mass up to a polynomial cutoff. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Euler23

open Finset Real
open Harmonic23 (mass mass_sum_harmonic)

noncomputable section

private def odds (p : ℕ) : ℝ := ((p : ℝ) - 1)⁻¹
private def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, odds p
private def divisor (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private theorem log_divisor (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    log (divisor s) = ∑ p ∈ s, log p := by
  rw [divisor, Nat.cast_prod, Real.log_prod (fun p hp ↦ by exact_mod_cast (hs p hp).ne_zero)]

private theorem weight_mass {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    weight s = mass (divisor s) := by
  have hsf : Squarefree (divisor s) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f := id) _ (fun p hp ↦ (hs p hp).squarefree)
    exact fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs p hp) (hs q hq)).2 hpq)
  have hf : (divisor s).primeFactors = s := Nat.primeFactors_prod hs
  rw [mass, if_pos hsf, Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
    Nat.div_self (Nat.pos_of_ne_zero hsf.ne_zero), one_mul, hf, weight, Nat.cast_prod, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).one_le, Nat.cast_one]
  rfl

private theorem weight_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 ≤ weight s := by
  rw [weight_mass hs, mass]; split_ifs <;> positivity

private theorem total_weight (s : Finset ℕ) :
    (∑ t ∈ s.powerset, weight t) = ∏ p ∈ s, (1 + odds p) := (prod_one_add s).symm

private theorem product_eq_Z {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, (1 + odds p)) = Z s := by
  rw [Z_eq_ratio hs]
  apply prod_congr rfl
  intro p hp
  have h1 : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
  unfold odds
  field_simp [ne_of_gt (sub_pos.2 h1)]; ring

/-- In the normalized subset model, prime `p` is selected with probability `1/p`. -/
private theorem log_moment (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ t ∈ s.powerset, weight t * (∑ p ∈ t, log p)) =
      (∏ p ∈ s, (1 + odds p)) * (∑ p ∈ s, log p / p) := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert p s hnot ih =>
    have hp := hs _ (mem_insert_self _ _)
    have hss := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hlocal : odds p * (p : ℝ) = 1 + odds p := by
      unfold odds; field_simp [ne_of_gt (sub_pos.2 h1)]; ring
    have hins (t) (ht : t ∈ s.powerset) :
        weight (insert p t) * (∑ q ∈ insert p t, log q) =
          (odds p * log p) * weight t + odds p * (weight t * (∑ q ∈ t, log q)) := by
      have hnt : p ∉ t := fun h ↦ hnot (mem_powerset.1 ht h)
      simp only [weight, prod_insert hnt, sum_insert hnt]; ring
    rw [sum_powerset_insert hnot, sum_congr rfl hins, sum_add_distrib, ← mul_sum, ← mul_sum,
      ih hss, total_weight, prod_insert hnot, sum_insert hnot]
    field_simp
    linear_combination (∏ q ∈ s, (1 + odds q)) * log p * hlocal

/-- The subset products below the cutoff give precisely the nonzero terms of the gain. -/
private theorem truncated_weight {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (R : ℕ) :
    (∑ t ∈ P.powerset.filter (fun t ↦ divisor t ≤ R), weight t) = Masked23.gain (spt P R) := by
  let S := P.powerset.filter (fun t ↦ divisor t ≤ R)
  have hsub {t : Finset ℕ} (ht : t ∈ S) : t ⊆ P := mem_powerset.1 (mem_filter.1 ht).1
  have hprime {t : Finset ℕ} (ht : t ∈ S) (p) (hpt : p ∈ t) := hp p (hsub ht hpt)
  have hfac {t : Finset ℕ} (ht : t ∈ S) : (divisor t).primeFactors = t :=
    Nat.primeFactors_prod (hprime ht)
  have hi : Set.InjOn divisor ↑S := fun t ht u hu e ↦
    (hfac ht).symm.trans ((congrArg Nat.primeFactors e).trans (hfac hu))
  have hmem : S.image divisor ⊆ spt P R := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hn
    refine mem_filter.2 ⟨mem_Icc.2 ⟨?_, (mem_filter.1 ht).2⟩, ?_⟩
    · exact prod_pos fun p hpt ↦ (hprime ht p hpt).pos
    · rw [hfac ht]; exact hsub ht
  calc
    _ = ∑ t ∈ S, mass (divisor t) := sum_congr rfl fun t ht ↦ weight_mass (hprime ht)
    _ = ∑ n ∈ S.image divisor, mass n := (sum_image hi).symm
    _ = Masked23.gain (spt P R) := by
      apply sum_subset hmem
      intro n hn hout
      by_cases hsf : Squarefree n
      · exfalso
        apply hout
        have hd : divisor n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hsf
        obtain ⟨hnR, hnP⟩ := mem_filter.1 hn
        refine mem_image.2 ⟨n.primeFactors, mem_filter.2 ⟨mem_powerset.2 hnP, ?_⟩, hd⟩
        rw [hd]; exact (mem_Icc.1 hnR).2
      · simp [mass, hsf]

/-- At least half the Euler weight is carried by supported divisors at most `Q^4`. -/
theorem capture {Q : ℕ} {P : Finset ℕ} (hQ : 2 ≤ Q) (hP : P ⊆ Q.primesLE) :
    Z P ≤ 2 * Masked23.gain (spt P (Q^4)) := by
  have hp (p) (h : p ∈ P) := Nat.prime_of_mem_primesLE (hP h)
  have hprime (t : Finset ℕ) (ht : t ∈ P.powerset) := fun p h ↦ hp p (mem_powerset.1 ht h)
  have hQ₀ : 0 < Q := by omega
  have hL : 0 < log Q := log_pos (by exact_mod_cast (show 1 < Q by omega))
  let T := P.powerset.filter (fun t ↦ ¬divisor t ≤ Q^4)
  have hT t (ht : t ∈ T) : (4 * log Q) * weight t ≤ weight t * (∑ p ∈ t, log p) := by
    have ht' := hprime t (mem_filter.1 ht).1
    have hd : (Q : ℝ)^4 ≤ divisor t := by exact_mod_cast (lt_of_not_ge (mem_filter.1 ht).2).le
    have hlog := log_le_log (by positivity : 0 < (Q : ℝ)^4) hd
    rw [log_pow, log_divisor t ht'] at hlog
    simpa only [Nat.cast_ofNat, mul_comm (weight t) _] using
      mul_le_mul_of_nonneg_left hlog (weight_nonneg ht')
  have hheavy := (sum_le_sum hT).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun t ht _ ↦ mul_nonneg (weight_nonneg (hprime t ht)) (sum_nonneg fun p _ ↦ log_natCast_nonneg p)))
  rw [log_moment P hp, product_eq_Z hp, ← mul_sum] at hheavy
  have hdrift := mul_le_mul_of_nonneg_left (Masked23.prime_drift Q P hQ₀ hP) (Z_pos hp).le
  have hhalf : 2 * (∑ t ∈ T, weight t) ≤ Z P := by
    apply le_of_mul_le_mul_left (a := 2 * log Q) _ (by positivity)
    linarith only [hheavy.trans hdrift]
  have hsplit := sum_filter_add_sum_filter_not P.powerset (fun t ↦ divisor t ≤ Q^4) weight
  rw [truncated_weight hp, total_weight, product_eq_Z hp] at hsplit
  change Masked23.gain (spt P (Q^4)) + (∑ t ∈ T, weight t) = Z P at hsplit
  linarith only [hsplit, hhalf]

/-- All squarefree indices up to `Q` contribute to the complete Euler product. -/
theorem lower (Q : ℕ) : Real.log (Q + 1 : ℝ) ≤ Z Q.primesLE := by
  have hp (p) (h : p ∈ Q.primesLE) := Nat.prime_of_mem_primesLE h
  have hspt : spt Q.primesLE Q = Icc 1 Q :=
    filter_true_of_mem fun n hn p hpn ↦ Nat.mem_primesLE.2
      ⟨(Nat.le_of_mem_primeFactors hpn).trans (mem_Icc.1 hn).2, Nat.prime_of_mem_primeFactors hpn⟩
  calc
    log (Q + 1 : ℝ) ≤ (harmonic Q : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic Q
    _ ≤ Masked23.gain (spt Q.primesLE Q) := by
      rw [hspt]; exact (mass_sum_harmonic.choose_spec.2 Q).1
    _ = _ := (truncated_weight hp Q).symm
    _ ≤ ∑ t ∈ Q.primesLE.powerset, weight t := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun t ht _ ↦ weight_nonneg (fun p h ↦ hp p (mem_powerset.1 ht h)))
    _ = Z Q.primesLE := (total_weight _).trans (product_eq_Z hp)

end
end Erdos970.Euler23
