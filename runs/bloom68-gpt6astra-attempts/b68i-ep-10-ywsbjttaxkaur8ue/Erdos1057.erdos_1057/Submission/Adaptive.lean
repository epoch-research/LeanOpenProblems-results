import Submission.Carmichael

/-!
# Exact intrinsic-modulus arithmetic for common-multiplier prime products

For positive cofactors `d` and a positive multiplier `k`, consider the factors
`1 + k * d`. Their distinctness gives an exact lambda formula for every nonempty
finite set of prime factors. If the cofactor lcm divides `k`, the product
linearizes modulo `k` times that lcm, and the Carmichael criterion becomes an
lcm-divisible subset-sum test.

All moduli in the subset results are recomputed on the chosen subset. These are
finite arithmetic statements only; no counting asymptotic or prime-supply
assertion is made, and `Submission.Spec` is not imported.
-/

namespace CarmichaelAdaptive

open scoped BigOperators

/-- Positivity of the multiplier makes the prime-factor parametrization injective. -/
theorem one_add_mul_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun d : ℕ => 1 + k * d) := by
  intro d e h
  exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel h)

/-- The lcm of positive cofactors is positive, including the empty lcm `1`. -/
theorem lcm_pos {D : Finset ℕ} (hD : ∀ d ∈ D, 0 < d) :
    0 < D.lcm id := by
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun d hd => (hD d hd).ne'))

/-- A common factor pulls out of a nonempty natural-number lcm.
Nonemptiness is essential: the empty lcm is `1`, not `k`. -/
theorem lcm_mul_of_nonempty {D : Finset ℕ} (k : ℕ) (hne : D.Nonempty) :
    D.lcm (fun d => k * d) = k * D.lcm id := by
  revert hne
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D hd ih =>
    intro _
    by_cases hD : D.Nonempty
    · simp only [Finset.lcm_insert, ih hD, id_eq, lcm_eq_nat_lcm, Nat.lcm_mul_left]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
      simp

/-- Exact lambda of a nonempty product of distinct prime values `1 + k * d`.
This equality does not itself require the cofactor lcm to divide `k`. -/
theorem carmichael_prod_eq {D : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hprime : ∀ d ∈ D, (1 + k * d).Prime) (hne : D.Nonempty) :
    ArithmeticFunction.carmichael (∏ d ∈ D, (1 + k * d)) = k * D.lcm id := by
  have hinj : Set.InjOn (fun d : ℕ => 1 + k * d) D :=
    (one_add_mul_injective hk).injOn
  have himage : ∀ p ∈ D.image (fun d => 1 + k * d), p.Prime := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    exact hprime d hd
  have hprod : (∏ p ∈ D.image (fun d => 1 + k * d), p) =
      ∏ d ∈ D, (1 + k * d) := Finset.prod_image hinj
  rw [← hprod, CarmichaelCertificates.carmichael_prime_prod himage, Finset.lcm_image]
  simpa [Function.comp_def] using lcm_mul_of_nonempty k hne

/-- The empty product has lambda `1`, regardless of the multiplier. -/
theorem carmichael_prod_empty (k : ℕ) :
    ArithmeticFunction.carmichael (∏ d ∈ (∅ : Finset ℕ), (1 + k * d)) = 1 := by
  simpa using CarmichaelCertificates.carmichael_prime_prod (S := ∅) (by simp)

/-- Every factor `1 + k * d` is positive, without primality assumptions. -/
theorem prod_pos (D : Finset ℕ) (k : ℕ) : 0 < ∏ d ∈ D, (1 + k * d) := by
  exact Finset.prod_pos (fun d _ => by omega)

/-- Positive multiplier and cofactors make a nonempty product greater than one. -/
theorem one_lt_prod {D : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hD : ∀ d ∈ D, 0 < d) (hne : D.Nonempty) :
    1 < ∏ d ∈ D, (1 + k * d) := by
  obtain ⟨d, hd⟩ := hne
  have hfactor : 1 < 1 + k * d := by
    have := Nat.mul_pos hk (hD d hd)
    omega
  exact hfactor.trans_le (Nat.le_of_dvd (prod_pos D k)
    (Finset.dvd_prod_of_mem (fun d => 1 + k * d) hd))

/-- At least two distinct prime values give a nonprime product. -/
theorem not_prime_prod {D : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hprime : ∀ d ∈ D, (1 + k * d).Prime) (hcard : 2 ≤ D.card) :
    ¬ (∏ d ∈ D, (1 + k * d)).Prime := by
  have hinj : Set.InjOn (fun d : ℕ => 1 + k * d) D :=
    (one_add_mul_injective hk).injOn
  have himage : ∀ p ∈ D.image (fun d => 1 + k * d), p.Prime := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    exact hprime d hd
  have hcard' : 2 ≤ (D.image (fun d => 1 + k * d)).card := by
    simpa only [Finset.card_image_of_injOn hinj] using hcard
  simpa only [Finset.prod_image hinj] using
    CarmichaelCertificates.not_prime_prime_prod hcard' himage

/-- Empty products are `1` and singleton prime products are prime, so neither
can be Carmichael. This implication does not require injectivity. -/
theorem two_le_card_of_isCarmichael_prod {D : Finset ℕ} {k : ℕ}
    (hprime : ∀ d ∈ D, (1 + k * d).Prime)
    (hc : IsCarmichael (∏ d ∈ D, (1 + k * d))) : 2 ≤ D.card := by
  by_contra hcard
  have hcases : D.card = 0 ∨ D.card = 1 := by omega
  rcases hcases with hzero | hone
  · have hgt := CarmichaelCertificates.gt_one hc
    rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty] at hgt
    omega
  · obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hone
    apply CarmichaelCertificates.not_prime hc
    simpa using hprime d (by simp)

/-- Square-zero expansion: `L ∣ k` makes all terms of degree at least two
vanish modulo `k * L`. No primality, nonemptiness, or positivity is needed. -/
theorem prod_modEq_one_add_mul_sum_of_dvd {D : Finset ℕ} {k L : ℕ}
    (hLk : L ∣ k) :
    (∏ d ∈ D, (1 + k * d)) ≡ 1 + k * (∑ d ∈ D, d) [MOD k * L] := by
  induction D using Finset.induction_on with
  | empty => simpa using (Nat.ModEq.refl (n := k * L) 1)
  | @insert d D hd ih =>
    rw [Finset.prod_insert hd, Finset.sum_insert hd]
    have hcross : k * L ∣ k * k * (d * ∑ e ∈ D, e) :=
      (Nat.mul_dvd_mul_left k hLk).mul_right _
    calc
      (1 + k * d) * (∏ e ∈ D, (1 + k * e))
          ≡ (1 + k * d) * (1 + k * (∑ e ∈ D, e)) [MOD k * L] :=
        (Nat.ModEq.refl _).mul ih
      _ = (1 + k * (d + ∑ e ∈ D, e)) + k * k * (d * ∑ e ∈ D, e) := by ring
      _ ≡ (1 + k * (d + ∑ e ∈ D, e)) + 0 [MOD k * L] :=
        (Nat.ModEq.refl _).add hcross.modEq_zero_nat
      _ = 1 + k * (d + ∑ e ∈ D, e) := Nat.add_zero _

/-- The square-zero expansion at the intrinsic cofactor modulus. -/
theorem prod_modEq_one_add_mul_sum {D : Finset ℕ} {k : ℕ}
    (hLk : D.lcm id ∣ k) :
    (∏ d ∈ D, (1 + k * d)) ≡ 1 + k * (∑ d ∈ D, d) [MOD k * D.lcm id] :=
  prod_modEq_one_add_mul_sum_of_dvd hLk

/-- Exact intrinsic congruence test. The empty set is allowed: its sum is zero
and its lcm is one. Primality and cofactor positivity are not needed. -/
theorem prod_modEq_one_iff_lcm_dvd_sum {D : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (hLk : D.lcm id ∣ k) :
    (∏ d ∈ D, (1 + k * d)) ≡ 1 [MOD k * D.lcm id] ↔
      D.lcm id ∣ ∑ d ∈ D, d := by
  have hlin := prod_modEq_one_add_mul_sum hLk
  constructor
  · intro h
    have h' : 1 + k * (∑ d ∈ D, d) ≡ 1 + 0 [MOD k * D.lcm id] :=
      hlin.symm.trans h
    exact (Nat.mul_dvd_mul_iff_left hk).mp
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 h'))
  · intro h
    have hmul : k * D.lcm id ∣ k * (∑ d ∈ D, d) := Nat.mul_dvd_mul_left k h
    exact hlin.trans (by simpa using hmul.modEq_zero_nat.add_left 1)

/-- Subtracting one in the natural numbers is legitimate because the product
is positive, even for the empty set. -/
theorem prod_sub_one_dvd_iff_lcm_dvd_sum {D : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (hLk : D.lcm id ∣ k) :
    k * D.lcm id ∣ (∏ d ∈ D, (1 + k * d)) - 1 ↔ D.lcm id ∣ ∑ d ∈ D, d := by
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ ∏ d ∈ D, (1 + k * d) from prod_pos D k),
    Nat.ModEq.comm]
  exact prod_modEq_one_iff_lcm_dvd_sum hk hLk

/-- For nonempty prime products, divisibility by the actual lambda value is
exactly divisibility of the cofactor sum by its own lcm. -/
theorem carmichael_dvd_pred_iff_lcm_dvd_sum {D : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (hprime : ∀ d ∈ D, (1 + k * d).Prime)
    (hLk : D.lcm id ∣ k) (hne : D.Nonempty) :
    ArithmeticFunction.carmichael (∏ d ∈ D, (1 + k * d)) ∣
        (∏ d ∈ D, (1 + k * d)) - 1 ↔ D.lcm id ∣ ∑ d ∈ D, d := by
  rw [carmichael_prod_eq hk hprime hne]
  exact prod_sub_one_dvd_iff_lcm_dvd_sum hk hLk

/-- Exact Carmichael criterion at the intrinsic modulus. The cardinality
condition excludes the empty product `1` and singleton prime products. -/
theorem isCarmichael_prod_iff {D : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hD : ∀ d ∈ D, 0 < d) (hprime : ∀ d ∈ D, (1 + k * d).Prime)
    (hLk : D.lcm id ∣ k) :
    IsCarmichael (∏ d ∈ D, (1 + k * d)) ↔
      2 ≤ D.card ∧ D.lcm id ∣ ∑ d ∈ D, d := by
  constructor
  · intro hc
    have hcard := two_le_card_of_isCarmichael_prod hprime hc
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hcard, (carmichael_dvd_pred_iff_lcm_dvd_sum hk hprime hLk hne).mp
      ((CarmichaelCertificates.iff_carmichael_dvd _).mp hc).2.2⟩
  · rintro ⟨hcard, hsum⟩
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    apply (CarmichaelCertificates.iff_carmichael_dvd _).mpr
    exact ⟨one_lt_prod hk hD hne, not_prime_prod hk hprime hcard,
      (carmichael_dvd_pred_iff_lcm_dvd_sum hk hprime hLk hne).mpr hsum⟩

/-- A subset's own cofactor lcm still divides the multiplier. -/
theorem subset_lcm_dvd {S D : Finset ℕ} {k : ℕ} (hSD : S ⊆ D)
    (hLk : D.lcm id ∣ k) : S.lcm id ∣ k :=
  (Finset.lcm_mono hSD).trans hLk

/-- Exact lambda for a nonempty subset, with the lcm recomputed on that subset. -/
theorem carmichael_subset_prod_eq {S D : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hprime : ∀ d ∈ D, (1 + k * d).Prime) (hSD : S ⊆ D) (hne : S.Nonempty) :
    ArithmeticFunction.carmichael (∏ d ∈ S, (1 + k * d)) = k * S.lcm id :=
  carmichael_prod_eq hk (fun d hd => hprime d (hSD hd)) hne

/-- Subset linearization uses `k * S.lcm id`, not the full pool's modulus. -/
theorem subset_prod_modEq_one_add_mul_sum {S D : Finset ℕ} {k : ℕ}
    (hSD : S ⊆ D) (hLk : D.lcm id ∣ k) :
    (∏ d ∈ S, (1 + k * d)) ≡ 1 + k * (∑ d ∈ S, d) [MOD k * S.lcm id] :=
  prod_modEq_one_add_mul_sum (subset_lcm_dvd hSD hLk)

/-- Exact intrinsic criterion for every subset, including empty and singleton
subsets. No identity modulo the full pool's modulus is imposed. -/
theorem isCarmichael_subset_prod_iff {S D : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hD : ∀ d ∈ D, 0 < d) (hprime : ∀ d ∈ D, (1 + k * d).Prime)
    (hLk : D.lcm id ∣ k) (hSD : S ⊆ D) :
    IsCarmichael (∏ d ∈ S, (1 + k * d)) ↔
      2 ≤ S.card ∧ S.lcm id ∣ ∑ d ∈ S, d :=
  isCarmichael_prod_iff hk (fun d hd => hD d (hSD hd))
    (fun d hd => hprime d (hSD hd)) (subset_lcm_dvd hSD hLk)

/-- The lcm of any two members divides the intrinsic cofactor lcm. -/
theorem pair_lcm_dvd {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    Nat.lcm a b ∣ S.lcm id :=
  Nat.lcm_dvd (Finset.dvd_lcm ha) (Finset.dvd_lcm hb)

/-- A bound by the lcm of two selected members bounds the entire selected sum
strictly below its own lcm. This is a purely cofactor-arithmetic statement. -/
theorem sum_lt_lcm_of_pair_bound {S D : Finset ℕ} {a b : ℕ}
    (hD : ∀ d ∈ D, 0 < d) (hSD : S ⊆ D) (ha : a ∈ S) (hb : b ∈ S)
    (hbound : (∑ d ∈ D, d) < Nat.lcm a b) :
    (∑ d ∈ S, d) < S.lcm id := by
  have hpos : 0 < S.lcm id := lcm_pos (fun d hd => hD d (hSD hd))
  calc
    (∑ d ∈ S, d) ≤ ∑ d ∈ D, d := Finset.sum_le_sum_of_subset hSD
    _ < Nat.lcm a b := hbound
    _ ≤ S.lcm id := Nat.le_of_dvd hpos (pair_lcm_dvd ha hb)

/-- The selected sum is positive and smaller than its own lcm, so it cannot
be divisible by that lcm. The bound itself forces the two members to differ. -/
theorem not_lcm_dvd_sum_of_pair_bound {S D : Finset ℕ} {a b : ℕ}
    (hD : ∀ d ∈ D, 0 < d) (hSD : S ⊆ D) (ha : a ∈ S) (hb : b ∈ S)
    (hbound : (∑ d ∈ D, d) < Nat.lcm a b) :
    ¬ S.lcm id ∣ ∑ d ∈ S, d := by
  have hsum : 0 < ∑ d ∈ S, d :=
    Finset.sum_pos (fun d hd => hD d (hSD hd)) ⟨a, ha⟩
  intro hdvd
  exact (Nat.not_le_of_gt (sum_lt_lcm_of_pair_bound hD hSD ha hb hbound))
    (Nat.le_of_dvd hsum hdvd)

/-- Pointwise intrinsic Carmichael obstruction: one selected pair whose lcm
exceeds the whole pool's cofactor sum is enough. -/
theorem not_isCarmichael_subset_prod_of_pair_bound {S D : Finset ℕ} {k a b : ℕ}
    (hk : 0 < k) (hD : ∀ d ∈ D, 0 < d)
    (hprime : ∀ d ∈ D, (1 + k * d).Prime) (hLk : D.lcm id ∣ k)
    (hSD : S ⊆ D) (ha : a ∈ S) (hb : b ∈ S)
    (hbound : (∑ d ∈ D, d) < Nat.lcm a b) :
    ¬ IsCarmichael (∏ d ∈ S, (1 + k * d)) := by
  intro hc
  exact not_lcm_dvd_sum_of_pair_bound hD hSD ha hb hbound
    ((isCarmichael_subset_prod_iff hk hD hprime hLk hSD).mp hc).2

/-- Pair-lcm separation is a sufficient condition for intrinsic
Carmichael-freeness of every subset of cardinality at least two. In particular,
this rules out smaller intrinsic moduli, not just the full pool modulus. -/
theorem carmichael_free_of_sum_lt_pair_lcm {D : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (hD : ∀ d ∈ D, 0 < d)
    (hprime : ∀ d ∈ D, (1 + k * d).Prime) (hLk : D.lcm id ∣ k)
    (hsep : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → (∑ d ∈ D, d) < Nat.lcm a b) :
    ∀ S ⊆ D, 2 ≤ S.card → ¬ IsCarmichael (∏ d ∈ S, (1 + k * d)) := by
  intro S hSD hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact not_isCarmichael_subset_prod_of_pair_bound hk hD hprime hLk hSD ha hb
    (hsep a (hSD ha) b (hSD hb) hab)

end CarmichaelAdaptive
