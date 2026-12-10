import Mathlib

/-!
# From cofactor counts to a mean over terminal slopes

The inputs are a lower bound on each row, a lower bound on the sum of the row lengths,
including its `φ / b` factor, and a lower bound on the product of the two sieve densities.
The row and column counts are real-valued so they can also be casts of finite counts.

* `total_hits_sub_error` retains the additive loss `#M * e`.
* `eventually_balance` absorbs it for `B ≥ A*K + 2`, uniformly for `1 < Q ≤ (log R)^A`.
  The resulting coefficients are `c = u*v*w/2` on the total and `c/(2*log 4)` on prime
  slopes. Only the inputs, not these coefficients, may depend on the micro scale.
* `balance_of_exp_le` and `eventually_balance_height` give explicit-radius and
  height-parametrized versions, respectively.
-/

namespace Erdos970.GraphBalance1

open Filter
open scoped BigOperators

section FiniteBalance

variable {ι : Type*} {M : Finset ι} {len hits : ι → ℝ}
  {u v w b φ R Q L ℓ VA VU e : ℝ}
  (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b) (hφ : 0 < φ)
  (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hL : 0 < L) (hℓ : 0 < ℓ) (hU : 0 ≤ VU)
  (hrow : ∀ m ∈ M, u * len m * VU / (φ * L) - e ≤ hits m)
  (hlen : v * b * R * Q * (φ / b * VA) ≤ ∑ m ∈ M, len m)
  (hprod : w ≤ ℓ * VA * VU)

include hu hv hb hφ hR hQ hL hℓ hU hrow hlen hprod

/-- Finite balance, before absorbing any errors. `L, ℓ` stand for `log R, log Q`.
The denominator `φ` may be any positive real (in the application, `Nat.totient b`). -/
theorem total_hits_sub_error :
    u * v * w * R * Q / (L * ℓ) - (M.card : ℝ) * e ≤ ∑ m ∈ M, hits m := by
  let t := u * VU / (φ * L)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsum : (∑ m ∈ M, len m) * t - M.card * e ≤ ∑ m ∈ M, hits m := calc
    _ = ∑ m ∈ M, (u * len m * VU / (φ * L) - e) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp [t]; ring
    _ ≤ _ := Finset.sum_le_sum hrow
  have hmain : u * v * w * R * Q / (L * ℓ) ≤ v * b * R * Q * (φ / b * VA) * t := calc
    _ = u * v * R * Q / (L * ℓ) * w := by ring
    _ ≤ u * v * R * Q / (L * ℓ) * (ℓ * VA * VU) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by dsimp [t]; field_simp
  exact (sub_le_sub_right (hmain.trans (mul_le_mul_of_nonneg_right hlen ht)) _).trans hsum

/-- If the total error fits in half the main term, the other half is a lower bound. -/
theorem total_hits_of_error_le
    (herr : (M.card : ℝ) * e ≤ (u * v * w / 2) * R * Q / (L * ℓ)) :
    (u * v * w / 2) * R * Q / (L * ℓ) ≤ ∑ m ∈ M, hits m := by
  have h := total_hits_sub_error hu hv hb hφ hR hQ hL hℓ hU hrow hlen hprod
  rw [show u * v * w * R * Q / (L * ℓ) = 2 * ((u * v * w / 2) * R * Q / (L * ℓ)) by
    ring] at h
  linarith only [h, herr]

end FiniteBalance

/-- Pass from a total over cofactors to a mean lower bound on slopes. This does not
require `S.Nonempty`, a lower bound on its cardinality, or any control of individual slopes. -/
theorem mean_score_of_total_hits {ι κ : Type*} {M : Finset ι} {S : Finset κ}
    {hits : ι → ℝ} {score : κ → ℝ} {R Q L ℓ c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 < C) (hQ : 0 ≤ Q) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hS : (S.card : ℝ) ≤ C * R / L)
    (htotal : c * R * Q / (L * ℓ) ≤ ∑ m ∈ M, hits m)
    (hdouble : ∑ m ∈ M, hits m ≤ ∑ P ∈ S, score P) :
    (c / C) * (Q / ℓ) * (S.card : ℝ) ≤ ∑ P ∈ S, score P := calc
  _ ≤ (c / C) * (Q / ℓ) * (C * R / L) := mul_le_mul_of_nonneg_left hS (by positivity)
  _ = c * R * Q / (L * ℓ) := by field_simp
  _ ≤ _ := htotal.trans hdouble

/-- An absolute upper bound for *any subset* of the primes in `[R,2R]`, valid already
for `R > 1`. Each such prime contributes at least `log R` to `Chebyshev.theta (2*R)`. -/
theorem prime_slope_card_le {R : ℝ} (hR : 1 < R) (S : Finset ℕ)
    (hS : ∀ P ∈ S, P.Prime ∧ R ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * R) :
    (S.card : ℝ) ≤ (2 * Real.log 4) * R / Real.log R := by
  have hsub : S ⊆ Nat.primesLE ⌊2 * R⌋₊ := fun P hP ↦
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hS P hP).2.2, (hS P hP).1⟩
  apply (le_div_iff₀ (Real.log_pos hR)).2
  calc
    (S.card : ℝ) * Real.log R = ∑ _P ∈ S, Real.log R := by simp
    _ ≤ ∑ P ∈ S, Real.log (P : ℝ) := Finset.sum_le_sum fun P hP ↦
      Real.log_le_log (zero_lt_one.trans hR) (hS P hP).2.1
    _ ≤ ∑ P ∈ Nat.primesLE ⌊2 * R⌋₊, Real.log (P : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun P _ _ ↦ Real.log_natCast_nonneg P
    _ = Chebyshev.theta (2 * R) := (Chebyshev.theta_eq_sum_primesLE _).symm
    _ ≤ Real.log 4 * (2 * R) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = (2 * Real.log 4) * R := by ring

/-- Quantitative error absorption in the micro range. One extra power of `L` pays for
the denominator `L`; a second absorbs `CM` once `CM ≤ c * L`. No lower growth rate
for `Q` is needed: `log Q ≤ Q` on the entire range `1 < Q`. All exponents are real. -/
theorem micro_error_le {c CM A K B R Q L : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hQ : 1 < Q) (hQA : Q ≤ L ^ A) (hB : A * K + 2 ≤ B) (hCM : CM ≤ c * L) :
    CM * Q ^ K * (R / L ^ B) ≤ c * R * Q / (L * Real.log Q) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hQ₀ := zero_lt_one.trans hQ
  have hqk : Q ^ K ≤ L ^ (A * K) :=
    (Real.rpow_le_rpow hQ₀.le hQA hK).trans_eq (Real.rpow_mul hL₀.le A K).symm
  have hpow : L ^ (A * K) * L * L ≤ L ^ B := calc
    _ = L ^ (A * K + 1 + 1) := by simp only [Real.rpow_add_one hL₀.ne']
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hB])
  have hpay : CM * Q ^ K * L ≤ c * L ^ B := calc
    _ ≤ (c * L * L ^ (A * K)) * L := mul_le_mul_of_nonneg_right
      (mul_le_mul hCM hqk (Real.rpow_nonneg hQ₀.le _) (mul_nonneg hc hL₀.le)) hL₀.le
    _ = c * (L ^ (A * K) * L * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hc
  have hratio : 1 ≤ Q / Real.log Q := (one_le_div₀ (Real.log_pos hQ)).2
    ((Real.log_le_sub_one_of_pos hQ₀).trans (by linarith))
  calc
    _ = (CM * Q ^ K / L ^ B) * R := by ring
    _ ≤ (c / L) * R := mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (Real.rpow_pos_of_pos hL₀ B) hL₀).2 hpay) hR
    _ ≤ (c / L * R) * (Q / Real.log Q) := le_mul_of_one_le_right (by positivity) hratio
    _ = _ := by ring

/-- At radius `R`, uniformly in the micro scale, all finite cofactor data, and all
eligible slopes: first a total lower bound, then its transfer to every double count.
`B` can be chosen after `A, K`. Neither a minimum row length nor a lower bound on
`#S` is required. -/
def BalancedAt (ι : Type*) (u v w c c' A K CM R : ℝ) : Prop :=
  ∀ ⦃Q B : ℝ⦄, 1 < Q → Q ≤ (Real.log R) ^ A → A * K + 2 ≤ B →
    ∀ (M : Finset ι) (len hits : ι → ℝ) ⦃b : ℕ⦄ ⦃VA VU : ℝ⦄,
      0 < b → 0 ≤ VU → (M.card : ℝ) ≤ CM * Q ^ K →
      (∀ m ∈ M, u * len m * VU / ((b.totient : ℝ) * Real.log R) -
        R / (Real.log R) ^ B ≤ hits m) →
      v * (b : ℝ) * R * Q * ((b.totient : ℝ) / b * VA) ≤ ∑ m ∈ M, len m →
      w ≤ Real.log Q * VA * VU →
      c * R * Q / (Real.log R * Real.log Q) ≤ ∑ m ∈ M, hits m ∧
        ∀ (S : Finset ℕ) (score : ℕ → ℝ),
          (∀ P ∈ S, P.Prime ∧ R ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * R) →
          (∑ m ∈ M, hits m) ≤ ∑ P ∈ S, score P →
          c' * (Q / Real.log Q) * (S.card : ℝ) ≤ ∑ P ∈ S, score P

/-- Explicit sufficient cutoff: writing `c = u*v*w/2`, it suffices to take
`R ≥ exp (max 1 (CM/c))`. The coefficients do not involve `A, K, B, CM`. -/
theorem balance_of_exp_le {ι : Type*} {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (A K CM : ℝ) (hK : 0 ≤ K) {R : ℝ}
    (hscale : Real.exp (max 1 (CM / (u * v * w / 2))) ≤ R) :
    BalancedAt ι u v w (u * v * w / 2) (u * v * w / 2 / (2 * Real.log 4)) A K CM R := by
  let c := u * v * w / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 < R := (Real.exp_pos _).trans_le hscale
  have hlog : max 1 (CM / c) ≤ Real.log R := (Real.le_log_iff_exp_le hR).2 hscale
  have hL : 1 ≤ Real.log R := (le_max_left ..).trans hlog
  have hL₀ := zero_lt_one.trans_le hL
  have hCM : CM ≤ c * Real.log R := ((div_le_iff₀ hc).1 ((le_max_right ..).trans hlog)).trans_eq
    (mul_comm _ _)
  intro Q B hQ hQA hB M len hits b VA VU hb hU hM hrow hlen hprod
  have hQ₀ := (zero_lt_one.trans hQ).le
  have hℓ := Real.log_pos hQ
  have herr := (mul_le_mul_of_nonneg_right hM (show 0 ≤ R / (Real.log R) ^ B by positivity)).trans
    (micro_error_le hc.le hR.le hL hK hQ hQA hB hCM)
  have htotal := total_hits_of_error_le hu.le hv.le (Nat.cast_pos.mpr hb)
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb)) hR.le hQ₀ hL₀ hℓ hU hrow hlen hprod herr
  refine ⟨htotal, ?_⟩
  intro S score hS hdouble
  exact mean_score_of_total_hits hc.le (by positivity) hQ₀ hL₀ hℓ
    (prime_slope_card_le ((Real.log_pos_iff hR.le).1 hL₀) S hS) htotal hdouble

/-- Uniform tail in `R`, including fixed `Q = 2`; no assumption `Q → ∞`.
In particular the fixed exponent `A` may be any nonnegative real. -/
theorem eventually_balance {ι : Type*} {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (A K CM : ℝ) (hK : 0 ≤ K) : ∀ᶠ R : ℝ in atTop,
    BalancedAt ι u v w (u * v * w / 2) (u * v * w / 2 / (2 * Real.log 4)) A K CM R :=
  (eventually_ge_atTop _).mono fun _ hR ↦ balance_of_exp_le hu hv hw A K CM hK hR

/-- Quantifier-order version: given absolute positive input constants, **both** positive
output constants are fixed before the micro exponent and the cofactor cardinality bound. -/
theorem exists_balance_constants {ι : Type*} {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ∃ c > 0, ∃ c' > 0, ∀ (A K CM : ℝ), 0 ≤ K →
      ∀ᶠ R : ℝ in atTop, BalancedAt ι u v w c c' A K CM R :=
  ⟨_, by positivity, _, by positivity, eventually_balance hu hv hw⟩

/-- Change from a height cutoff to a radius cutoff. If `H^η ≤ R` for fixed `η > 0`,
a micro upper bound `(log H)^A` costs at most exponent `2*A` in `log R`. The tail is
uniform over *all* such radii, not just a preselected function of `H`. -/
theorem eventually_height_scale {η A : ℝ} (hη : 0 < η) (hA : 0 ≤ A)
    {P : ℝ → Prop} (hP : ∀ᶠ R : ℝ in atTop, P R) :
    ∀ᶠ H : ℝ in atTop, ∀ R : ℝ, H ^ η ≤ R →
      P R ∧ (Real.log H) ^ A ≤ (Real.log R) ^ (2 * A) := by
  obtain ⟨R₀, h₀⟩ := eventually_atTop.1
    (hP.and (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (1 / η))))
  filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop R₀,
    eventually_ge_atTop (1 : ℝ)] with H hHR hH R hR
  obtain ⟨hPR, hlog⟩ := h₀ R (hHR.trans hR)
  refine ⟨hPR, ?_⟩
  have hRlog : 0 ≤ Real.log R := zero_le_one.trans ((le_max_left ..).trans hlog)
  have hH₀ := zero_lt_one.trans_le hH
  have hl : Real.log H ≤ Real.log R / η := (le_div_iff₀ hη).2 (by
    simpa only [Real.log_rpow hH₀, mul_comm η] using
      Real.log_le_log (Real.rpow_pos_of_pos hH₀ η) hR)
  have hs : Real.log H ≤ (Real.log R) ^ (2 : ℝ) := calc
    _ ≤ Real.log R * (1 / η) := by simpa only [div_eq_mul_inv, one_mul] using hl
    _ ≤ Real.log R * Real.log R := mul_le_mul_of_nonneg_left ((le_max_right ..).trans hlog) hRlog
    _ = _ := by rw [Real.rpow_two, sq]
  exact (Real.rpow_le_rpow (Real.log_nonneg hH) hs hA).trans_eq (Real.rpow_mul hRlog 2 A).symm

/-- Height version of `eventually_balance`. For `Q ≤ (log H)^A`, use the second
conjunct to enter `BalancedAt` at `R`; here `B ≥ (2*A)*K + 2` suffices. -/
theorem eventually_balance_height {ι : Type*} {u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) {η A : ℝ} (hη : 0 < η) (hA : 0 ≤ A) (K CM : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ H : ℝ in atTop, ∀ R : ℝ, H ^ η ≤ R →
      BalancedAt ι u v w (u * v * w / 2) (u * v * w / 2 / (2 * Real.log 4)) (2 * A) K CM R ∧
        (Real.log H) ^ A ≤ (Real.log R) ^ (2 * A) :=
  eventually_height_scale hη hA (eventually_balance hu hv hw (2 * A) K CM hK)

end Erdos970.GraphBalance1
