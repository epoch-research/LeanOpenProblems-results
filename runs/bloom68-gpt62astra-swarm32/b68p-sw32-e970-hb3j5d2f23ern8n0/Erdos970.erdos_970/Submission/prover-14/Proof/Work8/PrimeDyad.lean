/-
The small-prime product estimate adapts the proof in Mathlib/NumberTheory/Bertrand.lean.
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the mathlib file LICENSE.
-/
import Submission.Proof.Work8.GridBase

/-! # Primes in full dyads

A quantitative version of the elementary central-binomial argument in
`Mathlib.NumberTheory.Bertrand`. The upper-end contribution is retained, not
assumed empty. The dyads here are left closed and right open throughout.

`exists_primeIco_card_lower` gives the integral estimate with `c = log 4 / 6`.
`eventually_primeDyad_sample_size` supplies the sampler hypotheses, and
`eventually_primeDyad_ratio_harmonic` bounds the cost of averaging over primes.
-/

namespace Box8
open Filter Real Finset

/-- The term absent in the usual proof of Bertrand's postulate is bounded by
`(2*n)^k`, where `k` counts actual primes of `[n, 2*n)`. -/
theorem centralBinom_le_primeIco (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) *
      (2*n)^((Ico n (2*n)).filter Nat.Prime).card := by
  let S := (range (2*n/3 + 1)).filter Nat.Prime
  let D := (Ico n (2*n)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hn2 : 0 < 2*n := by omega
  have hdis : Disjoint S D := by
    apply disjoint_left.mpr
    intro p hp hq
    simp only [S, D, mem_filter, mem_range, mem_Ico] at hp hq
    omega
  -- Except for the nonprime endpoint `2*n`, a missing prime is in `(2*n/3, n)`.
  have hfac : (∏ p ∈ S ∪ D, f p) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    apply prod_subset
    · intro p hp
      simp only [S, D, mem_union, mem_filter, mem_range, mem_Ico] at hp ⊢
      omega
    · intro p hp hmiss
      by_cases hpr : p.Prime
      · have hend : p ≠ 2*n := fun h => (Nat.not_prime_mul (by decide) (by omega)) (h ▸ hpr)
        simp only [S, D, mem_union, mem_filter, mem_range, mem_Ico, hpr, and_true] at hmiss
        have hp' := mem_range.mp hp
        simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn
          (show p ≤ n by omega) (show 2*n < 3*p by omega), pow_zero]
      · simp [f, Nat.factorization_eq_zero_of_not_prime _ hpr]
  have hS : ∏ p ∈ S, f p ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) := by
    rw [← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · refine (prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le hn2 : f p ≤ 2*n)).trans ?_
      rw [prod_const]
      apply pow_right_mono₀ hn2
      calc
        _ ≤ (Icc 1 (Nat.sqrt (2*n))).card := by
          apply card_le_card
          intro p hp
          obtain ⟨hp, h⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le, h⟩
        _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hp, hs⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (mem_filter.mp hp).2.one_le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hs))
      · exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
          (mem_filter.mp hp).2.one_le
  have hD : ∏ p ∈ D, f p ≤ (2*n)^D.card := by
    rw [← prod_const]
    exact prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le hn2
  rw [← hfac, prod_union hdis]
  exact Nat.mul_le_mul hS hD

private theorem eventually_log_le_mul_rpow {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log x ≤ c * x^r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hc, eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_of_nonneg (log_nonneg hx),
    Real.norm_of_nonneg (rpow_nonneg (by linarith : 0 ≤ x) _)] using h

/-- A uniform positive constant for every sufficiently large integral dyad, not
only for dyads with a chosen prime in them. -/
theorem eventually_primeIco_card_lower : ∀ᶠ n : ℕ in atTop,
    (log 4 / 6) * n / log (2*(n:ℝ)) ≤ (((Ico n (2*n)).filter Nat.Prime).card : ℝ) := by
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 4, ht.eventually (eventually_log_le_mul_rpow
    (by norm_num : (0:ℝ) < 1/2) (show 0 < log 4/24 by positivity))] with n hn hs
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) < 2*n := by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  have hlog := log_pos hn1
  have hnlog := log_le_log hn0 (show (n:ℝ) ≤ 2*n by linarith)
  let k := ((Ico n (2*n)).filter Nat.Prime).card
  have hnat := (Nat.four_pow_lt_mul_centralBinom n hn).le.trans
    (Nat.mul_le_mul_left n (centralBinom_le_primeIco n (by omega)))
  have hreal : (4:ℝ)^n ≤ n * ((2*(n:ℝ))^(Nat.sqrt (2*n)) * 4^(2*n/3 : ℕ) * (2*n)^k) := by
    exact_mod_cast hnat
  have h := log_le_log (by positivity) hreal
  rw [log_pow, log_mul, log_mul, log_mul, log_pow, log_pow, log_pow] at h <;> try positivity
  have hsq : (Nat.sqrt (2*n) : ℝ) ≤ √(2*(n:ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (nat_sqrt_le_real_sqrt (a := 2*n))
  have hthird : ((2*n/3 : ℕ) : ℝ) ≤ 2*(n:ℝ)/3 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 2*n) (n := 3))
  have hmain := mul_le_mul_of_nonneg_right hthird h4.le
  have hsqlog := mul_le_mul_of_nonneg_right hsq hlog.le
  rw [← sqrt_eq_rpow] at hs
  -- For large `n`, the small-prime term and the extra `log n` together
  -- cost at most `(log 4/6)*n`, leaving that much for the full dyad.
  have he : log (2*(n:ℝ)) + √(2*(n:ℝ)) * log (2*(n:ℝ)) ≤ (log 4/6)*n := by
    have h1 := mul_le_mul_of_nonneg_right (one_le_sqrt.mpr hn1.le) hlog.le
    have h2 := mul_le_mul_of_nonneg_left hs (sqrt_nonneg (2*(n:ℝ)))
    nlinarith only [h1, h2, congrArg (fun t : ℝ => (log 4 / 24) * t)
      (sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ)))]
  apply (div_le_iff₀ hlog).mpr
  change (log 4/6)*(n:ℝ) ≤ (k:ℝ)*log (2*n)
  linarith only [h, hnlog, hmain, hsqlog, he]

/-- Existential form of the integral dyad estimate. -/
theorem exists_primeIco_card_lower : ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    c * n / log (2*(n:ℝ)) ≤ (((Ico n (2*n)).filter Nat.Prime).card : ℝ) :=
  ⟨log 4/6, by positivity, eventually_primeIco_card_lower⟩

theorem primeDyad_eq_primeIco (b : ℕ) : primeDyad b = (Ico (2^b) (2*2^b)).filter Nat.Prime := by
  simp only [primeDyad, pow_succ, Nat.mul_comm (2^b) 2]

/-- The threshold is on the lower endpoint (not on a masked part of the bin). -/
theorem primeDyad_card_lower_of_large : ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ 2^b →
    (log 4/6) * (2:ℝ)^b / log (2*(2:ℝ)^b) ≤ ((primeDyad b).card : ℝ) := by
  obtain ⟨n₀, h⟩ := eventually_atTop.mp eventually_primeIco_card_lower
  refine ⟨n₀, fun b hb => ?_⟩
  simpa only [primeDyad_eq_primeIco, Nat.cast_pow, Nat.cast_ofNat] using h (2^b) hb

/-- On a power-of-two bin the logarithms cancel exactly. -/
theorem primeDyad_card_lower_index : ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ 2^b →
    (2:ℝ)^b / (3*((b:ℝ)+1)) ≤ ((primeDyad b).card : ℝ) := by
  obtain ⟨n₀, h⟩ := primeDyad_card_lower_of_large
  refine ⟨n₀, fun b hb => ?_⟩
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hfour : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, log_pow]; norm_num
  have hd : log (2*(2:ℝ)^b) = ((b:ℝ)+1)*log 2 := by
    rw [log_mul (by norm_num) (by positivity), log_pow]; ring
  apply le_trans _ (h b hb)
  apply le_of_eq
  rw [hfour, hd]
  field_simp
  ring

private theorem eventually_of_rpow_le_dyad {u : ℝ} (hu : 0 < u) {P : ℕ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, P n) : ∀ᶠ L : ℝ in atTop,
    ∀ b : ℕ, L^u ≤ (2:ℝ)^b → P (2^b) := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_rpow_atTop hu).eventually_ge_atTop (n₀ : ℝ)] with L hL b hb
  exact h₀ _ (by exact_mod_cast hL.trans hb)

/-- Uniform in the bin, with no upper bound on its size. -/
theorem eventually_primeDyad_card_lower {u : ℝ} (hu : 0 < u) : ∀ᶠ L : ℝ in atTop,
    ∀ b : ℕ, L^u ≤ (2:ℝ)^b →
      (log 4/6) * (2:ℝ)^b / log (2*(2:ℝ)^b) ≤ ((primeDyad b).card : ℝ) := by
  simpa only [primeDyad_eq_primeIco, Nat.cast_pow, Nat.cast_ofNat] using
    eventually_of_rpow_le_dyad hu eventually_primeIco_card_lower

/-- Sublinear powers are eventually available in each full integral bin. -/
theorem eventually_primeIco_card_ge_rpow {a : ℝ} (ha : a < 1) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^a ≤ (((Ico n (2*n)).filter Nat.Prime).card : ℝ) := by
  have h4 : 0 < log 4 := log_pos (by norm_num)
  filter_upwards [eventually_primeIco_card_lower, eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_log_le_mul_rpow (sub_pos.mpr ha)
      (show 0 < log 4/12 by positivity))] with n hc hn hs
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine le_trans ((le_div_iff₀ (log_pos (by linarith : (1:ℝ) < 2*n))).mpr ?_) hc
  have hlog : log (2*(n:ℝ)) ≤ 2*(log 4/12 * (n:ℝ)^(1-a)) := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ) < 2) h2, hs]
  calc
    (n:ℝ)^a * log (2*n) ≤ (n:ℝ)^a * (2*(log 4/12 * (n:ℝ)^(1-a))) := by gcongr
    _ = (log 4/6) * ((n:ℝ)^a * (n:ℝ)^(1-a)) := by ring
    _ = _ := by rw [← rpow_add hn0, add_sub_cancel, rpow_one]

/-- Room for a power-sized sample. Only the lower edge is needed; in particular
the onset does not depend on an upper scale or the number of axes. -/
theorem eventually_primeDyad_card_ge_rpow {κ u : ℝ} (hκ : 0 ≤ κ) (hκu : κ < u) :
    ∀ᶠ L : ℝ in atTop, ∀ b : ℕ, L^u ≤ (2:ℝ)^b → L^κ ≤ ((primeDyad b).card : ℝ) := by
  have hu := hκ.trans_lt hκu
  have ha : κ/u < 1 := (div_lt_one hu).mpr hκu
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_of_rpow_le_dyad hu (eventually_primeIco_card_ge_rpow ha)] with L hL h b hb
  have hc : ((2:ℝ)^b)^(κ/u) ≤ ((primeDyad b).card : ℝ) := by
    simpa only [primeDyad_eq_primeIco, Nat.cast_pow, Nat.cast_ofNat] using h b hb
  calc
    L^κ = (L^u)^(κ/u) := by
      rw [← rpow_mul (by linarith : 0 ≤ L), mul_div_cancel₀ _ hu.ne']
    _ ≤ ((2:ℝ)^b)^(κ/u) := rpow_le_rpow (rpow_nonneg (by linarith) _) hb (div_nonneg hκ hu.le)
    _ ≤ _ := hc

/-- Direct `hK` and `hsize` inputs for a without-replacement grid sampler. -/
theorem eventually_primeDyad_sample_size {κ u : ℝ} (hκ : 0 ≤ κ) (hκu : κ < u) :
    ∀ᶠ L : ℝ in atTop, ∀ b : ℕ, L^u ≤ (2:ℝ)^b →
      0 < ⌊L^κ⌋₊ ∧ ⌊L^κ⌋₊ ≤ (primeDyad b).card := by
  filter_upwards [eventually_primeDyad_card_ge_rpow hκ hκu, eventually_ge_atTop (1:ℝ)]
    with L h hL b hb
  exact ⟨Nat.floor_pos.mpr (one_le_rpow hL hκ), Nat.floor_le_of_le (h b hb)⟩

/-- In particular one can take `K = ⌊√L⌋` on every such axis simultaneously. -/
theorem eventually_primeDyad_sqrt_sample {u : ℝ} (hu : 1 < u) :
    ∀ᶠ L : ℝ in atTop, ∀ b : ℕ, L^u ≤ (2:ℝ)^b →
      0 < ⌊√L⌋₊ ∧ ⌊√L⌋₊ ≤ (primeDyad b).card := by
  simpa only [sqrt_eq_rpow] using
    eventually_primeDyad_sample_size (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 < u by linarith)

/-- Count-to-harmonic conversion for *any* subset, in particular the subset
of a target bin on which a word agrees. -/
theorem primeDyad_card_div_le_harmonic {b : ℕ} {A : Finset ℕ} (hA : A ⊆ primeDyad b) :
    (A.card : ℝ) / (2*(2:ℝ)^b) ≤ ∑ p ∈ A, 1/(p:ℝ) := by
  calc
    (A.card : ℝ) / (2*(2:ℝ)^b) = ∑ _p ∈ A, 1/(2*(2:ℝ)^b) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      have h := hA hp
      rw [primeDyad_eq_primeIco, mem_filter, mem_Ico] at h
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr h.2.pos) (by exact_mod_cast h.1.2.le)

/-- A density lower bound among the primes gives an unnormalized harmonic gain
with only the loss `2*R`, where `P ≤ R * #S` and `P = 2^b`. -/
theorem primeDyad_harmonic_of_density {b : ℕ} {A : Finset ℕ} {δ R : ℝ} (hR : 0 < R)
    (hδ : 0 ≤ δ) (hA : A ⊆ primeDyad b) (hw : (2:ℝ)^b ≤ R * (primeDyad b).card)
    (hf : δ * (primeDyad b).card ≤ A.card) : δ/(2*R) ≤ ∑ p ∈ A, 1/(p:ℝ) := by
  apply le_trans _ (primeDyad_card_div_le_harmonic hA)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hw hδ, mul_le_mul_of_nonneg_left hf hR.le]

/-- Logarithmic cost for a bin with lower edge `P ≤ 4 L^V`. The harmless
factor four allows the padding present in a full dyadic projection. -/
noncomputable def primeDyadLogCost (V : ℝ) : ℝ := 6*(V+3) / log 4

theorem primeDyadLogCost_pos {V : ℝ} (hV : 0 ≤ V) : 0 < primeDyadLogCost V := by
  unfold primeDyadLogCost
  positivity

private theorem log_two_mul_pow_le {L V : ℝ} {b : ℕ} (hL : 2 ≤ L)
    (hb : (2:ℝ)^b ≤ 4*L^V) : log (2*(2:ℝ)^b) ≤ (V+3)*log L := by
  have hL0 : 0 < L := by linarith
  calc
    log (2*(2:ℝ)^b) ≤ log (8*L^V) := log_le_log (by positivity) (by linarith only [hb])
    _ = 3*log 2 + V*log L := by
      rw [log_mul (by norm_num) (rpow_pos_of_pos hL0 _).ne', log_rpow hL0,
        show (8:ℝ) = 2^(3:ℕ) by norm_num, log_pow]
      norm_num
    _ ≤ _ := by linarith only [log_le_log (by norm_num : (0:ℝ) < 2) hL]

/-- Alphabet cost in multiplicative form, with the constant independent of `u`
and the bin index. The inequalities may be used on all axes at the same `L`. -/
theorem eventually_primeDyad_width_le {u : ℝ} (hu : 0 < u) (V : ℝ) : ∀ᶠ L : ℝ in atTop,
    ∀ b : ℕ, L^u ≤ (2:ℝ)^b → (2:ℝ)^b ≤ 4*L^V →
      (2:ℝ)^b ≤ primeDyadLogCost V * log L * (primeDyad b).card := by
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_primeDyad_card_lower hu]
    with L hL h b hlo hhi
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have hpos : 0 < log (2*(2:ℝ)^b) :=
    log_pos (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b)])
  have hc := (div_le_iff₀ hpos).mp (h b hlo)
  have hlog := mul_le_mul_of_nonneg_left (log_two_mul_pow_le hL hhi)
    (Nat.cast_nonneg (α := ℝ) (primeDyad b).card)
  calc
    (2:ℝ)^b = (6/log 4) * (log 4/6 * (2:ℝ)^b) := by field_simp
    _ ≤ (6/log 4) * ((primeDyad b).card * ((V+3)*log L)) := by
      exact mul_le_mul_of_nonneg_left (hc.trans hlog) (by positivity)
    _ = _ := by unfold primeDyadLogCost; ring

/-- Ratio for averaging alphabet energies, and harmonic mass for sampling.
The constants depend only on `V`. For an agreement subset, instead apply
`primeDyad_harmonic_of_density` to `eventually_primeDyad_width_le`. -/
theorem eventually_primeDyad_ratio_harmonic {u V : ℝ} (hu : 0 < u) (hV : 0 ≤ V) :
    ∀ᶠ L : ℝ in atTop, ∀ b : ℕ, L^u ≤ (2:ℝ)^b → (2:ℝ)^b ≤ 4*L^V →
      (2:ℝ)^b / (primeDyad b).card ≤ primeDyadLogCost V * (1 + log L) ∧
      (1/(2*primeDyadLogCost V))/log L ≤ ∑ p ∈ primeDyad b, 1/(p:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_primeDyad_width_le hu V]
    with L hL h b hlo hhi
  have hw := h b hlo hhi
  have hC := primeDyadLogCost_pos hV
  have hR := mul_pos hC (log_pos hL)
  have hd := (mul_pos_iff_of_pos_left hR).mp ((pow_pos (by norm_num : (0:ℝ) < 2) b).trans_le hw)
  constructor
  · exact ((div_le_iff₀ hd).mpr hw).trans (by linarith only [hC])
  · simpa only [div_div, mul_assoc] using
      primeDyad_harmonic_of_density hR zero_le_one (Subset.rfl (s := primeDyad b)) hw (by simp)

end Box8
