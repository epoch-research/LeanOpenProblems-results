import Submission.Spec
import Submission.VerifiedBounds
import Submission.StrongBounds
import Submission.Westzynthius

/-!
# Unconditional partial results on normalized prime gaps

This file uses the exact definitions in `Submission.Spec`, but neither admitted
statement there. The independently verified module `Submission.VerifiedBounds`
strengthens the finite cluster interval to `[0,1]` and gives cofinal normalized
gaps below every `B > 1`. The independently verified `Submission.StrongBounds`
proves a finite cofinal lower benchmark and nonconvergence of the full sequence.
The independently verified `Submission.Westzynthius` now proves that normalized
gaps are cofinally unbounded, that their extended-real limsup is `⊤`, and that
they tend to `+∞` along a strictly increasing subsequence; see
`normalizedGap_cofinally_unbounded` and `normalizedGap_limsup_eq_top`.
These results do not prove that 0 is a finite limit point or settle the original
universal finite-limit conjecture.

The elementary proofs below give the original, weaker explicit bound.
Chebyshev's lower bound on prime counting implies that, for any
`K > 1 / log 2`, the `n`th prime is eventually at most `K * n * log n`. If all
normalized gaps on a sufficiently long interval were larger than `K + ε`, then
telescoping them would contradict this prime-growth estimate. Compactness and
closedness yield a finite cluster point `C` with `0 ≤ C ≤ 1 / log 2`.
The file also verifies that the `log n` and `log p_n` normalizations have the
same finite limits along strictly increasing indices.
-/

open Filter Real Set Finset
open scoped Topology Asymptotics

namespace Erdos5

/-- A direct consequence of Chebyshev's lower bound, weaker than the PNT. -/
private theorem pi_lower :
    ∀ᶠ x : ℝ in atTop,
      (Real.log 2 / 2) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 8 by positivity)
  filter_upwards [hs, eventually_ge_atTop (8 : ℝ)] with x hsmall hx
  have hxpos : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogx, abs_of_nonneg hxpos.le, id_eq] at hsmall
  have hx2 : x + 2 ≤ 2 * x := by linarith
  have hxlog : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    calc
      Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hx2
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (ne_of_gt hxpos)
  have hlog2x : Real.log 2 ≤ (Real.log 2 / 8) * x := by nlinarith
  have hlogtotal : Real.log (x + 2) ≤ (Real.log 2 / 4) * x := by linarith
  have hmain : (Real.log 2 / 2) * x ≤ (x - 1) * Real.log 2 - Real.log (x + 2) := by
    nlinarith
  have hden : 0 ≤ Real.log x := hlogx
  exact (div_le_div_of_nonneg_right hmain hden).trans (Chebyshev.pi_ge' (by linarith))

/-- Chebyshev already implies p_n ≤ n^(1+δ) eventually, for any positive δ. -/
private theorem nth_prime_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < 1 + δ := by linarith
  have hcoef : 0 < Real.log 2 / (8 * (1 + δ)) := by positivity
  have hs := (isLittleO_log_rpow_atTop hδ).bound hcoef
  have hs' := (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually hs
  have hpowT : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 + δ)) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  have hpi' := hpowT.eventually pi_lower
  filter_upwards [hs', hpi', eventually_ge_atTop 2] with n hsmall hpi hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hpowpos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hnpos δ
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogn.le, abs_of_nonneg hpowpos.le] at hsmall
  have hmul1 : (1 + δ) * Real.log n ≤ (Real.log 2 / 8) * (n : ℝ) ^ δ := by
    calc
      (1 + δ) * Real.log n ≤
          (1 + δ) * ((Real.log 2 / (8 * (1 + δ))) * (n : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left hsmall hd.le
      _ = (Real.log 2 / 8) * (n : ℝ) ^ δ := by field_simp
  have hlogpow : Real.log ((n : ℝ) ^ (1 + δ)) = (1 + δ) * Real.log n :=
    Real.log_rpow hnpos _
  have hpow : (n : ℝ) ^ (1 + δ) = (n : ℝ) * (n : ℝ) ^ δ := by
    rw [Real.rpow_add hnpos, Real.rpow_one]
  have hlargeprod : 0 < Real.log 2 * (n : ℝ) * (n : ℝ) ^ δ := by positivity
  have hcmp : (n : ℝ) * Real.log ((n : ℝ) ^ (1 + δ)) <
      (Real.log 2 / 2) * (n : ℝ) ^ (1 + δ) := by
    rw [hlogpow, hpow]
    have hp := mul_le_mul_of_nonneg_left hmul1 hnpos.le
    nlinarith
  have hden : 0 < Real.log ((n : ℝ) ^ (1 + δ)) := by
    rw [hlogpow]
    positivity
  have hless : (n : ℝ) < (Nat.primeCounting ⌊(n : ℝ) ^ (1 + δ)⌋₊ : ℝ) :=
    ((lt_div_iff₀ hden).2 hcmp).trans_le hpi
  have hnπ : n < Nat.primeCounting ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by exact_mod_cast hless
  have hncount : n < Nat.count Nat.Prime (⌊(n : ℝ) ^ (1 + δ)⌋₊ + 1) := hnπ
  have hnth : Nat.nth Nat.Prime n < ⌊(n : ℝ) ^ (1 + δ)⌋₊ + 1 :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1 hncount
  have hnth_le : Nat.nth Nat.Prime n ≤ ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by omega
  exact (Nat.cast_le.mpr hnth_le).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))

/-- Only a Chebyshev lower bound is needed to compare log p_n and log n. -/
theorem log_prime_over_log_index :
    Tendsto (fun n : ℕ => Real.log (Nat.nth Nat.Prime n) / Real.log n) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogn : 0 < Real.log n := Real.log_pos hn1
    have hpge : (n : ℝ) ≤ Nat.nth Nat.Prime n := by
      exact_mod_cast (show n ≤ Nat.nth Nat.Prime n by
        have ht := Nat.add_two_le_nth_prime n
        omega)
    have hlogp : Real.log n ≤ Real.log (Nat.nth Nat.Prime n) := Real.log_le_log hnpos hpge
    have hratio : (1 : ℝ) ≤ Real.log (Nat.nth Nat.Prime n) / Real.log n := by
      apply (le_div_iff₀ hlogn).2
      simpa using hlogp
    linarith
  · intro b hb
    let δ : ℝ := (b - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    filter_upwards [nth_prime_le_rpow δ hδ, eventually_ge_atTop 2] with n hp hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogn : 0 < Real.log n := Real.log_pos hn1
    have hppos : (0 : ℝ) < Nat.nth Nat.Prime n := by exact_mod_cast (Nat.prime_nth_prime n).pos
    have hlogp : Real.log (Nat.nth Nat.Prime n) ≤ (1 + δ) * Real.log n := by
      calc
        Real.log (Nat.nth Nat.Prime n) ≤ Real.log ((n : ℝ) ^ (1 + δ)) :=
          Real.log_le_log hppos hp
        _ = (1 + δ) * Real.log n := Real.log_rpow hnpos _
    have hratio : Real.log (Nat.nth Nat.Prime n) / Real.log n ≤ 1 + δ := by
      apply (div_le_iff₀ hlogn).2
      simpa [mul_comm] using hlogp
    dsimp [δ] at hratio
    linarith

/-- Chebyshev implies `p_n ≤ K * n * log n` eventually, for `K > 1 / log 2`. -/
theorem nth_prime_growth_above_log_two_inv (K : ℝ) (hK : 1 / Real.log 2 < K) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime n : ℝ) ≤ K * (n : ℝ) * Real.log n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK' : (1 : ℝ) < K * Real.log 2 := (div_lt_iff₀ hlog2).1 hK
  have hpT : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hpplusT : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) hpT
  have hlogdiv : Tendsto (fun x : ℝ => Real.log x / (x - 1)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, sub_eq_add_neg] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num))
  have herr : Tendsto (fun n : ℕ =>
      Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_sub_cancel_right] using hlogdiv.comp hpplusT
  -- The error term in Chebyshev's inequality vanishes, while `log p_n / log n → 1`.
  have hA : Tendsto (fun n : ℕ => Real.log 2 -
      Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ))
      atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds.sub herr)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have hB : Tendsto (fun n : ℕ => (1 + (1 : ℝ) / n) *
      (Real.log (Nat.nth Nat.Prime n) / Real.log n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hinv).mul log_prime_over_log_index
  have hApos : ∀ᶠ n : ℕ in atTop, 0 < Real.log 2 -
      Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).eventually_lt hA hlog2
  have hBlt : ∀ᶠ n : ℕ in atTop, (1 + (1 : ℝ) / n) *
      (Real.log (Nat.nth Nat.Prime n) / Real.log n) <
        K * (Real.log 2 - Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) /
          (Nat.nth Nat.Prime n : ℝ)) := hB.eventually_lt (hA.const_mul K) hK'
  filter_upwards [hApos, hBlt, eventually_ge_atTop 2] with n hApos hBlt hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hppos : 0 < (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have hp1 : 1 < (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).one_lt
  have hlogp : 0 < Real.log (Nat.nth Nat.Prime n) := Real.log_pos hp1
  have hcount : Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  have hpi := Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  rw [hcount] at hpi
  push_cast at hpi
  -- Apply Chebyshev at the nth prime, where the prime count is exactly n + 1.
  have hCheb : (Nat.nth Nat.Prime n : ℝ) * Real.log 2 -
      Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) ≤
        ((n : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n) := (div_le_iff₀ hlogp).1 hpi
  have hCheb' : (Nat.nth Nat.Prime n : ℝ) * (Real.log 2 -
      Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ)) ≤
        ((n : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n) := by
    have hid : (Nat.nth Nat.Prime n : ℝ) * (Real.log 2 -
        Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ)) =
        (Nat.nth Nat.Prime n : ℝ) * Real.log 2 -
          Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) := by
      field_simp
    rw [hid]
    exact hCheb
  have hprodid : ((n : ℝ) * Real.log n) * ((1 + (1 : ℝ) / n) *
      (Real.log (Nat.nth Nat.Prime n) / Real.log n)) =
        ((n : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n) := by
    field_simp
  have hprodlt := mul_lt_mul_of_pos_left hBlt (mul_pos hnpos hlogn)
  rw [hprodid] at hprodlt
  have hmaster : (Nat.nth Nat.Prime n : ℝ) * (Real.log 2 -
      Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ)) <
      (K * ((n : ℝ) * Real.log n)) * (Real.log 2 -
        Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ)) := by
    calc
      _ ≤ ((n : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n) := hCheb'
      _ < ((n : ℝ) * Real.log n) * (K * (Real.log 2 -
          Real.log ((Nat.nth Nat.Prime n : ℝ) + 1) / (Nat.nth Nat.Prime n : ℝ))) := hprodlt
      _ = _ := by ring
  have hfinal := lt_of_mul_lt_mul_right hmaster hApos.le
  simpa only [mul_assoc] using hfinal.le


/-- Every prime gap is strictly positive. -/
theorem primeGap_pos (n : ℕ) : 0 < primeGap n := by
  have h : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
  dsimp [primeGap]
  omega

/-- Every value is nonnegative, including the zero-denominator cases `n = 0, 1`. -/
theorem normalizedGap_nonneg (n : ℕ) : 0 ≤ normalizedGap n := by
  unfold normalizedGap
  exact div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)

/-- The two exceptional zero-denominator indices are the only exact zeros. -/
theorem normalizedGap_eq_zero_iff (n : ℕ) : normalizedGap n = 0 ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    have hn' : 1 < n := by omega
    have hnum : (0 : ℝ) < primeGap n := by exact_mod_cast primeGap_pos n
    have hden : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
    have hg : 0 < normalizedGap n := div_pos hnum hden
    linarith
  · intro h
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl <;> simp [normalizedGap]

private lemma gap_cast (n : ℕ) :
    (primeGap n : ℝ) = (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
  dsimp [primeGap]
  rw [Nat.cast_sub (le_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)))]

/-- On strictly increasing subsequences, the two standard logarithmic normalizations agree. -/
theorem normalizedGap_log_prime_subseq_iff (C : ℝ) (n : ℕ → ℕ) (hn : StrictMono n) :
    Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) ↔
    Tendsto (fun i => (primeGap (n i) : ℝ) /
      Real.log (Nat.nth Nat.Prime (n i))) atTop (𝓝 C) := by
  have hratio : Tendsto (fun i => Real.log (Nat.nth Nat.Prime (n i)) / Real.log (n i))
      atTop (𝓝 1) := log_prime_over_log_index.comp hn.tendsto_atTop
  have hinv : Tendsto (fun i => Real.log (n i) / Real.log (Nat.nth Nat.Prime (n i)))
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hnge : ∀ᶠ i in atTop, 2 ≤ n i :=
    hn.tendsto_atTop.eventually (eventually_ge_atTop 2)
  constructor
  · intro h
    have hp := h.mul hinv
    have heq : (fun i => normalizedGap (n i) *
          (Real.log (n i) / Real.log (Nat.nth Nat.Prime (n i))))
        =ᶠ[atTop] (fun i => (primeGap (n i) : ℝ) / Real.log (Nat.nth Nat.Prime (n i))) := by
      filter_upwards [hnge] with i hi
      have hlogn : Real.log (n i) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (show 1 < n i by omega))).ne'
      dsimp [normalizedGap]
      field_simp
    simpa only [mul_one] using hp.congr' heq
  · intro h
    have hp := h.mul hratio
    have heq : (fun i => ((primeGap (n i) : ℝ) / Real.log (Nat.nth Nat.Prime (n i))) *
          (Real.log (Nat.nth Nat.Prime (n i)) / Real.log (n i)))
        =ᶠ[atTop] (fun i => normalizedGap (n i)) := by
      filter_upwards [hnge] with i _
      have hp1 : (1 : ℝ) < Nat.nth Nat.Prime (n i) := by
        exact_mod_cast (Nat.prime_nth_prime (n i)).one_lt
      have hlogp : Real.log (Nat.nth Nat.Prime (n i)) ≠ 0 := (Real.log_pos hp1).ne'
      dsimp [normalizedGap]
      field_simp
    simpa only [mul_one] using hp.congr' heq

/-- If `p_n ≤ K n log n` eventually, every `B > K` bounds gaps arbitrarily late. -/
theorem frequently_bounded_of_prime_growth (K B : ℝ) (hK : 0 < K) (hKB : K < B)
    (hgrowth : ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime n : ℝ) ≤ K * (n : ℝ) * Real.log n) :
    ∀ N : ℕ, ∃ n, N ≤ n ∧ normalizedGap n ≤ B := by
  intro N
  by_contra hcontra
  push Not at hcontra
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hgrowth
  have hdiff : 0 < B - K := sub_pos.mpr hKB
  have hB : 0 < B := lt_trans hK hKB
  -- Choose a block of length r*m so B*r > K*(r+1).
  obtain ⟨r, hr⟩ := exists_nat_gt (K / (B - K))
  have hrcoeff : K < (r : ℝ) * (B - K) := (div_lt_iff₀ hdiff).mp hr
  have hrposR : 0 < (r : ℝ) := lt_trans (div_pos hK hdiff) hr
  have hrpos : 0 < r := by exact_mod_cast hrposR
  have hcoef : 0 < B * (r : ℝ) - K * ((r : ℝ) + 1) := by nlinarith
  have hlogT : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ m : ℕ in atTop,
      K * ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1) <
        (B * (r : ℝ) - K * ((r : ℝ) + 1)) * Real.log (m : ℝ) :=
    (hlogT.const_mul_atTop hcoef).eventually_gt_atTop _
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hlarge
  let m : ℕ := max 2 (max N (max M T))
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmN : N ≤ m := by dsimp [m]; omega
  have hmM : M ≤ m := by dsimp [m]; omega
  have hmT : T ≤ m := by dsimp [m]; omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hpoint : ∀ i ∈ Finset.range (r * m),
      B * Real.log m < (primeGap (m + i) : ℝ) := by
    intro i _
    have hgap := hcontra (m + i) (by omega)
    have hmi1 : (1 : ℝ) < ((m + i : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < m + i by omega)
    have hlogmi : 0 < Real.log (m + i : ℕ) := Real.log_pos hmi1
    have hlogle : Real.log m ≤ Real.log (m + i : ℕ) := by
      apply Real.log_le_log hmpos
      exact_mod_cast (show m ≤ m + i by omega)
    have hmul : B * Real.log (m + i : ℕ) < (primeGap (m + i) : ℝ) :=
      (lt_div_iff₀ hlogmi).1 hgap
    exact (mul_le_mul_of_nonneg_left hlogle hB.le).trans_lt hmul
  have hsum : ((r * m : ℕ) : ℝ) * (B * Real.log m) <
      ∑ i ∈ Finset.range (r * m), (primeGap (m + i) : ℝ) := by
    have hne : (Finset.range (r * m)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.mul_pos hrpos (by omega))⟩
    simpa using (Finset.sum_lt_sum_of_nonempty hne hpoint)
  -- Consecutive prime gaps telescope across the block.
  have htel : (∑ i ∈ Finset.range (r * m), (primeGap (m + i) : ℝ)) =
      (Nat.nth Nat.Prime (m + r * m) : ℝ) - Nat.nth Nat.Prime m := by
    simp_rw [gap_cast]
    simpa [Nat.add_assoc] using
      (Finset.sum_range_sub (fun i : ℕ => (Nat.nth Nat.Prime (m + i) : ℝ)) (r * m))
  have hcast : ((m + r * m : ℕ) : ℝ) = ((r : ℝ) + 1) * (m : ℝ) := by
    push_cast
    ring
  have hlogend : Real.log ((m + r * m : ℕ) : ℝ) =
      Real.log ((r : ℝ) + 1) + Real.log (m : ℝ) := by
    rw [hcast, Real.log_mul (by positivity) (ne_of_gt hmpos)]
  have hgrowthm : (Nat.nth Nat.Prime (m + r * m) : ℝ) ≤
      K * (((r : ℝ) + 1) * (m : ℝ)) *
        (Real.log ((r : ℝ) + 1) + Real.log m) := by
    have hg := hM (m + r * m) (by omega)
    rw [hlogend, hcast] at hg
    exact hg
  have hclear := mul_lt_mul_of_pos_left (hT m hmT) hmpos
  have hpbound : (Nat.nth Nat.Prime (m + r * m) : ℝ) <
      ((r * m : ℕ) : ℝ) * (B * Real.log m) := by
    push_cast
    nlinarith [hgrowthm, hclear]
  have hpnonneg : (0 : ℝ) ≤ Nat.nth Nat.Prime m := Nat.cast_nonneg _
  rw [htel] at hsum
  linarith

/-- Factorial intervals give arbitrarily large *unnormalized* prime gaps. -/
theorem raw_gaps_unbounded (B N : ℕ) : ∃ n ≥ N, B ≤ primeGap n := by
  let m : ℕ := Nat.nth Nat.Prime N + B + 2
  let a : ℕ := m.factorial
  let k : ℕ := Nat.count Nat.Prime (a + 2)
  have hapos : 0 < a := Nat.factorial_pos _
  have hpN : Nat.nth Nat.Prime N ≤ a := by
    apply le_trans ?_ (Nat.self_le_factorial m)
    dsimp [m]
    omega
  have hNk : N < k := by
    apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2
    change Nat.nth Nat.Prime N < a + 2
    omega
  have hk : 0 < k := by omega
  have hprev : Nat.nth Nat.Prime (k - 1) < a + 2 := by
    apply Nat.nth_lt_of_lt_count
    change k - 1 < k
    omega
  have hnext : a + 2 ≤ Nat.nth Nat.Prime k := by
    exact Nat.le_nth_count Nat.infinite_setOfPred_prime (a + 2)
  have hnext_large : a + B + 2 ≤ Nat.nth Nat.Prime k := by
    by_contra h
    let d : ℕ := Nat.nth Nat.Prime k - a
    have hd2 : 2 ≤ d := by dsimp [d]; omega
    have hdm : d ≤ m := by dsimp [d, m]; omega
    have hda : d ∣ a := Nat.dvd_factorial (by omega) hdm
    have hdp : d ∣ Nat.nth Nat.Prime k := by
      have hdecomp : Nat.nth Nat.Prime k = a + d := by dsimp [d]; omega
      rw [hdecomp]
      exact dvd_add hda (dvd_refl d)
    have hdlt : d < Nat.nth Nat.Prime k := by dsimp [d]; omega
    exact (Nat.not_prime_of_dvd_of_lt hdp hd2 hdlt) (Nat.prime_nth_prime k)
  refine ⟨k - 1, by omega, ?_⟩
  dsimp [primeGap]
  have hks : k - 1 + 1 = k := by omega
  rw [hks]
  omega

/-- Infinitely many gaps bounded by a fixed integer would make 0 a limit point. -/
theorem zero_limit_of_bounded_raw_gaps (B : ℕ)
    (hB : ∀ N : ℕ, ∃ n, N ≤ n ∧ primeGap n ≤ B) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 0) := by
  have hf : ∃ᶠ n : ℕ in atTop, primeGap n ≤ B := Filter.frequently_atTop.2 hB
  obtain ⟨n, hn, hgap⟩ := Filter.extraction_of_frequently_atTop hf
  refine ⟨n, hn, ?_⟩
  have hlog : Tendsto (fun i : ℕ => Real.log (n i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop)
  have hbound : Tendsto (fun i : ℕ => (B : ℝ) / Real.log (n i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine squeeze_zero' (Filter.Eventually.of_forall fun i => normalizedGap_nonneg (n i)) ?_ hbound
  apply Filter.Eventually.of_forall
  intro i
  dsimp [normalizedGap]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hgap i) (Real.log_natCast_nonneg _)

/-- A finite cluster point is exactly a limit along strictly increasing indices. -/
theorem subseq_iff_mem_limitPointSet (C : ℝ) :
    (∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) ↔ C ∈ limitPointSet := by
  change (∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) ↔
    MapClusterPt C atTop normalizedGap
  constructor
  · rintro ⟨n, hn, hlim⟩
    exact MapClusterPt.of_comp hn.tendsto_atTop hlim.mapClusterPt
  · intro h
    simpa only [Function.comp_def] using h.tendsto_subseq

/-- A subsequential limit is characterized by arbitrarily late approximations. -/
theorem subseq_iff_unbounded_approximants (C : ℝ) :
    (∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n, N ≤ n ∧ |normalizedGap n - C| < ε) := by
  rw [subseq_iff_mem_limitPointSet]
  change MapClusterPt C atTop normalizedGap ↔ _
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  simp only [Filter.frequently_atTop, Metric.mem_ball, Real.dist_eq]

/-- The set of finite cluster points is closed. -/
theorem limitPointSet_closed : IsClosed limitPointSet := by
  exact isClosed_setOfPred_clusterPt

/-- Every finite cluster point is nonnegative. -/
theorem limitPointSet_nonnegative : limitPointSet ⊆ Set.Ici 0 := by
  intro C hC
  exact isClosed_Ici.mem_of_mapClusterPt hC
    (Filter.Eventually.of_forall normalizedGap_nonneg)

/-- Reformulation of the universal subsequential-limit statement, without using it. -/
theorem all_limits_iff_limitPointSet_eq :
    (∀ C : ℝ, 0 ≤ C → ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) ↔
      limitPointSet = Set.Ici 0 := by
  constructor
  · intro h
    apply Set.Subset.antisymm limitPointSet_nonnegative
    intro C hC
    exact (subseq_iff_mem_limitPointSet C).mp (h C hC)
  · intro h C hC
    apply (subseq_iff_mem_limitPointSet C).mpr
    rw [h]
    exact hC

/-- It suffices to establish the limit-point assertion at every positive rational. -/
theorem all_limits_of_positive_rationals
    (h : ∀ q : ℚ, 0 < q → MapClusterPt (q : ℝ) atTop normalizedGap) :
    ∀ C : ℝ, 0 ≤ C → ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  intro C hC
  obtain ⟨q, _, hq, hq_lim⟩ := Real.exists_seq_rat_strictAnti_tendsto C
  have hmem : C ∈ limitPointSet := by
    apply limitPointSet_closed.mem_of_tendsto hq_lim
    filter_upwards with i
    apply h (q i)
    have hpos : (0 : ℝ) < (q i : ℝ) := lt_of_le_of_lt hC (hq i)
    exact_mod_cast hpos
  exact (subseq_iff_mem_limitPointSet C).2 hmem

/-- The negated universal statement amounts to an eventual forbidden rational interval. -/
theorem not_all_limits_iff_forbidden_rational_interval :
    (¬ ∀ C : ℝ, 0 ≤ C → ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) ↔
    (∃ q : ℚ, 0 < q ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ n ≥ N, ε ≤ |normalizedGap n - (q : ℝ)|) := by
  classical
  constructor
  · intro h
    have hnot : ¬ ∀ q : ℚ, 0 < q → MapClusterPt (q : ℝ) atTop normalizedGap := by
      intro hq
      exact h (all_limits_of_positive_rationals hq)
    push Not at hnot
    obtain ⟨q, hq, hnotq⟩ := hnot
    have hequiv : MapClusterPt (q : ℝ) atTop normalizedGap ↔
        ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
          ∃ n, N ≤ n ∧ |normalizedGap n - (q : ℝ)| < ε := by
      rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
      simp only [Filter.frequently_atTop, Metric.mem_ball, Real.dist_eq]
    rw [hequiv] at hnotq
    push Not at hnotq
    obtain ⟨ε, hε, N, hN⟩ := hnotq
    exact ⟨q, hq, ε, hε, N, hN⟩
  · rintro ⟨q, hq, ε, hε, N, hN⟩ hall
    have hq_nonneg : (0 : ℝ) ≤ q := by exact_mod_cast (le_of_lt hq)
    obtain ⟨n, hn, hlim⟩ := hall (q : ℝ) hq_nonneg
    obtain ⟨m, hm, hnear⟩ := (subseq_iff_unbounded_approximants (q : ℝ)).1
      ⟨n, hn, hlim⟩ ε hε N
    exact (not_le_of_gt hnear) (hN m hm)

private theorem frequently_le_above_log_two_inv (B : ℝ) (hB : 1 / Real.log 2 < B) :
    ∀ N : ℕ, ∃ n, N ≤ n ∧ normalizedGap n ≤ B := by
  let K : ℝ := (1 / Real.log 2 + B) / 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : (0 : ℝ) < 1 / Real.log 2 := by positivity
  have hRK : 1 / Real.log 2 < K := by dsimp [K]; linarith
  have hK : 0 < K := hR.trans hRK
  have hKB : K < B := by dsimp [K]; linarith
  exact frequently_bounded_of_prime_growth K B hK hKB (nth_prime_growth_above_log_two_inv K hRK)

/-- Every bound larger than `1 / log 2` occurs infinitely often as a strict bound. -/
theorem normalizedGap_frequently_lt (B : ℝ) (hB : 1 / Real.log 2 < B) :
    ∀ N : ℕ, ∃ n, N ≤ n ∧ normalizedGap n < B := by
  let B' : ℝ := (1 / Real.log 2 + B) / 2
  have hBB' : 1 / Real.log 2 < B' := by dsimp [B']; linarith
  have hB'B : B' < B := by dsimp [B']; linarith
  intro N
  obtain ⟨n, hn, hgap⟩ := frequently_le_above_log_two_inv B' hBB' N
  exact ⟨n, hn, hgap.trans_lt hB'B⟩

private theorem exists_cluster_point_of_frequently_le (B : ℝ)
    (hB : ∀ N : ℕ, ∃ n, N ≤ n ∧ normalizedGap n ≤ B) :
    ∃ C ∈ limitPointSet, C ≤ B := by
  have hf : ∃ᶠ n : ℕ in atTop, normalizedGap n ∈ Set.Icc 0 B := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hbound⟩ := hB N
    exact ⟨n, hn, normalizedGap_nonneg n, hbound⟩
  obtain ⟨C, hC, n, hn, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) B)).tendsto_subseq' hf
  have hC' : C ∈ limitPointSet := (subseq_iff_mem_limitPointSet C).mp
    ⟨n, hn, by simpa only [Function.comp_def] using hlim⟩
  exact ⟨C, hC', hC.2⟩

/-- Frequent bounds strictly above `L` give a subsequential limit in `[0,L]`. -/
private theorem finite_cluster_of_frequent_bounds (L : ℝ)
    (hfreq : ∀ B : ℝ, L < B → ∀ N : ℕ, ∃ n, N ≤ n ∧ normalizedGap n ≤ B) :
    ∃ C : ℝ, C ∈ Set.Icc 0 L ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  have hne : limitPointSet.Nonempty := by
    obtain ⟨C, hC, _⟩ := exists_cluster_point_of_frequently_le (L + 1)
      (hfreq _ (by linarith))
    exact ⟨C, hC⟩
  have hbdd : BddBelow limitPointSet := by
    refine ⟨0, ?_⟩
    intro C hC
    exact limitPointSet_nonnegative hC
  -- The nonempty closed cluster set is bounded below, hence contains its infimum.
  have hC : sInf limitPointSet ∈ limitPointSet := limitPointSet_closed.csInf_mem hne hbdd
  have hC0 : 0 ≤ sInf limitPointSet := limitPointSet_nonnegative hC
  have hCbound : sInf limitPointSet ≤ L := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨C, hCmem, hCbound⟩ := exists_cluster_point_of_frequently_le (L + ε)
      (hfreq _ (by linarith))
    exact (csInf_le hbdd hCmem).trans hCbound
  obtain ⟨n, hn, hlim⟩ := (subseq_iff_mem_limitPointSet _).mpr hC
  exact ⟨sInf limitPointSet, ⟨hC0, hCbound⟩, n, hn, hlim⟩

/-- Averaging and compactness retain the constant in an eventual prime-growth bound. -/
theorem finite_cluster_of_prime_growth (K : ℝ) (hK : 0 < K)
    (hgrowth : ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime n : ℝ) ≤ K * (n : ℝ) * Real.log n) :
    ∃ C : ℝ, C ∈ Set.Icc 0 K ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  apply finite_cluster_of_frequent_bounds K
  intro B hKB
  exact frequently_bounded_of_prime_growth K B hK hKB hgrowth

/-- Unconditionally, a finite normalized-gap limit exists in `[0, 1 / log 2]`. -/
theorem exists_bounded_subsequential_limit :
    ∃ C : ℝ, C ∈ Set.Icc 0 (1 / Real.log 2) ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) :=
  finite_cluster_of_frequent_bounds (1 / Real.log 2) frequently_le_above_log_two_inv

/-- The exact `limitPointSet` meets the explicit interval. -/
theorem exists_cluster_point_in_explicit_interval :
    ∃ C ∈ limitPointSet, C ∈ Set.Icc 0 (1 / Real.log 2) := by
  obtain ⟨C, hC, n, hn, hlim⟩ := exists_bounded_subsequential_limit
  exact ⟨C, (subseq_iff_mem_limitPointSet C).mp ⟨n, hn, hlim⟩, hC⟩

/-- A convenient rational numerical bound: the limit can be chosen below `3/2`. -/
theorem exists_subsequential_limit_lt_three_halves :
    ∃ C : ℝ, 0 ≤ C ∧ C < 3 / 2 ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbound : (2 : ℝ) / 3 < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hconst : 1 / Real.log 2 < (3 : ℝ) / 2 := by
    apply (div_lt_iff₀ hlog2).mpr
    linarith
  obtain ⟨C, hC, n, hn, hlim⟩ := exists_bounded_subsequential_limit
  exact ⟨C, hC.1, hC.2.trans_lt hconst, n, hn, hlim⟩

end Erdos5
