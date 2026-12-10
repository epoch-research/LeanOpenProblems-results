import Submission.Proof.W14.Bands

/-! # The probability measure on the full micro-prime band

The support is closed at **both** ends. No label, decoder or row parameter is used to
choose the support or to normalize the measure. The only input for the total-mass
bounds is `OpenMertens`. -/

namespace Pass31.Macro14
noncomputable section
open Finset Real Filter

/-- Primes in the closed real interval `[lo, hi]`. -/
def closedPrimes (lo hi : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊hi⌋₊).filter (fun p : ℕ => lo ≤ (p : ℝ))

@[simp] theorem mem_closedPrimes {lo hi : ℝ} {p : ℕ} :
    p ∈ closedPrimes lo hi ↔ p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi := by
  simp only [closedPrimes, mem_filter, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨hu, hp⟩, hl⟩ => ⟨hp, hl, (Nat.le_floor_iff' hp.ne_zero).mp hu⟩,
    fun ⟨hp, hl, hu⟩ => ⟨⟨Nat.le_floor hu, hp⟩, hl⟩⟩

/-- All the micro primes, not just the primes of a successful decoding dyad. -/
def microSet (X : ℝ) (k : ℕ) : Finset ℕ :=
  closedPrimes ((log X) ^ (40 * k)) ((log X) ^ (60 * k))

@[simp] theorem mem_microSet {X : ℝ} {k p : ℕ} : p ∈ microSet X k ↔
    p.Prime ∧ (log X) ^ (40 * k) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (log X) ^ (60 * k) :=
  mem_closedPrimes

theorem microSet_prime_lower {X : ℝ} {k p : ℕ} (hp : p ∈ microSet X k) :
    p.Prime ∧ (log X) ^ (40*k) ≤ (p : ℝ) :=
  ⟨(mem_microSet.mp hp).1, (mem_microSet.mp hp).2.1⟩

/-- `Room.microMin` uses real powers. -/
theorem mem_microSet_rpow {X : ℝ} {k p : ℕ} : p ∈ microSet X k ↔
    p.Prime ∧ (log X) ^ (40 * (k : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (log X) ^ (60 * (k : ℝ)) := by
  simpa only [← Nat.cast_ofNat (R := ℝ) (n := 40), ← Nat.cast_ofNat (R := ℝ) (n := 60),
    ← Nat.cast_mul, rpow_natCast] using (@mem_microSet X k p)

/-- The unnormalized reciprocal mass of the whole band. -/
def microMass (X : ℝ) (k : ℕ) : ℝ := ∑ p ∈ microSet X k, 1 / (p : ℝ)

/-- The harmonic probability weights when `microMass X k > 0`. -/
def microWeight (X : ℝ) (k p : ℕ) : ℝ := (1 / microMass X k) / (p : ℝ)

private theorem window_bounds (hM : OpenMertens) : ∀ᶠ y : ℝ in atTop,
    1/6 ≤ ∑ p ∈ closedPrimes (y^40) (y^60), (1 : ℝ)/p ∧
    (∑ p ∈ closedPrimes (y^40) (y^60), (1 : ℝ)/p) ≤ 1 := by
  have hband := band_mass_lower hM (a := 40) (b := 60) (by norm_num) (by norm_num)
  obtain ⟨M, _, h⟩ := hM
  filter_upwards [hband, eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop M]
    with y hband hy hM
  have hlog := log_pos hy
  let U := closedPrimes (y^40) (y^60)
  change 1/6 ≤ ∑ p ∈ U, (1 : ℝ)/p ∧ (∑ p ∈ U, (1 : ℝ)/p) ≤ 1
  constructor
  · have hs : band y 40 60 ⊆ U := by
      intro p hp
      obtain ⟨hp, hl, hu⟩ := mem_band.mp hp
      exact mem_closedPrimes.mpr ⟨hp, by simpa using hl, by simpa using hu.le⟩
    exact (by norm_num at hband ⊢; exact hband : 1/6 ≤ ∑ p ∈ band y 40 60, (1 : ℝ)/p).trans
      (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
  · let V := Nat.primesBelow ⌈exp (61 * log y)⌉₊
    have hs : U ⊆ V := by
      intro p hp
      obtain ⟨hp, _, hu⟩ := mem_closedPrimes.mp hp
      apply Nat.mem_primesBelow.mpr
      refine ⟨Nat.lt_ceil.mpr (hu.trans_lt ?_), hp⟩
      rw [← log_lt_log_iff (by positivity) (exp_pos _), log_exp, log_pow]
      norm_num; linarith
    have hpre : (∑ p ∈ V, log (p : ℝ)/p) ≤ 61 * log y + M := by
      have hh := (abs_le.mp (h (61 * log y) (by positivity))).2
      dsimp only [V]; linarith only [hh]
    -- Subtract the open prefix strictly below the lower endpoint. In particular we
    -- can take `C = 1`, so raw mass never decreases on normalizing this band.
    let V₀ := Nat.primesBelow ⌈exp (40 * log y)⌉₊
    have hlow : 40 * log y - M ≤ ∑ p ∈ V₀, log (p : ℝ)/p := by
      have hh := (abs_le.mp (h (40 * log y) (by positivity))).1
      dsimp only [V₀]; linarith only [hh]
    have he : exp (40 * log y) = y^40 := by
      rw [← exp_log (by positivity : 0 < y^40), log_pow]; norm_num
    have hd : Disjoint U V₀ := by
      apply disjoint_left.mpr; intro p hp hp₀
      have hu := Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hp₀).1
      rw [he] at hu; exact hu.not_ge (mem_closedPrimes.mp hp).2.1
    have hsub : U ∪ V₀ ⊆ V := union_subset hs (Nat.primesBelow_mono
      (Nat.ceil_mono (exp_le_exp.mpr (by linarith : 40 * log y ≤ 61 * log y))))
    have htotal := sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => log (p : ℝ)/p)
      (fun p _ _ => div_nonneg (log_natCast_nonneg p) p.cast_nonneg)
    rw [sum_union hd] at htotal
    have hmul : (40 * log y) * (∑ p ∈ U, (1 : ℝ)/p) ≤ ∑ p ∈ U, log (p : ℝ)/p := by
      rw [mul_sum]
      apply sum_le_sum; intro p hp
      have hl := log_le_log (by positivity) (mem_closedPrimes.mp hp).2.1
      rw [log_pow] at hl; rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by simpa using hl) p.cast_nonneg
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : 0 < (40 : ℝ)) hlog)
    linarith only [hmul, htotal.trans hpre, hlow, hM, hlog]

/-- Explicit absolute bounds. In fact the onset in `X` can be chosen for **all** `k ≥ 1`
by applying the fixed window estimate with base `y = (log X)^k`. -/
theorem eventually_microMass_bounds (hM : OpenMertens) : ∀ᶠ X : ℝ in atTop,
    ∀ k : ℕ, 1 ≤ k → 1/6 ≤ microMass X k ∧ microMass X k ≤ 1 := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (window_bounds hM)
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop (max 1 Y)] with X hX k hk
  have hbase := le_self_pow₀ ((le_max_left ..).trans hX) (Nat.ne_of_gt hk)
  have h := hY ((log X)^k) (((le_max_right ..).trans hX).trans hbase)
  simpa only [microMass, microSet, ← pow_mul, Nat.mul_comm k] using h

theorem exists_microMass_bounds (hM : OpenMertens) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ᶠ X : ℝ in atTop,
      c ≤ microMass X k ∧ microMass X k ≤ C := by
  exact ⟨1/6, by norm_num, 1, by norm_num, fun k hk =>
    (eventually_microMass_bounds hM).mono (fun _ H => H k hk)⟩

theorem microMass_nonneg (X : ℝ) (k : ℕ) : 0 ≤ microMass X k :=
  sum_nonneg (fun _ _ => by positivity)

theorem microWeight_nonneg (X : ℝ) (k p : ℕ) : 0 ≤ microWeight X k p :=
  div_nonneg (div_nonneg zero_le_one (microMass_nonneg X k)) p.cast_nonneg

theorem microWeight_le {X c : ℝ} {k : ℕ} (hc : 0 < c) (hB : c ≤ microMass X k) (p : ℕ) :
    microWeight X k p ≤ (1/c) / (p : ℝ) :=
  div_le_div_of_nonneg_right (one_div_le_one_div_of_le hc hB) p.cast_nonneg

/-- Also applies to the filtered agreement set (including the empty set). -/
theorem sum_microWeight (X : ℝ) (k : ℕ) (U : Finset ℕ) :
    (∑ p ∈ U, microWeight X k p) = (∑ p ∈ U, 1/(p : ℝ)) / microMass X k := by
  rw [sum_div]; apply sum_congr rfl; intro p _; unfold microWeight; ring

theorem sum_microWeight_eq_one {X : ℝ} {k : ℕ} (hB : 0 < microMass X k) :
    (∑ p ∈ microSet X k, microWeight X k p) = 1 := by
  rw [sum_microWeight]; exact div_self hB.ne'

/-- Raw agreement cannot decrease when the band normalizer is at most one. This
preserves any real threshold, in particular `Room.delta b X` for arbitrary `b`. -/
theorem raw_le_sum_microWeight {X : ℝ} {k : ℕ} (hB : 0 < microMass X k)
    (hC : microMass X k ≤ 1) (U : Finset ℕ) :
    (∑ p ∈ U, 1/(p : ℝ)) ≤ ∑ p ∈ U, microWeight X k p := by
  rw [sum_microWeight, le_div_iff₀ hB]
  exact mul_le_of_le_one_right (sum_nonneg (fun _ _ => by positivity)) hC

/-- The `hs` and (slightly stronger) `hprob` inputs of `Sec8.dominant_center`.
These inputs work for every real fit exponent `b`: neither uses it. -/
theorem micro_center_weights {X c : ℝ} {k : ℕ} (hc : 0 < c) (hB : c ≤ microMass X k) :
    (∀ p ∈ microSet X k, p.Prime ∧ (log X) ^ (40 * (k : ℝ)) ≤ (p : ℝ) ∧
      0 ≤ microWeight X k p ∧ microWeight X k p ≤ (1/c)/(p : ℝ)) ∧
    (∑ p ∈ microSet X k, microWeight X k p) = 1 :=
  ⟨fun p hp => ⟨(mem_microSet.mp hp).1, (mem_microSet_rpow.mp hp).2.1,
    microWeight_nonneg X k p, microWeight_le hc hB p⟩, sum_microWeight_eq_one (hc.trans_le hB)⟩

/-- Ready-to-use `u = 40k`, `c₀ = 6` center inputs. For a natural outer parameter,
apply `tendsto_natCast_atTop_atTop.eventually` to this real-parameter statement. -/
theorem eventually_micro_center_weights (hM : OpenMertens) : ∀ᶠ X : ℝ in atTop,
    ∀ k : ℕ, 1 ≤ k →
    (∀ p ∈ microSet X k, p.Prime ∧ (log X) ^ (40 * (k : ℝ)) ≤ (p : ℝ) ∧
      0 ≤ microWeight X k p ∧ microWeight X k p ≤ 6/(p : ℝ)) ∧
    (∑ p ∈ microSet X k, microWeight X k p) = 1 := by
  filter_upwards [eventually_microMass_bounds hM] with X h k hk
  simpa only [show (1 : ℝ)/(1/6) = 6 by norm_num] using
    micro_center_weights (by norm_num : (0 : ℝ) < 1/6) (h k hk).1

/-- A fixed positive exponent gap absorbs the *upper* normalizer `C`. The onset
is uniform in the row, its agreement set, the exponents `a,b`, and `k`. -/
theorem eventually_normalize_gap {η : ℝ} (hη : 0 < η) (C : ℝ) : ∀ᶠ X : ℝ in atTop,
    ∀ (k : ℕ) (a b : ℝ) (U : Finset ℕ), η ≤ b-a →
      0 < microMass X k → microMass X k ≤ C → (log X)^(-a) ≤ ∑ p ∈ U, 1/(p : ℝ) →
      (log X)^(-b) ≤ ∑ p ∈ U, microWeight X k p := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hη).comp tendsto_log_atTop).eventually_ge_atTop C]
    with X hL hC k a b U hgap hB hBC hraw
  change C ≤ (log X)^η at hC
  rw [sum_microWeight, le_div_iff₀ hB]
  calc
    _ ≤ (log X)^(-b) * (log X)^(b-a) := mul_le_mul_of_nonneg_left
      (hBC.trans (hC.trans (rpow_le_rpow_of_exponent_le hL hgap)))
      (rpow_nonneg (zero_le_one.trans hL) _)
    _ = (log X)^(-a) := by rw [← rpow_add (zero_lt_one.trans_le hL)]; congr 1; ring
    _ ≤ _ := hraw

/-- With the explicit upper normalizer `C = 1` there is no constant loss at all.
The onset is uniform even in `k ≥ 1` and in the decoder loss `δ ≤ k`. -/
theorem eventually_micro_fit_raw_uniform (hM : OpenMertens) : ∀ᶠ X : ℝ in atTop,
    ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, δ ≤ k → ∀ (ok : ℕ → Prop) [DecidablePred ok],
      (log X)^(-2*(k : ℝ)-δ) ≤ ∑ p ∈ (microSet X k).filter ok, 1/(p : ℝ) →
      (log X)^(-(3*(k : ℝ))) ≤ ∑ p ∈ (microSet X k).filter ok, microWeight X k p := by
  filter_upwards [eventually_microMass_bounds hM, tendsto_log_atTop.eventually_ge_atTop 1]
    with X H hL k hk δ hδ ok _ hraw
  obtain ⟨hl, hu⟩ := H k hk
  calc
    _ ≤ (log X)^(-2*(k : ℝ)-δ) := rpow_le_rpow_of_exponent_le hL (by linarith)
    _ ≤ _ := hraw.trans (raw_le_sum_microWeight (lt_of_lt_of_le (by norm_num) hl) hu _)

/-- Fixed-parameter specialization; for `o(1)` in the exponent one can for example
take `δ = 1/2` for every `k ≥ 1`. -/
theorem eventually_micro_fit_of_raw (hM : OpenMertens) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : δ ≤ k) : ∀ᶠ X : ℝ in atTop,
    ∀ (ok : ℕ → Prop) [DecidablePred ok],
      (log X)^(-2*(k : ℝ)-δ) ≤ ∑ p ∈ (microSet X k).filter ok, 1/(p : ℝ) →
      (log X)^(-(3*(k : ℝ))) ≤ ∑ p ∈ (microSet X k).filter ok, microWeight X k p :=
  (eventually_micro_fit_raw_uniform hM).mono (fun _ H => H k hk δ hδ)

/-- The **full** dyad of primes `[Y,2Y)`, with no row or label mask. -/
def primeDyad (Y : ℕ) : Finset ℕ :=
  (Nat.primesBelow (2*Y)).filter (fun p => Y ≤ p)

@[simp] theorem mem_primeDyad {p Y : ℕ} : p ∈ primeDyad Y ↔
    p.Prime ∧ Y ≤ p ∧ p < 2*Y := by
  simp [primeDyad, Nat.mem_primesBelow, and_left_comm, and_comm]

theorem primeDyad_subset_microSet {X : ℝ} {k Y : ℕ}
    (hlo : (log X)^(40*k) ≤ (Y : ℝ)) (hhi : 2*(Y : ℝ) ≤ (log X)^(60*k)) :
    primeDyad Y ⊆ microSet X k := by
  intro p hp
  obtain ⟨hp, hl, hu⟩ := mem_primeDyad.mp hp
  exact mem_microSet.mpr ⟨hp, hlo.trans (by exact_mod_cast hl),
    (show (p : ℝ) ≤ 2*Y by exact_mod_cast hu.le).trans hhi⟩

/-- Absolute correct-label counts: each successful coordinate costs at most the upper
dyad endpoint `2Y`, and normalization costs at most `C`. All the weights still refer
to the **full** micro band. -/
theorem micro_fit_of_dyad_count {X C : ℝ} {k Y : ℕ} (hY : 0 < Y)
    (hsub : primeDyad Y ⊆ microSet X k) (hB : 0 < microMass X k) (hC : microMass X k ≤ C)
    (ok : ℕ → Prop) [DecidablePred ok] :
    (((primeDyad Y).filter ok).card : ℝ) / (2*Y*C) ≤
      ∑ p ∈ (microSet X k).filter ok, microWeight X k p := by
  have hy : (0 : ℝ) < Y := by exact_mod_cast hY
  have hc := hB.trans_le hC
  calc
    _ = ∑ _p ∈ (primeDyad Y).filter ok, (1/C)/(2*Y) := by simp; ring
    _ ≤ ∑ p ∈ (primeDyad Y).filter ok, microWeight X k p := by
      apply sum_le_sum; intro p hp
      obtain ⟨hpr, _, hu⟩ := mem_primeDyad.mp (mem_filter.mp hp).1
      unfold microWeight
      exact div_le_div₀ (by positivity) (one_div_le_one_div_of_le hB hC)
        (by exact_mod_cast hpr.pos) (by exact_mod_cast hu.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset_filter ok hsub)
      (fun p _ _ => microWeight_nonneg X k p)

/-! An `O(1)` logarithmic Mertens discrepancy is not a positive estimate in
*every* specific ratio-two interval. We prove the needed count by the elementary
central-binomial-coefficient argument for quantitative Bertrand instead. -/

private theorem centralBinom_le_dyad (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) * (2*n)^(primeDyad n).card := by
  let A := Nat.primesLE (2*n/3)
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hd : Disjoint A (primeDyad n) := by
    apply disjoint_left.mpr; intro p ha hb
    have := (Nat.mem_primesLE.mp ha).1
    have := (mem_primeDyad.mp hb).2.1
    omega
  have heq : n.centralBinom = (∏ p ∈ A, f p) * ∏ p ∈ primeDyad n, f p := by
    rw [← prod_union hd, ← n.prod_pow_factorization_centralBinom]
    apply Eq.symm
    apply prod_subset
    · intro p hp
      rcases mem_union.mp hp with h|h
      · have := (Nat.mem_primesLE.mp h).1; apply mem_range.mpr; omega
      · exact mem_range.mpr ((mem_primeDyad.mp h).2.2.trans_le (by omega))
    · intro p hp hnmem
      have hu := mem_range.mp hp
      by_cases h : p.Prime
      · have ha : p ∉ A := fun hh => hnmem (mem_union_left _ hh)
        have hb : p ∉ primeDyad n := fun hh => hnmem (mem_union_right _ hh)
        have hne : p ≠ 2*n := by rintro rfl; exact Nat.not_prime_mul (by decide) (by omega) h
        have hl : ¬p ≤ 2*n/3 := fun hh => ha (Nat.mem_primesLE.mpr ⟨hh,h⟩)
        have hpn : p < n := by by_contra! h'; exact hb (mem_primeDyad.mpr ⟨h, h', by omega⟩)
        simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn.le (by omega)]
      · simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  rw [heq]
  have h2 : 0 < 2*n := by omega
  apply Nat.mul_le_mul
  · rw [← prod_filter_mul_prod_filter_not A (· ≤ Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · apply (prod_le_prod' (fun p _ => show f p ≤ 2*n from Nat.pow_factorization_choose_le h2)).trans
      rw [prod_const]
      refine pow_right_mono₀ h2 (le_trans (card_le_card (t := Icc 1 (Nat.sqrt (2*n))) ?_) ?_)
      · intro p hp; obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,hp'⟩
      · simp
    · apply le_trans _ (primorial_le_four_pow _)
      rw [primorial_eq_prod_primesLE]
      calc
        _ ≤ ∏ p ∈ A.filter (fun p => ¬p ≤ Nat.sqrt (2*n)), p := by
          apply prod_le_prod'; intro p hp
          obtain ⟨hp, hpp⟩ := mem_filter.mp hp
          exact (pow_right_mono₀ (Nat.mem_primesLE.mp hp).2.one_le
            (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hpp)))).trans (pow_one p).le
        _ ≤ ∏ p ∈ A, p := prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
          (fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_le)
  · simpa using (prod_le_prod' fun p (_ : p ∈ primeDyad n) => show f p ≤ 2*n from
      Nat.pow_factorization_choose_le h2)

/-- Uniform lower bound on the number of primes in a full dyad. The two sides
are multiplied by the logarithm, to avoid any issue with small denominators. -/
theorem eventually_primeDyad_card : ∀ᶠ Y : ℕ in atTop,
    (log 4/6) * (Y : ℝ) ≤ ((primeDyad Y).card : ℝ) * log (2*(Y : ℝ)) := by
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have H := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).def
    (show 0 < log 4/24 by positivity)
  have ht : Tendsto (fun n : ℕ => 2*(n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4 : ℕ), ht.eventually H] with n hn herr
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := log_nonneg (x := 2*(n : ℝ)) (by linarith)
  simp only [norm_eq_abs, abs_of_nonneg hlog, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] at herr
  have he : √(2*(n : ℝ)) * log (2*(n : ℝ)) ≤ (log 4/12) * n := by
    calc
      _ ≤ √(2*(n : ℝ)) * ((log 4/24) * √(2*(n : ℝ))) :=
        mul_le_mul_of_nonneg_left herr (sqrt_nonneg _)
      _ = _ := by nlinarith [sq_sqrt (show 0 ≤ 2*(n : ℝ) by positivity)]
  have hsqrt : ((2*n).sqrt : ℝ) ≤ √(2*(n : ℝ)) := by
    exact_mod_cast (nat_sqrt_le_real_sqrt (a := 2*n))
  have hlogn : log n ≤ √(2*(n : ℝ)) * log (2*(n : ℝ)) :=
    (log_le_log (by positivity) (by linarith)).trans
      (le_mul_of_one_le_left hlog (one_le_sqrt.mpr (by linarith)))
  have hnat := (Nat.four_pow_lt_mul_centralBinom n hn).le.trans
    (Nat.mul_le_mul_left n (centralBinom_le_dyad n (by omega)))
  have hreal : (4 : ℝ)^n ≤ n * ((2*(n : ℝ))^((2*n).sqrt) * 4^(2*n/3 : ℕ) *
      (2*(n : ℝ))^(primeDyad n).card) := by exact_mod_cast hnat
  have h := log_le_log (by positivity) hreal
  have hn0 : (0 : ℝ) < n := by linarith
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  have hdiv : ((2*n/3 : ℕ) : ℝ) ≤ 2*(n : ℝ)/3 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 2*n) (n := 3)
  linarith only [h, hlogn, he, mul_le_mul_of_nonneg_right hsqrt hlog,
    mul_le_mul_of_nonneg_right hdiv h4.le]

/-- If the decoder returns a *fraction of the full dyad's prime count*, passing to
harmonic probability on the full micro band costs at most `720 k log L / log 4`.
Uniform in the dyad, the predicate and the fraction (even simultaneously in `k ≥ 1`). -/
theorem eventually_micro_fit_fraction (hM : OpenMertens) : ∀ᶠ X : ℝ in atTop,
    ∀ k : ℕ, 1 ≤ k → ∀ Y : ℕ, (log X)^(40*k) ≤ (Y : ℝ) → 2*(Y : ℝ) ≤ (log X)^(60*k) →
    ∀ (ok : ℕ → Prop) [DecidablePred ok] (ρ : ℝ), 0 ≤ ρ →
      ρ * (primeDyad Y).card ≤ (((primeDyad Y).filter ok).card : ℝ) →
      log 4 * ρ / (720*(k : ℝ)*log (log X)) ≤
        ∑ p ∈ (microSet X k).filter ok, microWeight X k p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_primeDyad_card
  filter_upwards [eventually_microMass_bounds hM, tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (N : ℝ)] with X hB hL hLN k hk Y hlo hhi ok _ ρ hρ hcount
  have hLY := (le_self_pow₀ hL.le (n := 40*k) (by omega)).trans hlo
  have hY₁ : 1 < (Y : ℝ) := hL.trans_le hLY
  have hY : 0 < Y := by exact_mod_cast (zero_lt_one.trans hY₁)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hlog := log_pos hL
  have h := hN Y (by exact_mod_cast hLN.trans hLY)
  have hlogY := log_le_log (by positivity) hhi
  rw [log_pow] at hlogY
  push_cast at hlogY
  have hh : ρ * ((log 4/6)*(Y : ℝ)) ≤
      (((primeDyad Y).filter ok).card : ℝ) * (60*k*log (log X)) := calc
    _ ≤ ρ * ((primeDyad Y).card * (60*k*log (log X))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hlogY (Nat.cast_nonneg _))) hρ
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcount (by positivity)
  obtain ⟨hl, hu⟩ := hB k hk
  apply le_trans _ (micro_fit_of_dyad_count hY (primeDyad_subset_microSet hlo hhi)
    (lt_of_lt_of_le (by norm_num) hl) hu ok)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

/-- Any fixed strict exponent gap absorbs the logarithmic cost of using just one
full prime dyad. In particular `b` can be the actual real exponent in `Room.delta`. -/
theorem eventually_micro_fit_of_dyad (hM : OpenMertens) {k : ℕ} (hk : 1 ≤ k)
    {a b : ℝ} (hab : a < b) : ∀ᶠ X : ℝ in atTop,
    ∀ Y : ℕ, (log X)^(40*k) ≤ (Y : ℝ) → 2*(Y : ℝ) ≤ (log X)^(60*k) →
    ∀ (ok : ℕ → Prop) [DecidablePred ok],
      (log X)^(-a) * (primeDyad Y).card ≤ (((primeDyad Y).filter ok).card : ℝ) →
      (log X)^(-b) ≤ ∑ p ∈ (microSet X k).filter ok, microWeight X k p := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have hK : 0 < 720*(k : ℝ) := by positivity
  have H := (isLittleO_log_rpow_atTop (sub_pos.mpr hab)).def (div_pos h4 hK)
  filter_upwards [eventually_micro_fit_fraction hM, tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_log_atTop.eventually H] with X HF hL H Y hlo hhi ok _ hcount
  have hL' := zero_lt_one.trans hL
  have hlog := log_pos hL
  simp only [norm_eq_abs, abs_of_pos hlog, abs_of_pos (rpow_pos_of_pos hL' _)] at H
  rw [div_mul_eq_mul_div, le_div_iff₀ hK] at H
  apply le_trans _ (HF k hk Y hlo hhi ok _ (rpow_nonneg hL'.le _) hcount)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (log X)^(-b) * (log 4 * (log X)^(b-a)) :=
      mul_le_mul_of_nonneg_left (by linarith only [H]) (rpow_nonneg hL'.le _)
    _ = log 4 * (log X)^(-a) := by
      rw [mul_left_comm, ← rpow_add hL']; congr 2; ring

/-- Decoder-facing specialization of the dyad fraction bound at the `3k` fit exponent. -/
theorem eventually_micro_fit_of_dyad_3k (hM : OpenMertens) {k : ℕ} (hk : 1 ≤ k)
    {δ : ℝ} (hδ : δ < k) : ∀ᶠ X : ℝ in atTop,
    ∀ Y : ℕ, (log X)^(40*k) ≤ (Y : ℝ) → 2*(Y : ℝ) ≤ (log X)^(60*k) →
    ∀ (ok : ℕ → Prop) [DecidablePred ok],
      (log X)^(-2*(k : ℝ)-δ) * (primeDyad Y).card ≤ (((primeDyad Y).filter ok).card : ℝ) →
      (log X)^(-(3*(k : ℝ))) ≤ ∑ p ∈ (microSet X k).filter ok, microWeight X k p := by
  simpa only [neg_add_rev, neg_mul, sub_eq_add_neg, add_comm] using
    (eventually_micro_fit_of_dyad hM hk (show 2*(k : ℝ)+δ < 3*k by linarith))

end
end Pass31.Macro14
