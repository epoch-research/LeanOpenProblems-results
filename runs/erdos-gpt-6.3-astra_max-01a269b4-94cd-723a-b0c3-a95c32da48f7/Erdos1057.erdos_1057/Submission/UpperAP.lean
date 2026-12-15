import Mathlib

/-!
An elementary upper-bound sieve for a single arithmetic progression.
Only divisors coprime to the modulus are used, so the residue class need
not be reduced. All estimates below are finite.
-/

namespace Erdos1057
open Nat Finset Filter
open scoped ArithmeticFunction.Moebius

noncomputable section
namespace UpperAP

/-! ### The mass of the sieve -/

private def indices (m D : ℕ) : Finset ℕ :=
  {d ∈ Icc 1 D | Squarefree d ∧ d.Coprime m}

private def mass (m D : ℕ) : ℝ := ∑ d ∈ indices m D, (d : ℝ)⁻¹

private lemma mem_indices {m D d : ℕ} :
    d ∈ indices m D ↔ (1 ≤ d ∧ d ≤ D) ∧ Squarefree d ∧ d.Coprime m := by
  simp only [indices, mem_filter, mem_Icc]

private lemma card_indices_le (m D : ℕ) : (indices m D).card ≤ D := by
  simpa using (card_le_card (filter_subset _ (Icc 1 D)) : (indices m D).card ≤ (Icc 1 D).card)

private lemma one_le_mass {m D : ℕ} (hD : 1 ≤ D) : 1 ≤ mass m D := by
  have h1 : 1 ∈ indices m D := by simp [mem_indices, hD]
  simpa [mass] using (single_le_sum (f := fun d : ℕ ↦ (d : ℝ)⁻¹) (fun _ _ ↦ by positivity) h1)

private lemma mass_le (m D : ℕ) : mass m D ≤ D := by
  calc mass m D
    _ ≤ ∑ _ ∈ indices m D, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (mem_indices.mp hd).1.1)
    _ ≤ D := by simpa using (Nat.cast_le (α := ℝ)).mpr (card_indices_le m D)

/-- A covering by products gives a product bound on the sum of reciprocals. -/
private lemma reciprocal_cover (A B C : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ n ∈ A, ∃ i ∈ B, ∃ j ∈ C, f i * j = n) :
    ∑ n ∈ A, (n : ℝ)⁻¹ ≤ (∑ i ∈ B, (f i : ℝ)⁻¹) * ∑ j ∈ C, (j : ℝ)⁻¹ := by
  have hs : A ⊆ (B ×ˢ C).image (fun x ↦ f x.1 * x.2) := by
    intro n hn
    obtain ⟨i, hi, j, hj, hij⟩ := h n hn
    exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, hij⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ ↦ by positivity)).trans ?_
  simp only [sum_product, Nat.cast_mul, mul_inv, sum_mul_sum, le_refl]

private lemma reciprocal_squares {D : ℕ} (hD : 1 ≤ D) :
    ∑ i ∈ Icc 1 D, ((↑(i ^ 2) : ℝ))⁻¹ ≤ 2 := by
  let f : ℕ → ℝ := fun i ↦ -2 / i
  calc
    _ ≤ ∑ i ∈ Icc 1 D, (f (i + 1) - f i) := by
      apply sum_le_sum
      intro i hi
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
      have hi0 : (0 : ℝ) < i := zero_lt_one.trans_le hi'
      dsimp [f]
      push_cast
      field_simp
      linarith
    _ = f (D + 1) - f 1 := sum_Icc_sub hD f
    _ ≤ 2 := by
      have h : f (D + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      have h1 : f 1 = -2 := by norm_num [f]
      linarith

private lemma totient_mul_le (r s : ℕ) : (r * s).totient ≤ r * s.totient := by
  induction r using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p r hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases h : p ∣ r * s
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

private lemma reciprocal_divisors (m : ℕ) :
    (m.totient : ℝ) * (∑ r ∈ m.divisors, (r : ℝ)⁻¹) ≤ m := by
  rw [mul_sum]
  calc
    _ ≤ ∑ r ∈ m.divisors, ((m / r).totient : ℝ) := by
      apply sum_le_sum
      intro r hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_mem_divisors hr
      rw [← div_eq_mul_inv, div_le_iff₀ hr0, mul_comm]
      have h := totient_mul_le r (m / r)
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)] at h
      exact_mod_cast h
    _ = m := by rw [← Nat.cast_sum, Nat.sum_div_divisors, Nat.sum_totient]

/-- Write each positive integer as a square times a squarefree number, and
split off from the latter its gcd with the modulus. -/
private lemma mass_lower {m D : ℕ} (hm : 0 < m) (hD : 1 ≤ D) :
    (m.totient : ℝ) * Real.log (↑(D + 1)) ≤ 2 * m * mass m D := by
  let Q := {a ∈ Icc 1 D | Squarefree a}
  have hH : Real.log (↑(D + 1)) ≤ ∑ n ∈ Icc 1 D, (n : ℝ)⁻¹ := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using log_add_one_le_harmonic D
  have hQ : ∑ n ∈ Icc 1 D, (n : ℝ)⁻¹ ≤
      (∑ i ∈ Icc 1 D, (↑(i ^ 2) : ℝ)⁻¹) * ∑ a ∈ Q, (a : ℝ)⁻¹ := by
    apply reciprocal_cover _ _ _ (fun i ↦ i ^ 2)
    intro n hn
    obtain ⟨hn1, hnD⟩ := mem_Icc.mp hn
    obtain ⟨a, b, ha, hb, hba, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have hbn : b ∣ n := by rw [← hba, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have han : a ∣ n := by rw [← hba]; exact dvd_mul_left _ _
    exact ⟨b, mem_Icc.mpr ⟨hb, (Nat.le_of_dvd hn1 hbn).trans hnD⟩, a,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, (Nat.le_of_dvd hn1 han).trans hnD⟩, hsq⟩, hba⟩
  have hS : ∑ a ∈ Q, (a : ℝ)⁻¹ ≤ (∑ r ∈ m.divisors, (r : ℝ)⁻¹) * mass m D := by
    apply reciprocal_cover _ _ _ id
    intro a ha
    obtain ⟨haD, hsq⟩ := mem_filter.mp ha
    obtain ⟨ha1, haD⟩ := mem_Icc.mp haD
    have hg := Nat.gcd_dvd_left a m
    have hg0 := Nat.gcd_pos_of_pos_left m ha1
    refine ⟨a.gcd m, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a m, hm.ne'⟩, a / a.gcd m,
      mem_indices.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd ha1 hg) hg0, (Nat.div_le_self _ _).trans haD⟩,
      hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hg),
      Nat.coprime_div_gcd_of_squarefree hsq hm.ne'⟩, Nat.mul_div_cancel' hg⟩
  have hS0 : 0 ≤ mass m D := zero_le_one.trans (one_le_mass hD)
  calc
    _ ≤ (m.totient : ℝ) * ((∑ i ∈ Icc 1 D, (↑(i ^ 2) : ℝ)⁻¹) * ∑ a ∈ Q, (a : ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (hH.trans hQ) (by positivity)
    _ ≤ (m.totient : ℝ) * (2 * ((∑ r ∈ m.divisors, (r : ℝ)⁻¹) * mass m D)) := by
      gcongr
      exact reciprocal_squares hD
    _ = 2 * ((m.totient : ℝ) * ∑ r ∈ m.divisors, (r : ℝ)⁻¹) * mass m D := by ring
    _ ≤ _ := by gcongr; exact reciprocal_divisors m

/-! ### Counting multiples in a progression -/

private def progression (Z m b : ℕ) : Finset ℕ :=
  {n ∈ range (Z + 1) | n ≡ b [MOD m]}

private lemma mem_progression {Z m b n : ℕ} :
    n ∈ progression Z m b ↔ n ≤ Z ∧ n ≡ b [MOD m] := by
  simp only [progression, mem_filter, mem_range, Nat.lt_succ_iff]

private lemma progression_count (Z b : ℕ) {q : ℕ} (hq : 0 < q) :
    |((progression Z q b).card : ℝ) - (Z : ℝ) / q| ≤ 1 := by
  have hu : (progression Z q b).card ≤ (range (Z / q + 1)).card := by
    refine card_le_card_of_injOn (fun n ↦ n / q) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_progression.mp hn).1))
    · intro x hx y hy hxy
      have e : x % q = y % q := (mem_progression.mp hx).2.trans (mem_progression.mp hy).2.symm
      change x / q = y / q at hxy
      calc x
        _ = x % q + q * (x / q) := (Nat.mod_add_div _ _).symm
        _ = y % q + q * (y / q) := by rw [e, hxy]
        _ = y := Nat.mod_add_div _ _
  have hl : (range (Z / q)).card ≤ (progression Z q b).card := by
    refine card_le_card_of_injOn (fun i ↦ b % q + q * i) ?_ ?_
    · intro i hi
      refine mem_progression.mpr ⟨?_, ?_⟩
      · calc b % q + q * i
          _ ≤ q + q * i := by gcongr; exact (Nat.mod_lt _ hq).le
          _ = q * (i + 1) := by ring
          _ ≤ q * (Z / q) := Nat.mul_le_mul_left _ (mem_range.mp hi)
          _ ≤ Z := Nat.mul_div_le Z q
      · exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.mod_modEq b q).symm).symm
    · intro i _ j _ h
      exact Nat.mul_left_cancel hq (Nat.add_left_cancel h)
  rw [card_range] at hu hl
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hu' : ((progression Z q b).card : ℝ) ≤ ↑(Z / q) + (1 : ℝ) := by exact_mod_cast hu
  have hl' : (↑(Z / q) : ℝ) ≤ (progression Z q b).card := by exact_mod_cast hl
  have hz : (Z : ℝ) / q ≤ ↑(Z / q) + (1 : ℝ) := by
    rw [div_le_iff₀ hq', mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ Z hq).le
  exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_div_le (α := ℝ) (m := Z) (n := q)],
    by linarith⟩

private lemma multiples_count (Z b : ℕ) {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hmt : m.Coprime t) :
    |((#{n ∈ progression Z m b | t ∣ n}) : ℝ) - (Z : ℝ) / (m * t : ℕ)| ≤ 1 := by
  let c := Nat.chineseRemainder hmt b 0
  have hs : {n ∈ progression Z m b | t ∣ n} = progression Z (m * t) c := by
    ext n
    simp only [mem_filter, mem_progression, ← Nat.modEq_zero_iff_dvd, and_assoc]
    refine and_congr_right' ⟨fun h ↦ Nat.chineseRemainder_modEq_unique hmt h.1 h.2, ?_⟩
    intro h
    obtain ⟨h₁, h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hmt).mpr h
    exact ⟨h₁.trans c.property.1, h₂.trans c.property.2⟩
  rw [hs]
  exact progression_count Z c (Nat.mul_pos hm ht)

/-! ### Orthogonal divisor sums -/

private lemma moebius_sum (n : ℕ) :
    (∑ k ∈ n.divisors, (μ k : ℝ)) = if n = 1 then 1 else 0 := by
  change (∑ k ∈ n.divisors, (μ : ArithmeticFunction ℝ) k) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

private lemma moebius_cancel {d : ℕ} (hd : d ≠ 0) (r : ℕ) :
    (∑ k ∈ d.divisors, if r ∣ k then (μ (d / k) : ℝ) else 0) = if r = d then 1 else 0 := by
  by_cases hr : r ∣ d
  · have hiff : d / r = 1 ↔ r = d := by
      constructor
      · intro h
        simpa [h] using Nat.mul_div_cancel' hr
      · rintro rfl
        exact Nat.div_self (Nat.pos_of_ne_zero hd)
    calc
      _ = ∑ k ∈ d.divisors, if k ∣ d / r then (μ k : ℝ) else 0 := by
        rw [← Nat.sum_div_divisors d (fun k ↦ if r ∣ k then (μ (d / k) : ℝ) else 0)]
        refine sum_congr rfl fun k hk ↦ ?_
        have hkd := Nat.dvd_of_mem_divisors hk
        simp only [Nat.div_div_self hkd hd, Nat.dvd_div_iff_mul_dvd hkd, Nat.dvd_div_iff_mul_dvd hr,
          Nat.mul_comm k r]
      _ = _ := by
        rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hd (Nat.div_dvd_of_dvd hr),
          moebius_sum]
        simp only [hiff]
  · have hne : r ≠ d := fun h ↦ hr (h ▸ dvd_refl _)
    rw [if_neg hne]
    exact sum_eq_zero fun k hk ↦ if_neg (fun h ↦ hr (h.trans (Nat.dvd_of_mem_divisors hk)))

private def w (d k : ℕ) : ℝ := (μ d : ℝ) / d * μ (d / k)

private def v (d n : ℕ) : ℝ := ∑ k ∈ d.divisors, if k ∣ n then w d k * k else 0

private lemma w_sum {d : ℕ} (hd : d ≠ 0) (r : ℕ) :
    (∑ k ∈ d.divisors, if r ∣ k then w d k else 0) = if r = d then (μ d : ℝ) / d else 0 := by
  unfold w
  rw [← sum_filter, ← mul_sum, sum_filter, moebius_cancel hd, mul_ite, mul_one, mul_zero]

private lemma w_bound {d k : ℕ} (hk : k ∈ d.divisors) : |w d k * k| ≤ 1 := by
  have hd := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hk).2
  have hkd : (k : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hk)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hmu (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [w, abs_mul, abs_mul, abs_div, abs_of_pos hd0, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  calc
    _ ≤ (1 : ℝ) / d * 1 * d := by gcongr <;> apply hmu
    _ = 1 := by field_simp

private lemma v_prime {d p : ℕ} (hsq : Squarefree d) (hp : p.Prime) (hdp : d < p) :
    v d p = (d : ℝ)⁻¹ := by
  rw [v, sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hsq.ne_zero)]
  · have h : (μ d : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    rw [if_pos (one_dvd p), w, Nat.div_one, Nat.cast_one, mul_one]
    calc
      _ = (μ d : ℝ) ^ 2 / d := by ring
      _ = _ := by rw [h, one_div]
  · intro k hk hk1
    refine if_neg fun hkp ↦ ?_
    have hke := (Nat.dvd_prime hp).mp hkp |>.resolve_left hk1
    have hkd := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_divisors hk)
    omega

/-- Expand the gcd as a sum of totients. Möbius cancellation in both divisor
variables leaves a diagonal quadratic form. -/
private lemma gcd_diag {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    (∑ k ∈ d.divisors, ∑ l ∈ e.divisors, w d k * w e l * (k.gcd l : ℝ)) ≤
      if d = e then (d : ℝ)⁻¹ else 0 := by
  calc
    _ = ∑ k ∈ d.divisors, ∑ l ∈ e.divisors, ∑ r ∈ d.divisors,
        (if r ∣ k then w d k else 0) * (if r ∣ l then w e l else 0) * r.totient := by
      refine sum_congr rfl fun k hk ↦ sum_congr rfl fun l _ ↦ ?_
      have hkl := (Nat.gcd_dvd_left k l).trans (Nat.dvd_of_mem_divisors hk)
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and, ← Nat.dvd_gcd_iff, Nat.gcd_comm l k]
      rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hd.ne_zero hkl,
        ← mul_sum, ← Nat.cast_sum, Nat.sum_totient]
    _ = ∑ r ∈ d.divisors, (∑ k ∈ d.divisors, if r ∣ k then w d k else 0) *
        (∑ l ∈ e.divisors, if r ∣ l then w e l else 0) * r.totient := by
      simp_rw [sum_mul_sum, sum_mul]
      rw [eq_comm, sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ _ := by
      simp_rw [w_sum hd.ne_zero, w_sum he.ne_zero]
      rw [sum_eq_single_of_mem d (Nat.mem_divisors_self _ hd.ne_zero)]
      · by_cases h : d = e
        · subst e
          have hsq : (μ d : ℝ) ^ 2 = 1 := by
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
          rw [if_pos rfl, if_pos rfl, ← sq, div_pow, hsq]
          field_simp
          exact_mod_cast Nat.totient_le d
        · simp [h]
      · intro r _ hne
        simp [hne]

/-! ### The second moment on the progression -/

private lemma mul_error {x y a b : ℝ} (h : |x - y| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    x * (a * b) ≤ y * (a * b) + 1 := by
  have he : |(x - y) * (a * b)| ≤ 1 * (1 * 1) := by
    rw [abs_mul, abs_mul]
    gcongr
  linarith [le_abs_self ((x - y) * (a * b))]

private lemma coefficient_pair (Z b : ℕ) {m d e k l : ℕ} (hm : 0 < m)
    (hd : d.Coprime m) (he : e.Coprime m) (hk : k ∈ d.divisors) (hl : l ∈ e.divisors) :
    (∑ n ∈ progression Z m b,
      (if k ∣ n then w d k * k else 0) * (if l ∣ n then w e l * l else 0)) ≤
    (Z : ℝ) / m * (w d k * w e l * (k.gcd l : ℝ)) + 1 := by
  have ht := Nat.lcm_pos (Nat.pos_of_mem_divisors hk) (Nat.pos_of_mem_divisors hl)
  have hmt : m.Coprime (k.lcm l) :=
    Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul k l)
      ((hd.symm.of_dvd_right (Nat.dvd_of_mem_divisors hk)).mul_right
        (he.symm.of_dvd_right (Nat.dvd_of_mem_divisors hl)))
  have hmain : (Z : ℝ) / (m * k.lcm l : ℕ) * (w d k * k * (w e l * l)) =
      (Z : ℝ) / m * (w d k * w e l * (k.gcd l : ℝ)) := by
    have hgl : (k.gcd l : ℝ) * (k.lcm l : ℝ) = (k : ℝ) * l := by
      exact_mod_cast Nat.gcd_mul_lcm k l
    rw [mul_mul_mul_comm (w d k), ← hgl, Nat.cast_mul]
    field_simp
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and,
    ← Nat.lcm_dvd_iff, Nat.lcm_comm l k]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← hmain]
  exact mul_error (multiples_count Z b hm ht hmt) (w_bound hk) (w_bound hl)

private lemma correlation (Z b : ℕ) {m D d e : ℕ} (hm : 0 < m)
    (hd : d ∈ indices m D) (he : e ∈ indices m D) :
    (∑ n ∈ progression Z m b, v d n * v e n) ≤
      (Z : ℝ) / m * (if d = e then (d : ℝ)⁻¹ else 0) + (D : ℝ) ^ 2 := by
  obtain ⟨⟨_, hdD⟩, hds, hdm⟩ := mem_indices.mp hd
  obtain ⟨⟨_, heD⟩, hes, hem⟩ := mem_indices.mp he
  calc
    _ = ∑ k ∈ d.divisors, ∑ l ∈ e.divisors, ∑ n ∈ progression Z m b,
        (if k ∣ n then w d k * k else 0) * (if l ∣ n then w e l * l else 0) := by
      simp_rw [v, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ k ∈ d.divisors, ∑ l ∈ e.divisors,
        ((Z : ℝ) / m * (w d k * w e l * (k.gcd l : ℝ)) + 1) :=
      sum_le_sum fun _ hk ↦ sum_le_sum fun _ hl ↦ coefficient_pair Z b hm hdm hem hk hl
    _ = (Z : ℝ) / m * (∑ k ∈ d.divisors, ∑ l ∈ e.divisors, w d k * w e l * (k.gcd l : ℝ)) +
        (d.divisors.card : ℝ) * e.divisors.card := by
      simp only [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      rw [sq]
      gcongr
      · exact gcd_diag hds hes
      · exact (Nat.card_divisors_le_self d).trans hdD
      · exact (Nat.card_divisors_le_self e).trans heD

private lemma moment (Z b D : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ n ∈ progression Z m b, (∑ d ∈ indices m D, v d n) ^ 2) ≤
      (Z : ℝ) / m * mass m D + (D : ℝ) ^ 4 := by
  calc
    _ = ∑ d ∈ indices m D, ∑ e ∈ indices m D, ∑ n ∈ progression Z m b, v d n * v e n := by
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ d ∈ indices m D, ∑ e ∈ indices m D,
        ((Z : ℝ) / m * (if d = e then (d : ℝ)⁻¹ else 0) + (D : ℝ) ^ 2) :=
      sum_le_sum fun _ hd ↦ sum_le_sum fun _ he ↦ correlation Z b hm hd he
    _ = (Z : ℝ) / m * mass m D +
        ((indices m D).card : ℝ) * ((indices m D).card * (D : ℝ) ^ 2) := by
      simp only [mass, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      congr 2
      exact sum_congr rfl fun d hd ↦ sum_ite_eq_of_mem _ d _ hd
    _ ≤ (Z : ℝ) / m * mass m D + (D : ℝ) * (D * (D : ℝ) ^ 2) := by
      gcongr <;> exact card_indices_le m D
    _ = _ := by ring

/-! ### Application to primes -/

private lemma sieve {Z m b : ℕ} (hm : 0 < m) (D : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ p ≡ b [MOD m]) :
    (P.card : ℝ) * mass m D ^ 2 ≤
      (Z : ℝ) / m * mass m D + (D : ℝ) ^ 4 + D * mass m D ^ 2 := by
  let T := {p ∈ P | D < p}
  let U := {p ∈ P | ¬ D < p}
  have hparts : T.card + U.card = P.card := card_filter_add_card_filter_not (fun p ↦ D < p)
  have hU : U.card ≤ D := by
    have hs : U ⊆ Icc 1 D := by
      intro p hp
      obtain ⟨hpP, hpD⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(hP p hpP).1.pos, le_of_not_gt hpD⟩
    simpa using card_le_card hs
  have hT : T ⊆ progression Z m b := fun p hp ↦
    mem_progression.mpr (hP p (mem_filter.mp hp).1).2
  rw [← hparts, Nat.cast_add, add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) (sq_nonneg _))
  calc
    _ = ∑ _ ∈ T, mass m D ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ n ∈ T, (∑ d ∈ indices m D, v d n) ^ 2 := by
      refine sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hpP, hpD⟩ := mem_filter.mp hp
      unfold mass
      refine congrArg (fun x : ℝ ↦ x ^ 2) (sum_congr rfl fun d hd ↦ ?_)
      obtain ⟨⟨_, hle⟩, hsq, _⟩ := mem_indices.mp hd
      exact (v_prime hsq (hP p hpP).1 (hle.trans_lt hpD)).symm
    _ ≤ ∑ n ∈ progression Z m b, (∑ d ∈ indices m D, v d n) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ _ := moment Z b D hm

private lemma absorb {p m Z D S : ℝ} (hm : 0 < m) (hZ : 0 ≤ Z) (hD : 1 ≤ D)
    (hS : 1 ≤ S) (hSD : S ≤ D) (herr : D ^ 4 * m ≤ Z)
    (h : p * S ^ 2 ≤ Z / m * S + D ^ 4 + D * S ^ 2) : p * m * S ≤ 3 * Z := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hsmall : D * S ^ 2 ≤ D ^ 4 := by
    calc
      _ ≤ D * D ^ 2 := by gcongr
      _ = D ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hD (by decide)
  have he : D ^ 4 * m ≤ Z * S := herr.trans (le_mul_of_one_le_right hZ hS)
  apply le_of_mul_le_mul_right _ hS0
  calc
    _ = p * S ^ 2 * m := by ring
    _ ≤ (Z / m * S + D ^ 4 + D * S ^ 2) * m := mul_le_mul_of_nonneg_right h hm.le
    _ ≤ (Z / m * S + D ^ 4 + D ^ 4) * m := by gcongr
    _ = Z * S + D ^ 4 * m + D ^ 4 * m := by
      rw [add_mul, add_mul, mul_right_comm (Z / m), div_mul_cancel₀ Z hm.ne']
    _ ≤ Z * S + Z * S + Z * S := add_le_add (add_le_add le_rfl he) he
    _ = _ := by ring

end UpperAP

open UpperAP

/-- Uniform upper bound in arithmetic progressions, with an explicit constant.
The sieve level is the integer eighth root of `Z`. -/
theorem upper_AP_explicit (Z m b : ℕ) (hm : 0 < m) (hmZ : m ^ 2 ≤ Z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ p ≡ b [MOD m]) :
    (P.card : ℝ) * m.totient * Real.log Z ≤ 48 * (Z : ℝ) := by
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) hmZ
  let D := Nat.nthRoot 8 Z
  have hD : 1 ≤ D := (Nat.le_nthRoot_iff (by decide : (8 : ℕ) ≠ 0)).mpr (by simpa using (show 1 ≤ Z from hZ))
  have hpow : D ^ 8 ≤ Z := Nat.pow_nthRoot_le (Or.inl (by decide))
  have herr : (D : ℝ) ^ 4 * m ≤ (Z : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← pow_mul, show 4 * 2 = 8 from rfl, sq (Z : ℝ)]
    exact mul_le_mul (by exact_mod_cast hpow) (by exact_mod_cast hmZ) (by positivity) (by positivity)
  have hcount : (P.card : ℝ) * m * mass m D ≤ 3 * Z :=
    absorb (by exact_mod_cast hm) (by positivity) (by exact_mod_cast hD)
      (one_le_mass hD) (mass_le m D) herr (sieve hm D P hP)
  have hlog : Real.log Z ≤ 8 * Real.log (↑(D + 1)) := by
    calc
      _ ≤ Real.log ((↑(D + 1) : ℝ) ^ 8) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : (8 : ℕ) ≠ 0) Z).le
      _ = _ := by rw [Real.log_pow]; norm_num
  calc
    _ ≤ (P.card : ℝ) * m.totient * (8 * Real.log (↑(D + 1))) := by gcongr
    _ = 8 * (P.card : ℝ) * ((m.totient : ℝ) * Real.log (↑(D + 1))) := by ring
    _ ≤ 8 * (P.card : ℝ) * (2 * m * mass m D) :=
      mul_le_mul_of_nonneg_left (mass_lower hm hD) (by positivity)
    _ = 16 * ((P.card : ℝ) * m * mass m D) := by ring
    _ ≤ 16 * (3 * (Z : ℝ)) := by gcongr
    _ = _ := by ring

/-- Uniform upper bound for the number of primes in any single residue class. -/
theorem upper_AP : ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ m b : ℕ,
    0 < m → m ^ 2 ≤ Z → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ p ≡ b [MOD m]) →
    (P.card : ℝ) * m.totient * Real.log Z ≤ C * (Z : ℝ) := by
  refine ⟨48, by decide, Eventually.of_forall ?_⟩
  intro Z m b hm hmZ P hP
  simpa using upper_AP_explicit Z m b hm hmZ P hP

end
end Erdos1057
