import Submission.Proof.SquareExpansion57
import Submission.Proof.CubeTail

/-! # Uniform real budget for the off-diagonal product tail

At length `X R = R^100`, charge the primes in `(X R, cut R]` individually,
then charge a single sparsity bound beyond `cut R = R^110`. All prices are
in real units; the comparison scale is `X² / log² X`.
-/

namespace Erdos970.Research.Sheet57
open Finset Filter Real

/-- Side length and prime-count budget. -/
def X (R : ℕ) : ℕ := R ^ 100

/-- Last prime size charged by the product estimate. -/
def cut (R : ℕ) : ℕ := R ^ 110

/-- Exactly the labels charged individually: strict at the side, inclusive at the cut. -/
def middlePrimes (R : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => X R < q ∧ q ≤ cut R

/-- One unit of the real debit scale. -/
noncomputable def debitScale (R : ℕ) : ℝ :=
  (X R : ℝ) ^ 2 / (Real.log (X R : ℝ)) ^ 2

/-- Per-prime product estimate after dividing out both square weights. -/
noncomputable def productPrimeDebit (R q : ℕ) : ℝ :=
  (((X R : ℝ) * G R + 64 * (R : ℝ) ^ 2) ^ 2 / (q : ℝ) +
    (3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (2 + Real.log q) ^ 2 *
      (8 * (R : ℝ)) ^ 4) / (G R) ^ 4

/-- Single charge for all labels above the cut. -/
noncomputable def productFarDebit (R : ℕ) : ℝ :=
  (X R : ℝ) * (1 + (X R : ℝ) ^ 2 / (cut R : ℝ))

/-- Total real price: the middle-band sum and the single far charge. -/
noncomputable def productTailDebit (R : ℕ) (S : Finset ℕ) : ℝ :=
  (∑ q ∈ middlePrimes R S, productPrimeDebit R q) + productFarDebit R

/-- Uniform reciprocal smallness; the cardinality bound is on the supplied pool,
not a density assumption on its distribution within the band. -/
theorem eventually_middle_reciprocal_le (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ R : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) → S.card ≤ X R →
      ∑ q ∈ middlePrimes R S, (q : ℝ)⁻¹ ≤ δ := by
  have hX : Tendsto X atTop atTop := tendsto_pow_atTop (by decide : 100 ≠ 0)
  filter_upwards [hX.eventually (Brun.Edge.CubeTail.eventually_tail_mass δ hδ)] with R hmass
  intro S hS hcard
  apply hmass ((card_filter_le ..).trans hcard)
  intro q hq
  obtain ⟨hqS, hlo, _⟩ := mem_filter.mp hq
  exact ⟨hS q hqS, hlo⟩

private theorem cast_X (R : ℕ) : (X R : ℝ) = (R : ℝ) ^ 100 := Nat.cast_pow ..

private theorem cast_cut (R : ℕ) : (cut R : ℝ) = (R : ℝ) ^ 110 := Nat.cast_pow ..

private theorem log_X (R : ℕ) : log (X R : ℝ) = 100 * log R := by
  rw [cast_X, log_pow, Nat.cast_ofNat]

private theorem log_le_G {R : ℕ} (hR : 0 < (R : ℝ)) : log R ≤ G R :=
  (log_le_log hR (by linarith : (R : ℝ) ≤ R + 1)).trans (Glog (Nat.cast_pos.mp hR))

/- If a numerator factor costs at most `A * G`, squaring and normalizing
leaves just `A² / G²`. Multiplication by `log² X` costs at most `100²`. -/
private theorem scaled_square_le {a A L g : ℝ} (ha₀ : 0 ≤ a) (hL₀ : 0 ≤ L)
    (hg : 0 < g) (ha : a ≤ A * g) (hL : L ≤ 100 * g) :
    a ^ 2 / g ^ 4 * L ^ 2 ≤ (100 * A) ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hg 4)]
  calc
    a ^ 2 * L ^ 2 = (a * L) ^ 2 := by ring
    _ ≤ ((A * g) * (100 * g)) ^ 2 := pow_le_pow_left₀ (mul_nonneg ha₀ hL₀)
      (mul_le_mul ha hL hL₀ (ha₀.trans ha)) 2
    _ = _ := by ring

/- At the cut the fractional power costs only `R^(82.5)`, rounded up to
`R^83` here; after the two coefficient costs the exponent is at most 87. -/
private theorem completion_factor_le {R q : ℕ} (hR : 1 ≤ (R : ℝ)) (hq : q ≤ cut R) :
    (3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (8 * (R : ℝ)) ^ 4 ≤
      (3 * 8 ^ 4) * (R : ℝ) ^ 87 := by
  have hpow : (q : ℝ) ^ (3 / 4 : ℝ) ≤ (R : ℝ) ^ 83 := calc
    _ ≤ ((R : ℝ) ^ 110) ^ (3 / 4 : ℝ) := rpow_le_rpow q.cast_nonneg
      ((Nat.cast_le.mpr hq).trans_eq (cast_cut R)) (by norm_num)
    _ = (R : ℝ) ^ ((110 : ℝ) * (3 / 4)) := (rpow_natCast_mul R.cast_nonneg 110 _).symm
    _ ≤ (R : ℝ) ^ (83 : ℝ) := rpow_le_rpow_of_exponent_le hR (by norm_num)
    _ = _ := rpow_natCast _ 83
  calc
    _ ≤ 3 * (R : ℝ) ^ 83 * (8 * (R : ℝ)) ^ 4 := mul_le_mul_of_nonneg_right
      (mul_le_mul (rpow_le_self_of_one_le (by norm_num) (by norm_num)) hpow
        (by positivity) (by norm_num)) (by positivity)
    _ = _ := by ring

private abbrev rowErrorConst : ℝ := 3 * 8 ^ 4 * 11200 ^ 2

private theorem prime_scaled_le {R q : ℕ} (hL : 1 ≤ log (R : ℝ)) (hq : 0 < q)
    (hcut : q ≤ cut R) :
    productPrimeDebit R q * (log (X R : ℝ)) ^ 2 ≤
      6500 ^ 2 * (X R : ℝ) ^ 2 * (q : ℝ)⁻¹ + rowErrorConst * (R : ℝ) ^ 87 := by
  have hR := (log_pos_iff R.cast_nonneg).mp (zero_lt_one.trans_le hL)
  have hlG := log_le_G (zero_lt_one.trans hR)
  have hG := hL.trans hlG
  have hG₀ := zero_lt_one.trans_le hG
  have hLX : log (X R : ℝ) ≤ 100 * G R := by rw [log_X]; linarith only [hlG]
  have hr₂ : (R : ℝ) ^ 2 ≤ (X R : ℝ) := by rw [cast_X]; exact pow_le_pow_right₀ hR.le (by decide)
  have ha : (X R : ℝ) * G R + 64 * (R : ℝ) ^ 2 ≤ (65 * (X R : ℝ)) * G R := by
    linarith only [hr₂.trans (le_mul_of_one_le_right (X R).cast_nonneg hG)]
  have hqlog : log q ≤ 110 * log R := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (Nat.cast_pos.mpr hq)
      ((Nat.cast_le.mpr hcut).trans_eq (cast_cut R))
  have hb : 2 + log q ≤ 112 * G R := by linarith only [hqlog, hlG, hG]
  have hm := scaled_square_le (by positivity) (log_natCast_nonneg (X R)) hG₀ ha hLX
  have he := scaled_square_le (by linarith only [log_natCast_nonneg q])
    (log_natCast_nonneg (X R)) hG₀ hb hLX
  calc
    _ = (((X R : ℝ) * G R + 64 * (R : ℝ) ^ 2) ^ 2 / (G R) ^ 4 * (log (X R : ℝ)) ^ 2) *
          (q : ℝ)⁻¹ + ((3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (8 * (R : ℝ)) ^ 4) *
          ((2 + log q) ^ 2 / (G R) ^ 4 * (log (X R : ℝ)) ^ 2) := by unfold productPrimeDebit; ring
    _ ≤ (100 * (65 * (X R : ℝ))) ^ 2 * (q : ℝ)⁻¹ + ((3 * 8 ^ 4) * (R : ℝ) ^ 87) *
          (100 * 112) ^ 2 := add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
        (mul_le_mul (completion_factor_le hR.le hcut) he (by positivity) (by positivity))
    _ = _ := by unfold rowErrorConst; ring

private theorem far_scaled_le {R : ℕ} (hR : 1 < (R : ℝ)) :
    productFarDebit R * (log (X R : ℝ)) ^ 2 ≤ 20000 * (R : ℝ) ^ 192 := by
  have hR₀ := zero_lt_one.trans hR
  have hfar : productFarDebit R = (R : ℝ) ^ 100 + (R : ℝ) ^ 190 := by
    rw [productFarDebit, cast_X, cast_cut]
    field_simp [hR₀.ne']
  have hb : productFarDebit R ≤ 2 * (R : ℝ) ^ 190 := by
    rw [hfar]; linarith only [pow_le_pow_right₀ hR.le (by decide : 100 ≤ 190)]
  have hL : log (X R : ℝ) ≤ 100 * (R : ℝ) := by rw [log_X]; linarith only [log_le_self R.cast_nonneg]
  calc
    _ ≤ (2 * (R : ℝ) ^ 190) * (100 * (R : ℝ)) ^ 2 := mul_le_mul hb
      (pow_le_pow_left₀ (log_natCast_nonneg _) hL 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Finite debit in scale units. Even without primality, the only term that
is not already power-saving is the actual reciprocal mass of the middle labels. -/
theorem productTailDebit_bound {R : ℕ} (hL : 1 ≤ log (R : ℝ)) (S : Finset ℕ)
    (hcard : S.card ≤ X R) :
    productTailDebit R S ≤ (6500 ^ 2 * (∑ q ∈ middlePrimes R S, (q : ℝ)⁻¹) +
      (3 * 8 ^ 4 * 11200 ^ 2 + 20000) / (R : ℝ) ^ 8) * debitScale R := by
  let M := middlePrimes R S
  have hR := (log_pos_iff R.cast_nonneg).mp (zero_lt_one.trans_le hL)
  have hR₀ := zero_lt_one.trans hR
  have hLX : 0 < log (X R : ℝ) := by rw [log_X]; linarith only [hL]
  have hM : M.card ≤ X R := (card_filter_le S _).trans hcard
  have hC : 0 ≤ rowErrorConst := by norm_num [rowErrorConst]
  have herr : (M.card : ℝ) * (rowErrorConst * (R : ℝ) ^ 87) ≤ rowErrorConst * (R : ℝ) ^ 192 := calc
    _ ≤ (R : ℝ) ^ 100 * (rowErrorConst * (R : ℝ) ^ 87) := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hM).trans_eq (cast_X R)) (by positivity)
    _ = rowErrorConst * (R : ℝ) ^ 187 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le (by decide)) hC
  rw [debitScale, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hLX)]
  calc
    _ = (∑ q ∈ M, productPrimeDebit R q * (log (X R : ℝ)) ^ 2) +
          productFarDebit R * (log (X R : ℝ)) ^ 2 := by rw [productTailDebit, add_mul, sum_mul]
    _ ≤ (∑ q ∈ M, (6500 ^ 2 * (X R : ℝ) ^ 2 * (q : ℝ)⁻¹ + rowErrorConst * (R : ℝ) ^ 87)) +
          20000 * (R : ℝ) ^ 192 := by
      refine add_le_add (sum_le_sum fun q hq => ?_) (far_scaled_le hR)
      obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hq
      exact prime_scaled_le hL ((Nat.zero_le _).trans_lt hlo) hhi
    _ = (6500 ^ 2 * (X R : ℝ) ^ 2 * (∑ q ∈ M, (q : ℝ)⁻¹) +
          (M.card : ℝ) * (rowErrorConst * (R : ℝ) ^ 87)) + 20000 * (R : ℝ) ^ 192 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (6500 ^ 2 * (X R : ℝ) ^ 2 * (∑ q ∈ M, (q : ℝ)⁻¹) +
          rowErrorConst * (R : ℝ) ^ 192) + 20000 * (R : ℝ) ^ 192 := by gcongr
    _ = _ := by
      rw [cast_X]
      unfold rowErrorConst
      field_simp [hR₀.ne']
      ring

/-- Unconditional product-tail budget. The threshold in `R` depends only on `ε`,
not on the supplied set or on its largest prime. -/
theorem eventually_productTailDebit_le (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) → S.card ≤ X R →
      productTailDebit R S ≤ ε * debitScale R := by
  let C : ℝ := 3 * 8 ^ 4 * 11200 ^ 2 + 20000
  have hpow : Tendsto (fun R : ℕ => (R : ℝ) ^ 8) atTop atTop :=
    (tendsto_pow_atTop (by decide : 8 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun R : ℕ => log (R : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_middle_reciprocal_le (ε / (2 * 6500 ^ 2)) (by positivity),
    (hpow.const_div_atTop C).eventually_lt_const (half_pos hε), hlog.eventually_ge_atTop 1]
    with R hmass herr hL
  intro S hS hcard
  apply (productTailDebit_bound hL S hcard).trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  change C / (R : ℝ) ^ 8 < ε / 2 at herr
  change 6500 ^ 2 * (∑ q ∈ middlePrimes R S, (q : ℝ)⁻¹) + C / (R : ℝ) ^ 8 ≤ ε
  linarith only [hmass S hS hcard, herr]

/-- Expanded integration interface: the expression charged here is definitionally
the middle-prime sum plus the single far debit. -/
theorem eventually_product_budget (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) → S.card ≤ X R →
      let M := S.filter fun q => X R < q ∧ q ≤ cut R
      (∑ q ∈ M, (((X R : ℝ) * G R + 64 * (R : ℝ) ^ 2) ^ 2 / (q : ℝ) +
        (3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (2 + Real.log q) ^ 2 *
        (8 * (R : ℝ)) ^ 4) / (G R) ^ 4) + (X R : ℝ) * (1 + (X R : ℝ) ^ 2 / (cut R : ℝ)) ≤
        ε * (X R : ℝ) ^ 2 / (Real.log (X R : ℝ)) ^ 2 := by
  simpa only [productTailDebit, middlePrimes, productPrimeDebit, productFarDebit, debitScale,
    mul_div_assoc] using eventually_productTailDebit_le ε hε

end Erdos970.Research.Sheet57
