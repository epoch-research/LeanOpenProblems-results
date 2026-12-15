import Submission.SpectralRationality

/-!
# Rational signed Fermat products

This module develops the second, signed-product part of the spectral argument.
A positive sign selects a Fermat factor, a negative sign selects its inverse,
and a zero sign omits it. The supports of the positive and negative signs
are disjoint. No Fermat-primality assumptions are used.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter

/-- The denominator of a signed prefix, times the omitted Fermat factors, is
strictly smaller than the next Fermat power. -/
lemma signed_denominator_omission_bound (s t : ℕ → Bool)
    (hdis : ∀ i, s i = true → t i = false) (j : ℕ) :
    (fermatDenominator s j * fermatNumerator t j) *
      fermatDenominator (fermatZeros s t) j < fermatPower j := by
  have hle : (fermatDenominator s j * fermatNumerator t j) *
      fermatDenominator (fermatZeros s t) j ≤
      ∏ i ∈ Finset.range j, Nat.fermatNumber i := by
    simp only [fermatDenominator, fermatNumerator, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro i hi
      exact Nat.zero_le _
    · intro i hi
      by_cases hs : s i = true
      · have ht := hdis i hs
        simp [hs, ht, fermatZeros]
      · have hs' := Bool.eq_false_of_not_eq_true hs
        by_cases ht : t i = true
        · simp [hs', ht, fermatZeros, fermatNumber_eq_power_add_one]
        · have ht' := Bool.eq_false_of_not_eq_true ht
          simp [hs', ht', fermatZeros]
  have he : (∏ i ∈ Finset.range j, Nat.fermatNumber i) + 1 = fermatPower j := by
    rw [Nat.prod_fermatNumber]
    simp only [fermatPower, Nat.fermatNumber]
    have hp := Nat.two_pow_pos (2^j)
    omega
  omega

/-- The quotient of two selected products is uniformly approximated by the
quotient of their finite prefixes, with error at most `4/t_j`. -/
theorem fermatSigned_tail_bound (s t : ℕ → Bool) (j : ℕ) :
    |fermatLimit s / fermatLimit t - fermatPartial s j / fermatPartial t j| ≤
      4 / (fermatPower j : ℝ) := by
  let X := fermatLimit s
  let Y := fermatLimit t
  let Xj := fermatPartial s j
  let Yj := fermatPartial t j
  let e : ℝ := 1 / (fermatPower j : ℝ)
  have hX : (1/2:ℝ) ≤ X := half_le_fermatLimit s
  have hY : (1/2:ℝ) ≤ Y := half_le_fermatLimit t
  have hXj : (1/2:ℝ) ≤ Xj := (fermatPartial_gt_half s j).le
  have hYj : (1/2:ℝ) ≤ Yj := (fermatPartial_gt_half t j).le
  have hXj1 : Xj ≤ 1 := fermatPartial_le_one s j
  have hYj1 : Yj ≤ 1 := fermatPartial_le_one t j
  have hdx : 0 ≤ Xj - X ∧ Xj-X ≤ e := fermatLimit_tail_bound s j
  have hdy : 0 ≤ Yj - Y ∧ Yj-Y ≤ e := fermatLimit_tail_bound t j
  have hA0 : 0 ≤ (Xj-X)*Yj := mul_nonneg hdx.1 (by linarith)
  have hB0 : 0 ≤ Xj*(Yj-Y) := mul_nonneg (by linarith) hdy.1
  have hA : (Xj-X)*Yj ≤ e := by
    have hm := mul_nonneg hdx.1 (sub_nonneg.mpr hYj1)
    nlinarith
  have hB : Xj*(Yj-Y) ≤ e := by
    have hm := mul_nonneg hdy.1 (sub_nonneg.mpr hXj1)
    nlinarith
  have hcross : |X*Yj-Xj*Y| ≤ e := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hYpos : 0 < Y := by linarith
  have hYjpos : 0 < Yj := by linarith
  have hprodpos : 0 < Y*Yj := mul_pos hYpos hYjpos
  have hprod : (1/4:ℝ) ≤ Y*Yj := by nlinarith
  have hident : (X/Y-Xj/Yj)*(Y*Yj) = X*Yj-Xj*Y := by
    field_simp [ne_of_gt hYpos, ne_of_gt hYjpos]
    <;> ring
  have habs : |X/Y-Xj/Yj| * (Y*Yj) = |X*Yj-Xj*Y| := by
    calc
      _ = |(X/Y-Xj/Yj)*(Y*Yj)| := by rw [abs_mul, abs_of_pos hprodpos]
      _ = _ := by rw [hident]
  have hmon : |X/Y-Xj/Yj| * (1/4:ℝ) ≤ |X/Y-Xj/Yj| * (Y*Yj) :=
    mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  have hresult : |X/Y-Xj/Yj| ≤ 4*e := by nlinarith
  change |X/Y-Xj/Yj| ≤ 4/(fermatPower j : ℝ)
  simpa [e, div_eq_mul_inv] using hresult

/-- Quotient of two finite prefixes with a natural numerator and denominator. -/
lemma fermatPartial_ratio_eq_num_div_den (s t : ℕ → Bool) (j : ℕ) :
    fermatPartial s j / fermatPartial t j =
      ((fermatNumerator s j * fermatDenominator t j : ℕ) : ℝ) /
        ((fermatDenominator s j * fermatNumerator t j : ℕ) : ℝ) := by
  rw [fermatPartial_eq_num_div_den, fermatPartial_eq_num_div_den]
  have hds : (fermatDenominator s j : ℝ) ≠ 0 := by
    exact_mod_cast (fermatDenominator_pos s j).ne'
  have hnt : (fermatNumerator t j : ℝ) ≠ 0 := by
    exact_mod_cast (fermatNumerator_pos t j).ne'
  have hdt : (fermatDenominator t j : ℝ) ≠ 0 := by
    exact_mod_cast (fermatDenominator_pos t j).ne'
  push_cast
  field_simp [hds, hnt, hdt]

/-- Integer separation for unequal rationals, with the omission factor `H`
forcing the approximation to be too good. -/
lemma rational_linear_separation {a b A B H t : ℕ}
    (hb : 0 < b) (hB : 0 < B) (ht : 0 < t)
    (hHB : H*B < t) (hH : 4*b < H)
    (hne : (a : ℝ) / b ≠ (A : ℝ) / B)
    (hupper : |(a : ℝ) / b - (A : ℝ) / B| ≤ 4 / (t : ℝ)) : False := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hbne : (b:ℝ) ≠ 0 := ne_of_gt hbR
  have hBne : (B:ℝ) ≠ 0 := ne_of_gt hBR
  have htne : (t:ℝ) ≠ 0 := ne_of_gt htR
  have hcross_ne : a*B ≠ A*b := by
    intro hh
    have hhR : (a:ℝ)*B = (A:ℝ)*b := by exact_mod_cast hh
    exact hne ((div_eq_div_iff hbne hBne).mpr hhR)
  have hsep : (1:ℝ) ≤ |(a:ℝ)*B - (A:ℝ)*b| := by
    rcases lt_or_gt_of_ne hcross_ne with hl | hr
    · have hi : a*B + 1 ≤ A*b := by omega
      have hiR : (a:ℝ)*B + 1 ≤ (A:ℝ)*b := by exact_mod_cast hi
      rw [abs_of_nonpos (by linarith : (a:ℝ)*B - (A:ℝ)*b ≤ 0)]
      linarith
    · have hi : A*b + 1 ≤ a*B := by omega
      have hiR : (A:ℝ)*b + 1 ≤ (a:ℝ)*B := by exact_mod_cast hi
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (a:ℝ)*B - (A:ℝ)*b)]
      linarith
  have hpos : (0:ℝ) < (b:ℝ)*B := mul_pos hbR hBR
  have hident : |(a:ℝ)/b - (A:ℝ)/B| * ((b:ℝ)*B) =
      |(a:ℝ)*B - (A:ℝ)*b| := by
    calc
      _ = |((a:ℝ)/b - (A:ℝ)/B) * ((b:ℝ)*B)| := by
        rw [abs_mul, abs_of_pos hpos]
      _ = _ := by
        congr 1
        field_simp [hbne, hBne]
        <;> ring
  have h4 : 4*b*B < t := (Nat.mul_lt_mul_of_pos_right hH hB).trans hHB
  have h4R : (4:ℝ)*b*B < t := by exact_mod_cast h4
  have hratio : (4/(t:ℝ))*((b:ℝ)*B) < 1 := by
    have he : (4/(t:ℝ))*((b:ℝ)*B) = ((4:ℝ)*b*B)/t := by ring
    rw [he]
    exact (div_lt_one htR).mpr h4R
  have hbound := mul_le_mul_of_nonneg_right hupper (le_of_lt hpos)
  linarith

/-- When zero signs occur arbitrarily far out, a rational signed product forces
the two sign sequences to agree eventually. Disjointness then means all later
signs are zero. -/
theorem signed_ratio_eventually_equal_of_unbounded_zeros (s t : ℕ → Bool)
    (hdis : ∀ i, s i = true → t i = false)
    (hzero : ∀ j, ∃ i, j ≤ i ∧ fermatZeros s t i = true)
    {a b : ℕ} (hb : 0 < b)
    (heq : fermatLimit s / fermatLimit t = (a:ℝ)/b) :
    ∃ J, ∀ i ≥ J, s i = t i := by
  by_contra hn
  have hdiff : ∀ J, ∃ i, J ≤ i ∧ s i ≠ t i := by
    intro J
    by_contra hh
    apply hn
    refine ⟨J, ?_⟩
    intro i hi
    by_contra hne
    exact hh ⟨i, hi, hne⟩
  obtain ⟨i, hi, hzi⟩ := hzero (4*b+1)
  let J := i+1
  let H := fermatDenominator (fermatZeros s t) J
  let A := fermatNumerator s J * fermatDenominator t J
  let B := fermatDenominator s J * fermatNumerator t J
  let u := fermatPower J
  have hiF : i ≤ Nat.fermatNumber i := Nat.fermatNumber_strictMono.id_le i
  have hHi : Nat.fermatNumber i ≤ H := fermatDenominator_ge_factor (by simp [J]) hzi
  have hH : 4*b < H := by omega
  have hBpos : 0 < B := Nat.mul_pos (fermatDenominator_pos s J) (fermatNumerator_pos t J)
  have hu : 0 < u := fermatPower_pos_nat J
  have hHB : H*B < u := by
    have hh := signed_denominator_omission_bound s t hdis J
    dsimp [H, B, u]
    nlinarith
  have hne : (a:ℝ)/b ≠ (A:ℝ)/B := by
    have hh := fermatLimit_div_ne_partial_div (hdiff J)
    rw [heq, fermatPartial_ratio_eq_num_div_den] at hh
    exact hh
  have herr : |(a:ℝ)/b - (A:ℝ)/B| ≤ 4/(u:ℝ) := by
    have hh := fermatSigned_tail_bound s t J
    rw [heq, fermatPartial_ratio_eq_num_div_den] at hh
    exact hh
  exact rational_linear_separation hb hBpos hu hHB hH hne herr

/-- A signed Fermat product with disjoint positive and negative supports is
rational exactly when its signs are eventually constantly zero, positive,
or negative. -/
theorem signed_fermat_product_rational_iff_eventually_constant (s t : ℕ → Bool)
    (hdis : ∀ i, s i = true → t i = false) :
    (∃ q : ℚ, (q:ℝ) = fermatLimit s / fermatLimit t) ↔
      (∃ J, ∀ i ≥ J, s i = false ∧ t i = false) ∨
      (∃ J, ∀ i ≥ J, s i = true ∧ t i = false) ∨
      (∃ J, ∀ i ≥ J, s i = false ∧ t i = true) := by
  constructor
  · rintro ⟨q, hq⟩
    by_cases hzero : ∀ j, ∃ i, j ≤ i ∧ fermatZeros s t i = true
    · have hqpos : (0:ℝ) < (q:ℝ) := by
        rw [hq]
        exact div_pos (fermatLimit_pos s) (fermatLimit_pos t)
      have hqnonneg : (0:ℚ) ≤ q := Rat.cast_nonneg.mp hqpos.le
      obtain ⟨a,b,hb,hab⟩ := nonneg_rat_cast_nat_ratio hqnonneg
      have heq : fermatLimit s / fermatLimit t = (a:ℝ)/b := hq.symm.trans hab
      obtain ⟨J, hJ⟩ := signed_ratio_eventually_equal_of_unbounded_zeros s t hdis hzero hb heq
      left
      refine ⟨J, ?_⟩
      intro i hi
      have he : s i = t i := hJ i hi
      have hs : s i = false := by
        by_contra hh
        have hs' : s i = true := by
          cases hv : s i <;> simp_all
        have ht := hdis i hs'
        rw [he] at hs'
        simp_all
      exact ⟨hs, he.symm.trans hs⟩
    · have hzfin : ∃ J, ∀ i ≥ J, fermatZeros s t i = false := by
        by_contra hn
        apply hzero
        intro J
        by_contra hh
        apply hn
        refine ⟨J, ?_⟩
        intro i hi
        by_cases hz : fermatZeros s t i = true
        · exact False.elim (hh ⟨i, hi, hz⟩)
        · exact Bool.eq_false_of_not_eq_true hz
      obtain ⟨Jz, hz⟩ := hzfin
      obtain ⟨qz, hqz⟩ := fermatLimit_rational_of_eventually_false hz
      have htpos : 0 < fermatLimit t := fermatLimit_pos t
      have hzpos : 0 < fermatLimit (fermatZeros s t) := fermatLimit_pos _
      have hpart := fermatLimit_signed_partition s t hdis
      have hratSquare : ∃ r : ℚ, (r:ℝ) = fermatLimit s ^ 2 := by
        refine ⟨q / (2*qz), ?_⟩
        push_cast
        rw [hq, hqz]
        have hmult := congrArg (fun x : ℝ => x * fermatLimit s) hpart
        field_simp [ne_of_gt htpos, ne_of_gt hzpos]
        nlinarith
      rcases (fermatLimit_square_rational_iff_eventually_constant s).mp hratSquare with
        ⟨Js, hs⟩ | ⟨Js, hs⟩
      · right
        left
        refine ⟨Js, ?_⟩
        intro i hi
        exact ⟨hs i hi, hdis i (hs i hi)⟩
      · right
        right
        refine ⟨max Js Jz, ?_⟩
        intro i hi
        have his : Js ≤ i := (le_max_left Js Jz).trans hi
        have hiz : Jz ≤ i := (le_max_right Js Jz).trans hi
        have hsi := hs i his
        have hzi := hz i hiz
        have hti : t i = true := by
          simpa [fermatZeros, hsi] using hzi
        exact ⟨hsi, hti⟩
  · intro h
    have hrS : ∃ q : ℚ, (q:ℝ) = fermatLimit s := by
      rcases h with ⟨J, hJ⟩ | ⟨J, hJ⟩ | ⟨J, hJ⟩
      · exact fermatLimit_rational_of_eventually_false (fun i hi => (hJ i hi).1)
      · exact fermatLimit_rational_of_eventually_true (fun i hi => (hJ i hi).1)
      · exact fermatLimit_rational_of_eventually_false (fun i hi => (hJ i hi).1)
    have hrT : ∃ q : ℚ, (q:ℝ) = fermatLimit t := by
      rcases h with ⟨J, hJ⟩ | ⟨J, hJ⟩ | ⟨J, hJ⟩
      · exact fermatLimit_rational_of_eventually_false (fun i hi => (hJ i hi).2)
      · exact fermatLimit_rational_of_eventually_false (fun i hi => (hJ i hi).2)
      · exact fermatLimit_rational_of_eventually_true (fun i hi => (hJ i hi).2)
    obtain ⟨qs, hqs⟩ := hrS
    obtain ⟨qt, hqt⟩ := hrT
    refine ⟨qs/qt, ?_⟩
    simp [hqs, hqt]

/-- Disjoint positive and negative supports obtained by cancelling common
Fermat factors from two arbitrary selections. -/
def fermatPlus (s t : ℕ → Bool) : ℕ → Bool := fun i => s i && !(t i)
def fermatMinus (s t : ℕ → Bool) : ℕ → Bool := fun i => t i && !(s i)

lemma fermatPlus_disjoint (s t : ℕ → Bool) (i : ℕ) :
    fermatPlus s t i = true → fermatMinus s t i = false := by
  by_cases hs : s i = true <;> by_cases ht : t i = true <;>
    simp_all [fermatPlus, fermatMinus, Bool.eq_false_of_not_eq_true]

/-- Cancelling common factors preserves the quotient of the infinite products. -/
theorem fermatLimit_cancel_common (s t : ℕ → Bool) :
    fermatLimit s / fermatLimit t =
      fermatLimit (fermatPlus s t) / fermatLimit (fermatMinus s t) := by
  have hprod (j : ℕ) : fermatPartial s j * fermatPartial (fermatMinus s t) j =
      fermatPartial t j * fermatPartial (fermatPlus s t) j := by
    simp only [fermatPartial, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hs : s i = true <;> by_cases ht : t i = true <;>
      simp_all [fermatPlus, fermatMinus, Bool.eq_false_of_not_eq_true]
  have h1 := (fermatPartial_tendsto s).mul (fermatPartial_tendsto (fermatMinus s t))
  have h2 := (fermatPartial_tendsto t).mul (fermatPartial_tendsto (fermatPlus s t))
  have heqfun : (fun j => fermatPartial s j * fermatPartial (fermatMinus s t) j) =
      (fun j => fermatPartial t j * fermatPartial (fermatPlus s t) j) := funext hprod
  rw [heqfun] at h1
  have hcross := tendsto_nhds_unique h1 h2
  apply (div_eq_div_iff (ne_of_gt (fermatLimit_pos t))
    (ne_of_gt (fermatLimit_pos (fermatMinus s t)))).mpr
  nlinarith [hcross]

lemma fermat_cancel_zero_iff (s t : ℕ → Bool) (i : ℕ) :
    (fermatPlus s t i = false ∧ fermatMinus s t i = false) ↔ s i = t i := by
  by_cases hs : s i = true <;> by_cases ht : t i = true <;>
    simp_all [fermatPlus, fermatMinus, Bool.eq_false_of_not_eq_true]

lemma fermat_cancel_positive_iff (s t : ℕ → Bool) (i : ℕ) :
    (fermatPlus s t i = true ∧ fermatMinus s t i = false) ↔
      s i = true ∧ t i = false := by
  by_cases hs : s i = true <;> by_cases ht : t i = true <;>
    simp_all [fermatPlus, fermatMinus, Bool.eq_false_of_not_eq_true]

lemma fermat_cancel_negative_iff (s t : ℕ → Bool) (i : ℕ) :
    (fermatPlus s t i = false ∧ fermatMinus s t i = true) ↔
      s i = false ∧ t i = true := by
  by_cases hs : s i = true <;> by_cases ht : t i = true <;>
    simp_all [fermatPlus, fermatMinus, Bool.eq_false_of_not_eq_true]

/-- Signed-product rationality, stated for arbitrary pairs of selections:
rationality forces their difference to be eventually constant. -/
theorem fermat_ratio_rational_iff_eventual_sign (s t : ℕ → Bool) :
    (∃ q : ℚ, (q:ℝ) = fermatLimit s / fermatLimit t) ↔
      (∃ J, ∀ i ≥ J, s i = t i) ∨
      (∃ J, ∀ i ≥ J, s i = true ∧ t i = false) ∨
      (∃ J, ∀ i ≥ J, s i = false ∧ t i = true) := by
  rw [fermatLimit_cancel_common s t,
    signed_fermat_product_rational_iff_eventually_constant _ _ (fermatPlus_disjoint s t)]
  simp only [fermat_cancel_zero_iff, fermat_cancel_positive_iff, fermat_cancel_negative_iff]

end Erdos1003.Spectral
