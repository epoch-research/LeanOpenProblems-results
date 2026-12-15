import Submission.Erdos975Pairing

/-!
# Exact cutoff smoothing identities for divisor pairing

These are finite combinatorial results, independent of Erdős 975 and its
admitted declaration. The analytic root-density and equidistribution inputs
used to estimate the two correction terms are *not* assumed here.
-/

open Finset

namespace Erdos975CutoffSmoothing

/-- Divisors not exceeding the cutoff. -/
def small (m B : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ d ≤ B)).card

/-- Divisors whose two complementary factors exceed the cutoff. -/
def middle (m B : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ B < d ∧ B < m / d)).card

/-- Divisors whose two complementary factors do not exceed the cutoff. -/
def overlap (m B : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ d ≤ B ∧ m / d ≤ B)).card

/-- Divisors in a fixed band, in contrast with the varying middle. -/
def band (m B L : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ B < d ∧ d ≤ L)).card

/-- Small complements of fixed-band divisors that are not in the middle. -/
def switching (m B L : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ d ≤ B ∧ B < m / d ∧ m / d ≤ L)).card

/-- The overlap can also be counted in the divisor antidiagonal. -/
theorem overlap_factor_pairs (m B : ℕ) :
    (m.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ B ∧ p.2 ≤ B)).card =
      overlap m B := by
  rw [← Nat.map_div_right_divisors, Finset.filter_map, Finset.card_map]
  rfl

/-- Exact inclusion-exclusion for divisor pairing, with no restriction on the
relative sizes of the value and cutoff. In particular `overlap` records the
exception that occurs when the value is at most the square of the cutoff. -/
theorem divisor_pair_inclusion_exclusion (m B : ℕ) :
    m.divisors.card + overlap m B = 2 * small m B + middle m B := by
  let D := m.divisorsAntidiagonal
  have hA := Finset.card_filter_add_card_filter_not (s := D) (fun p ↦ p.1 ≤ B)
  have hB := Finset.card_filter_add_card_filter_not (s := D) (fun p ↦ p.2 ≤ B)
  have hAB := Finset.card_filter_add_card_filter_not
    (s := D.filter (fun p ↦ p.1 ≤ B)) (fun p ↦ p.2 ≤ B)
  have hNA := Finset.card_filter_add_card_filter_not
    (s := D.filter (fun p ↦ ¬ p.1 ≤ B)) (fun p ↦ p.2 ≤ B)
  have hBA := Finset.card_filter_add_card_filter_not
    (s := D.filter (fun p ↦ p.2 ≤ B)) (fun p ↦ p.1 ≤ B)
  have both₁ : (D.filter (fun p ↦ p.1 ≤ B)).filter (fun p ↦ p.2 ≤ B) =
      D.filter (fun p ↦ p.1 ≤ B ∧ p.2 ≤ B) := by
    ext p
    simp only [Finset.mem_filter, and_assoc]
  have both₂ : (D.filter (fun p ↦ p.2 ≤ B)).filter (fun p ↦ p.1 ≤ B) =
      D.filter (fun p ↦ p.1 ≤ B ∧ p.2 ≤ B) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  have right₁ : (D.filter (fun p ↦ ¬ p.1 ≤ B)).filter (fun p ↦ p.2 ≤ B) =
      D.filter (fun p ↦ ¬ p.1 ≤ B ∧ p.2 ≤ B) := by
    ext p
    simp only [Finset.mem_filter, and_assoc]
  have right₂ : (D.filter (fun p ↦ p.2 ≤ B)).filter (fun p ↦ ¬ p.1 ≤ B) =
      D.filter (fun p ↦ ¬ p.1 ≤ B ∧ p.2 ≤ B) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  have mid : (D.filter (fun p ↦ ¬ p.1 ≤ B)).filter (fun p ↦ ¬ p.2 ≤ B) =
      D.filter (fun p ↦ B < p.1 ∧ B < p.2) := by
    ext p
    simp only [Finset.mem_filter, not_le, and_assoc]
  rw [both₁] at hAB
  rw [right₁, mid] at hNA
  rw [both₂, right₂] at hBA
  have hswap := Erdos975Pairing.card_small_factor_pairs_swap m B
  have hD := Erdos975Pairing.card_factor_pairs m
  have hsmall := Erdos975Pairing.card_small_factor_pairs m B
  have hmid := Erdos975Pairing.card_middle_factor_pairs m B
  have hoverlap := overlap_factor_pairs m B
  dsimp [D] at *
  dsimp [small, middle] at *
  omega

/-- Fixed-band inclusion-exclusion, retaining the nonnegative overlap and
switching terms explicitly. It holds even when some values are below `B²`. -/
theorem fixed_band_inclusion_exclusion (m B L : ℕ) (hcap : m < B * (L + 1)) :
    m.divisors.card + overlap m B + switching m B L =
      2 * small m B + band m B L := by
  have hp := divisor_pair_inclusion_exclusion m B
  have hb := Erdos975Pairing.truncated_middle_plus_complements m B L hcap
  change band m B L = middle m B + switching m B L at hb
  omega

/-- Sum of the exact fixed-band formula over any finite family of values. -/
theorem sum_fixed_band_inclusion_exclusion {α : Type*} (s : Finset α) (F : α → ℕ)
    (B L : ℕ) (hcap : ∀ i ∈ s, F i < B * (L + 1)) :
    (∑ i ∈ s, (F i).divisors.card) +
      (∑ i ∈ s, overlap (F i) B) + (∑ i ∈ s, switching (F i) B L) =
        2 * (∑ i ∈ s, small (F i) B) + ∑ i ∈ s, band (F i) B L := by
  have h : (∑ i ∈ s, ((F i).divisors.card + overlap (F i) B + switching (F i) B L)) =
      ∑ i ∈ s, (2 * small (F i) B + band (F i) B L) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact fixed_band_inclusion_exclusion (F i) B L (hcap i hi)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h

/-- Pairing identities at two cutoffs differ only by the explicitly displayed
boundary terms. No asymptotic or root estimate is assumed. -/
theorem two_cutoffs_exact {α : Type*} (s : Finset α) (F : α → ℕ)
    (B₁ L₁ B₂ L₂ : ℕ)
    (h₁ : ∀ i ∈ s, F i < B₁ * (L₁ + 1))
    (h₂ : ∀ i ∈ s, F i < B₂ * (L₂ + 1)) :
    (2 * (∑ i ∈ s, small (F i) B₁) + ∑ i ∈ s, band (F i) B₁ L₁ : ℤ) -
      (2 * (∑ i ∈ s, small (F i) B₂) + ∑ i ∈ s, band (F i) B₂ L₂ : ℤ) =
    ((∑ i ∈ s, overlap (F i) B₁) + ∑ i ∈ s, switching (F i) B₁ L₁ : ℤ) -
      ((∑ i ∈ s, overlap (F i) B₂) + ∑ i ∈ s, switching (F i) B₂ L₂ : ℤ) := by
  have hfirst := sum_fixed_band_inclusion_exclusion s F B₁ L₁ h₁
  have hsecond := sum_fixed_band_inclusion_exclusion s F B₂ L₂ h₂
  have hfirst' :
      ((∑ i ∈ s, (F i).divisors.card : ℕ) : ℤ) +
        ((∑ i ∈ s, overlap (F i) B₁ : ℕ) : ℤ) +
        ((∑ i ∈ s, switching (F i) B₁ L₁ : ℕ) : ℤ) =
      2 * ((∑ i ∈ s, small (F i) B₁ : ℕ) : ℤ) +
        ((∑ i ∈ s, band (F i) B₁ L₁ : ℕ) : ℤ) := by exact_mod_cast hfirst
  have hsecond' :
      ((∑ i ∈ s, (F i).divisors.card : ℕ) : ℤ) +
        ((∑ i ∈ s, overlap (F i) B₂ : ℕ) : ℤ) +
        ((∑ i ∈ s, switching (F i) B₂ L₂ : ℕ) : ℤ) =
      2 * ((∑ i ∈ s, small (F i) B₂ : ℕ) : ℤ) +
        ((∑ i ∈ s, band (F i) B₂ L₂ : ℕ) : ℤ) := by exact_mod_cast hsecond
  omega


/-- The same exact identity with arbitrary real weights on the polynomial
inputs. This is the finite algebra behind smoothing in `n`. -/
theorem weighted_input_fixed_band {α : Type*} (s : Finset α) (F : α → ℕ)
    (w : α → ℝ) (B L : ℕ) (hcap : ∀ i ∈ s, F i < B * (L + 1)) :
    (∑ i ∈ s, w i * ((F i).divisors.card : ℝ)) +
      (∑ i ∈ s, w i * (overlap (F i) B : ℝ)) +
      (∑ i ∈ s, w i * (switching (F i) B L : ℝ)) =
    2 * (∑ i ∈ s, w i * (small (F i) B : ℝ)) +
      ∑ i ∈ s, w i * (band (F i) B L : ℝ) := by
  have hpoint (i : α) (hi : i ∈ s) :
      w i * ((F i).divisors.card : ℝ) + w i * (overlap (F i) B : ℝ) +
        w i * (switching (F i) B L : ℝ) =
      2 * (w i * (small (F i) B : ℝ)) + w i * (band (F i) B L : ℝ) := by
    have h := fixed_band_inclusion_exclusion (F i) B L (hcap i hi)
    have hr : ((F i).divisors.card : ℝ) + (overlap (F i) B : ℝ) +
        (switching (F i) B L : ℝ) =
      2 * (small (F i) B : ℝ) + (band (F i) B L : ℝ) := by exact_mod_cast h
    calc
      _ = w i * (((F i).divisors.card : ℝ) + (overlap (F i) B : ℝ) +
          (switching (F i) B L : ℝ)) := by ring
      _ = w i * (2 * (small (F i) B : ℝ) + (band (F i) B L : ℝ)) := by rw [hr]
      _ = _ := by ring
  have hsum : (∑ i ∈ s, (w i * ((F i).divisors.card : ℝ) +
      w i * (overlap (F i) B : ℝ) + w i * (switching (F i) B L : ℝ))) =
      ∑ i ∈ s, (2 * (w i * (small (F i) B : ℝ)) + w i * (band (F i) B L : ℝ)) := by
    apply Finset.sum_congr rfl
    exact hpoint
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- A weighted average of paired fixed bands has exactly the same total
as every individual cutoff, plus the weighted boundary terms. The weights
need not be nonnegative and need not sum to one. -/
theorem weighted_cutoff_identity {α : Type*} (s : Finset α) (F : α → ℕ)
    (cuts : Finset ℕ) (L : ℕ → ℕ) (w : ℕ → ℝ)
    (hcap : ∀ B ∈ cuts, ∀ i ∈ s, F i < B * (L B + 1)) :
    (∑ B ∈ cuts, w B *
      (((2 * (∑ i ∈ s, small (F i) B) + ∑ i ∈ s, band (F i) B (L B)) : ℕ) : ℝ)) =
    (∑ B ∈ cuts, w B) * (((∑ i ∈ s, (F i).divisors.card) : ℕ) : ℝ) +
      ∑ B ∈ cuts, w B *
        ((((∑ i ∈ s, overlap (F i) B) + ∑ i ∈ s, switching (F i) B (L B)) : ℕ) : ℝ) := by
  have hpoint (B : ℕ) (hB : B ∈ cuts) :
      (((2 * (∑ i ∈ s, small (F i) B) + ∑ i ∈ s, band (F i) B (L B)) : ℕ) : ℝ) =
      (((∑ i ∈ s, (F i).divisors.card) : ℕ) : ℝ) +
        ((((∑ i ∈ s, overlap (F i) B) + ∑ i ∈ s, switching (F i) B (L B)) : ℕ) : ℝ) := by
    have h := sum_fixed_band_inclusion_exclusion s F B (L B) (hcap B hB)
    have h' : (2 * (∑ i ∈ s, small (F i) B) + ∑ i ∈ s, band (F i) B (L B)) =
        (∑ i ∈ s, (F i).divisors.card) +
          ((∑ i ∈ s, overlap (F i) B) + ∑ i ∈ s, switching (F i) B (L B)) := by omega
    exact_mod_cast h'
  calc
    _ = ∑ B ∈ cuts, (w B * (((∑ i ∈ s, (F i).divisors.card) : ℕ) : ℝ) +
        w B * ((((∑ i ∈ s, overlap (F i) B) +
          ∑ i ∈ s, switching (F i) B (L B)) : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [hpoint B hB, mul_add]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- Exact absolute error for an integer observation with expectation in
`[0,1]`. The correction is supported precisely on nonzero observations. -/
theorem absolute_count_error (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |(n : ℝ) - u| = (n : ℝ) + u - 2 * (if n = 0 then 0 else u) := by
  by_cases hn : n = 0
  · subst n
    simp [abs_of_nonpos (neg_nonpos.mpr hu)]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hnonneg : 0 ≤ (n : ℝ) - u := by linarith
    simp [hn, abs_of_nonneg hnonneg]
    ring

/-- Summed form of `absolute_count_error`, useful for sparse congruence
counts. The positive and negative errors are not being assumed to cancel. -/
theorem sum_absolute_count_errors {α : Type*} (s : Finset α) (N : α → ℕ) (u : α → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i ∈ s, |(N i : ℝ) - u i|) =
      (∑ i ∈ s, (N i : ℝ)) + (∑ i ∈ s, u i) -
        2 * ∑ i ∈ s, if N i = 0 then 0 else u i := by
  calc
    _ = ∑ i ∈ s, ((N i : ℝ) + u i - 2 * (if N i = 0 then 0 else u i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact absolute_count_error (N i) (u i) (hu i hi).1 (hu i hi).2
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- If all expectations are at most `eps`, the sparse correction term is
at most `eps` times the number of observed roots, counting multiplicity. -/
theorem active_intensity_le {α : Type*} (s : Finset α) (N : α → ℕ) (u : α → ℝ)
    (eps : ℝ) (heps : 0 ≤ eps) (hu : ∀ i ∈ s, u i ≤ eps) :
    (∑ i ∈ s, if N i = 0 then 0 else u i) ≤ eps * ∑ i ∈ s, (N i : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hn : N i = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hn1 : (1 : ℝ) ≤ (N i : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hm : eps ≤ eps * (N i : ℝ) := by nlinarith
    exact (hu i hi).trans hm

/-- Summed absolute discrepancy is within `2 eps * total observations`
of the sum of observed and expected counts. -/
theorem sparse_absolute_discrepancy_bounds {α : Type*} (s : Finset α)
    (N : α → ℕ) (u : α → ℝ) (eps : ℝ) (heps : 0 ≤ eps)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 ∧ u i ≤ eps) :
    ((∑ i ∈ s, (N i : ℝ)) + (∑ i ∈ s, u i) -
      2 * eps * (∑ i ∈ s, (N i : ℝ))) ≤ (∑ i ∈ s, |(N i : ℝ) - u i|) ∧
    (∑ i ∈ s, |(N i : ℝ) - u i|) ≤
      ((∑ i ∈ s, (N i : ℝ)) + (∑ i ∈ s, u i)) := by
  have hs := sum_absolute_count_errors s N u (fun i hi ↦ ⟨(hu i hi).1, (hu i hi).2.1⟩)
  have hh := active_intensity_le s N u eps heps (fun i hi ↦ (hu i hi).2.2)
  have hnonneg : 0 ≤ ∑ i ∈ s, if N i = 0 then 0 else u i := by
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    · exact le_rfl
    · exact (hu i hi).1
  constructor <;> linarith

#print axioms overlap_factor_pairs
#print axioms divisor_pair_inclusion_exclusion
#print axioms fixed_band_inclusion_exclusion
#print axioms sum_fixed_band_inclusion_exclusion
#print axioms two_cutoffs_exact
#print axioms weighted_input_fixed_band
#print axioms weighted_cutoff_identity
#print axioms absolute_count_error
#print axioms sum_absolute_count_errors
#print axioms active_intensity_le
#print axioms sparse_absolute_discrepancy_bounds

end Erdos975CutoffSmoothing
