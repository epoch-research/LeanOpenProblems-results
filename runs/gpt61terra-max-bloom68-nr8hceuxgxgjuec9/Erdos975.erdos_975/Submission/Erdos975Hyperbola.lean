import Submission.Erdos975CutoffSmoothing

/-!
# An exact square-root hyperbola decomposition

These finite identities justify separating divisors at their actual square
root, and then splitting that lower half at an arbitrary fixed cutoff.  No
root equidistribution, square-value density, or divisor-sum asymptotic is
assumed.  The admissible polynomial and its analytic estimates are not imported.
-/

open Finset

namespace Erdos975Hyperbola

open Erdos975CutoffSmoothing

/-- Divisors lying exactly on the square-root diagonal. -/
def squareDivisors (m : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ d * d = m)).card

/-- The part of the lower half of the hyperbola above a fixed cutoff. -/
def upperHalf (m B : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ B < d ∧ d ≤ Nat.sqrt m)).card

/-- Divisors counted by the fixed cutoff but lying above the square root. -/
def overshoot (m B : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ d ≤ B ∧ Nat.sqrt m < d)).card

/-- Diagonal square roots lying strictly above a fixed cutoff. -/
def squareAbove (m B : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ B < d ∧ d * d = m)).card

/-- Middle divisors strictly below their complementary factor. -/
def lowerStrict (m B : ℕ) : ℕ :=
  (m.divisors.filter (fun d ↦ B < d ∧ d < m / d)).card

/-- For a positive divisor the square-root test is exactly a comparison
with its complementary divisor. -/
theorem divisor_le_sqrt_iff (m d : ℕ) (hd : d ∈ m.divisors) :
    d ≤ Nat.sqrt m ↔ d ≤ m / d := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
  exact Nat.le_sqrt.trans (Nat.le_div_iff_mul_le hdpos).symm


/-- Two complementary divisors cannot both exceed the floor square root. -/
theorem middle_at_sqrt_zero (m : ℕ) : middle m (Nat.sqrt m) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro d hd
  rintro ⟨hdhi, hchi⟩
  have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hprod : d * (m / d) = m := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hdvd
  have hmul : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ m := by
    have hm : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ d * (m / d) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact hm.trans_eq hprod
  have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := by
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt m
  omega

/-- At the square-root cutoff the overlap consists precisely of square roots. -/
theorem overlap_at_sqrt (m : ℕ) : overlap m (Nat.sqrt m) = squareDivisors m := by
  unfold overlap squareDivisors
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, hds, hcs⟩
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hmpos : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
    have hspos : 0 < Nat.sqrt m := Nat.sqrt_pos.mpr hmpos
    have hprod : d * (m / d) = m := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hdvd
    have hmul : d * (m / d) ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul hds hcs
    have hs : Nat.sqrt m * Nat.sqrt m = m := by
      have hle := Nat.sqrt_le m
      omega
    have hmul' : d * (m / d) ≤ d * Nat.sqrt m := Nat.mul_le_mul_left d hcs
    have hds' : Nat.sqrt m ≤ d := by nlinarith
    have hdeq : d = Nat.sqrt m := le_antisymm hds hds'
    exact ⟨hd, by simpa [hdeq] using hs⟩
  · rintro ⟨hd, hs⟩
    have hds : d ≤ Nat.sqrt m := Nat.le_sqrt.mpr (le_of_eq hs)
    have hdpos : 0 < d := by
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hm : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
      exact Nat.pos_of_dvd_of_pos hdvd hm
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hprod : (m / d) * d = d * d := (Nat.div_mul_cancel hdvd).trans hs.symm
    have hcomp : m / d = d := Nat.eq_of_mul_eq_mul_right hdpos hprod
    exact ⟨hd, hds, by simpa [hcomp] using hds⟩

/-- The diagonal is exactly the indicator of a positive square. -/
theorem squareDivisors_eq_indicator (m : ℕ) :
    squareDivisors m =
      if m ≠ 0 ∧ Nat.sqrt m * Nat.sqrt m = m then 1 else 0 := by
  classical
  by_cases h : m ≠ 0 ∧ Nat.sqrt m * Nat.sqrt m = m
  · have hmem : Nat.sqrt m ∈ m.divisors := by
      apply Nat.mem_divisors.mpr
      exact ⟨⟨Nat.sqrt m, h.2.symm⟩, h.1⟩
    have hset : m.divisors.filter (fun d ↦ d * d = m) = {Nat.sqrt m} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hs⟩
        calc
          d = Nat.sqrt (d * d) := by simp
          _ = Nat.sqrt m := by rw [hs]
      · intro heq
        subst d
        exact ⟨hmem, h.2⟩
    simp [squareDivisors, hset, h]
  · have hset : m.divisors.filter (fun d ↦ d * d = m) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro d hd hs
      have hm : m ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hroot : Nat.sqrt m = d := by rw [← hs, Nat.sqrt_eq]
      apply h
      exact ⟨hm, by simpa [hroot] using hs⟩
    simp [squareDivisors, hset, h]

/-- Pointwise divisor hyperbola formula, including zero and the square diagonal. -/
theorem divisor_hyperbola (m : ℕ) :
    m.divisors.card + squareDivisors m = 2 * small m (Nat.sqrt m) := by
  have h := divisor_pair_inclusion_exclusion m (Nat.sqrt m)
  rw [overlap_at_sqrt, middle_at_sqrt_zero] at h
  simpa using h

/-- Cutting the lower hyperbola at `B` adds the large-half contribution and
subtracts the fixed-cutoff overshoot, with no hypotheses on `m` or `B`. -/
theorem lower_half_cutoff (m B : ℕ) :
    small m (Nat.sqrt m) + overshoot m B = small m B + upperHalf m B := by
  let D := m.divisors
  have hB := Finset.card_filter_add_card_filter_not
    (s := D.filter (fun d ↦ d ≤ B)) (fun d ↦ d ≤ Nat.sqrt m)
  have hS := Finset.card_filter_add_card_filter_not
    (s := D.filter (fun d ↦ d ≤ Nat.sqrt m)) (fun d ↦ d ≤ B)
  have hcommon : (D.filter (fun d ↦ d ≤ B)).filter (fun d ↦ d ≤ Nat.sqrt m) =
      (D.filter (fun d ↦ d ≤ Nat.sqrt m)).filter (fun d ↦ d ≤ B) := by
    ext d
    simp only [Finset.mem_filter]
    tauto
  have hover : (D.filter (fun d ↦ d ≤ B)).filter (fun d ↦ ¬ d ≤ Nat.sqrt m) =
      D.filter (fun d ↦ d ≤ B ∧ Nat.sqrt m < d) := by
    ext d
    simp only [Finset.mem_filter, not_le, and_assoc]
  have hupper : (D.filter (fun d ↦ d ≤ Nat.sqrt m)).filter (fun d ↦ ¬ d ≤ B) =
      D.filter (fun d ↦ B < d ∧ d ≤ Nat.sqrt m) := by
    ext d
    simp only [Finset.mem_filter, not_le]
    tauto
  rw [hcommon, hover] at hB
  rw [hupper] at hS
  dsimp [D] at hB hS
  dsimp [small, overshoot, upperHalf]
  omega

/-- Square-root hyperbola identity with the fixed-cutoff error shown explicitly. -/
theorem hyperbola_fixed_cutoff (m B : ℕ) :
    m.divisors.card + squareDivisors m + 2 * overshoot m B =
      2 * small m B + 2 * upperHalf m B := by
  have h₁ := divisor_hyperbola m
  have h₂ := lower_half_cutoff m B
  omega

/-- The upper half can be expressed using the squared divisor inequality. -/
theorem upperHalf_as_square (m B : ℕ) :
    upperHalf m B = (m.divisors.filter (fun d ↦ B < d ∧ d * d ≤ m)).card := by
  unfold upperHalf
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.le_sqrt]


/-- Divisor complementation turns the strict upper part of the middle range
into the strict lower part, while square divisors are fixed points. -/
theorem middle_sqrt_partition (m B : ℕ) :
    middle m B + squareAbove m B = 2 * upperHalf m B := by
  let D := m.divisors
  let M := D.filter (fun d ↦ B < d ∧ B < m / d)
  let H := D.filter (fun d ↦ B < d ∧ d ≤ Nat.sqrt m)
  let L := D.filter (fun d ↦ B < d ∧ d < m / d)
  let Z := D.filter (fun d ↦ B < d ∧ d * d = m)
  have hpartM := Finset.card_filter_add_card_filter_not
    (s := M) (fun d ↦ d ≤ Nat.sqrt m)
  have hpartH := Finset.card_filter_add_card_filter_not
    (s := H) (fun d ↦ d * d = m)
  have hMlow : M.filter (fun d ↦ d ≤ Nat.sqrt m) = H := by
    ext d
    simp only [M, H, D, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hB, _⟩, hs⟩
      exact ⟨hd, hB, hs⟩
    · rintro ⟨hd, hB, hs⟩
      have hc := (divisor_le_sqrt_iff m d hd).mp hs
      exact ⟨⟨hd, hB, by omega⟩, hs⟩
  have hHzero : H.filter (fun d ↦ d * d = m) = Z := by
    ext d
    simp only [H, Z, D, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hB, _⟩, hs⟩
      exact ⟨hd, hB, hs⟩
    · rintro ⟨hd, hB, hs⟩
      exact ⟨⟨hd, hB, Nat.le_sqrt.mpr hs.le⟩, hs⟩
  have hHstrict : H.filter (fun d ↦ ¬ d * d = m) = L := by
    ext d
    simp only [H, L, D, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hB, hs⟩, hne⟩
      have hc : d ≤ m / d := (divisor_le_sqrt_iff m d hd).mp hs
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdc : d ≠ m / d := by
        intro heq
        apply hne
        calc
          d * d = d * (m / d) := by rw [← heq]
          _ = m := Nat.mul_div_cancel' hdvd
      exact ⟨hd, hB, by omega⟩
    · rintro ⟨hd, hB, hc⟩
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := by omega
      have hs : d ≤ Nat.sqrt m := (divisor_le_sqrt_iff m d hd).mpr hc.le
      have hsq : d * d < m := by
        calc
          _ < d * (m / d) := Nat.mul_lt_mul_of_pos_left hc hdpos
          _ = m := Nat.mul_div_cancel' hdvd
      exact ⟨⟨hd, hB, hs⟩, by omega⟩
  have hbij : (M.filter (fun d ↦ ¬ d ≤ Nat.sqrt m)).card = L.card := by
    refine Finset.card_bij' (fun d _ ↦ m / d) (fun d _ ↦ m / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hd' : d ∈ D ∧ B < d ∧ B < m / d ∧ ¬ d ≤ Nat.sqrt m := by
        simpa only [M, Finset.mem_filter, and_assoc] using hd
      obtain ⟨hdD, hdB, hcB, hnot⟩ := hd'
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hdD).1
      have hm : m ≠ 0 := (Nat.mem_divisors.mp hdD).2
      have hcD : m / d ∈ D := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm⟩
      have hback : m / (m / d) = d := Nat.div_div_self hdvd hm
      have hcd : m / d < d := by
        have hnot' : ¬ d ≤ m / d := fun h ↦ hnot ((divisor_le_sqrt_iff m d hdD).mpr h)
        omega
      have : m / d ∈ L := by
        simp only [L, Finset.mem_filter]
        exact ⟨hcD, hcB, by simpa only [hback] using hcd⟩
      exact this
    · intro d hd
      have hd' : d ∈ D ∧ B < d ∧ d < m / d := by
        simpa only [L, Finset.mem_filter] using hd
      obtain ⟨hdD, hdB, hdc⟩ := hd'
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hdD).1
      have hm : m ≠ 0 := (Nat.mem_divisors.mp hdD).2
      have hcD : m / d ∈ D := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm⟩
      have hback : m / (m / d) = d := Nat.div_div_self hdvd hm
      have hnot : ¬ m / d ≤ Nat.sqrt m := by
        intro hs
        have h := (divisor_le_sqrt_iff m (m / d) hcD).mp hs
        rw [hback] at h
        omega
      have : m / d ∈ M.filter (fun d ↦ ¬ d ≤ Nat.sqrt m) := by
        simp only [M, Finset.mem_filter]
        exact ⟨⟨hcD, by omega, by simpa only [hback] using hdB⟩, hnot⟩
      exact this
    · intro d hd
      have hdM : d ∈ M := (Finset.mem_filter.mp hd).1
      have hdD : d ∈ D := (Finset.mem_filter.mp hdM).1
      exact Nat.div_div_self (Nat.mem_divisors.mp hdD).1 (Nat.mem_divisors.mp hdD).2
    · intro d hd
      have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
      exact Nat.div_div_self (Nat.mem_divisors.mp hdD).1 (Nat.mem_divisors.mp hdD).2
  rw [hMlow] at hpartM
  rw [hHzero, hHstrict] at hpartH
  dsimp [D, M, H, L, Z, middle, squareAbove, upperHalf] at *
  omega

/-- The fixed band equals twice the upper half plus switching, except that
squares in the upper half are counted only once. -/
theorem band_hyperbola_exact (m B L : ℕ) (hcap : m < B * (L + 1)) :
    band m B L + squareAbove m B = 2 * upperHalf m B + switching m B L := by
  have h₁ := middle_sqrt_partition m B
  have h₂ := Erdos975Pairing.truncated_middle_plus_complements m B L hcap
  change band m B L = middle m B + switching m B L at h₂
  omega

/-- The exact fixed-band/hyperbola comparison for an arbitrary finite family. -/
theorem sum_band_hyperbola_exact {α : Type*} (s : Finset α) (F : α → ℕ)
    (B L : ℕ) (hcap : ∀ i ∈ s, F i < B * (L + 1)) :
    (∑ i ∈ s, band (F i) B L) + ∑ i ∈ s, squareAbove (F i) B =
      2 * (∑ i ∈ s, upperHalf (F i) B) + ∑ i ∈ s, switching (F i) B L := by
  have h : (∑ i ∈ s, (band (F i) B L + squareAbove (F i) B)) =
      ∑ i ∈ s, (2 * upperHalf (F i) B + switching (F i) B L) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact band_hyperbola_exact (F i) B L (hcap i hi)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h

/-- Summed exact hyperbola identity for an arbitrary finite family. -/
theorem sum_hyperbola_fixed_cutoff {α : Type*} (s : Finset α) (F : α → ℕ) (B : ℕ) :
    (∑ i ∈ s, (F i).divisors.card) + (∑ i ∈ s, squareDivisors (F i)) +
        2 * (∑ i ∈ s, overshoot (F i) B) =
      2 * (∑ i ∈ s, small (F i) B) + 2 * (∑ i ∈ s, upperHalf (F i) B) := by
  have h : (∑ i ∈ s, ((F i).divisors.card + squareDivisors (F i) +
        2 * overshoot (F i) B)) =
      ∑ i ∈ s, (2 * small (F i) B + 2 * upperHalf (F i) B) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hyperbola_fixed_cutoff (F i) B
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h

#print axioms divisor_le_sqrt_iff
#print axioms middle_at_sqrt_zero
#print axioms overlap_at_sqrt
#print axioms squareDivisors_eq_indicator
#print axioms divisor_hyperbola
#print axioms lower_half_cutoff
#print axioms hyperbola_fixed_cutoff
#print axioms upperHalf_as_square
#print axioms middle_sqrt_partition
#print axioms band_hyperbola_exact
#print axioms sum_band_hyperbola_exact
#print axioms sum_hyperbola_fixed_cutoff

end Erdos975Hyperbola
