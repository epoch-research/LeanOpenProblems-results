import FormalConjecturesUtil

/-!
# A divisor-pairing identity for Erdős 975

The middle range in the cubic and higher-degree cases cannot be eliminated by
pairing small divisors with their complements.  This file proves the exact
finite divisor partition independently of the admitted conjecture in Spec.
-/

open Finset Filter Topology

namespace Erdos975Pairing

/-- The number of factor pairs is the number of positive divisors. -/
theorem card_factor_pairs (m : ℕ) :
    m.divisorsAntidiagonal.card = m.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

/-- Filtering factor pairs by their first coordinate agrees with filtering divisors. -/
theorem card_small_factor_pairs (m B : ℕ) :
    (m.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ B)).card =
      (m.divisors.filter (fun d ↦ d ≤ B)).card := by
  rw [← Nat.map_div_right_divisors, Finset.filter_map, Finset.card_map]
  rfl

/-- Filtering factor pairs by both coordinates gives the unpaired middle range. -/
theorem card_middle_factor_pairs (m B : ℕ) :
    (m.divisorsAntidiagonal.filter (fun p ↦ B < p.1 ∧ B < p.2)).card =
      (m.divisors.filter (fun d ↦ B < d ∧ B < m / d)).card := by
  rw [← Nat.map_div_right_divisors, Finset.filter_map, Finset.card_map]
  rfl

/-- The small-first and small-second factor pairs are equinumerous. -/
theorem card_small_factor_pairs_swap (m B : ℕ) :
    (m.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ B)).card =
      (m.divisorsAntidiagonal.filter (fun p ↦ p.2 ≤ B)).card := by
  refine Finset.card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    simpa only [Finset.mem_filter, Nat.swap_mem_divisorsAntidiagonal, Prod.fst_swap,
      Prod.snd_swap] using hp
  · intro p hp
    simpa only [Finset.mem_filter, Nat.swap_mem_divisorsAntidiagonal, Prod.fst_swap,
      Prod.snd_swap] using hp
  · intro p hp
    simp
  · intro p hp
    simp

/-- Complementation `d ↦ m/d` preserves the number of divisors satisfying
any decidable condition, with the condition pulled back along the complement. -/
theorem card_filter_complements (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (m.divisors.filter P).card =
      (m.divisors.filter (fun d ↦ P (m / d))).card := by
  refine Finset.card_bij' (fun d _ ↦ m / d) (fun d _ ↦ m / d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdvd, hm⟩ := Nat.mem_divisors.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm⟩, ?_⟩
    simpa [Nat.div_div_self hdvd hm] using hp
  · intro d hd
    obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdvd, hm⟩ := Nat.mem_divisors.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm⟩, hp⟩
  · intro d hd
    have hdvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hm : m ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).2
    exact Nat.div_div_self hdvd hm
  · intro d hd
    have hdvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hm : m ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).2
    exact Nat.div_div_self hdvd hm

/-- When the upper cutoff dominates `m/B`, divisors in the fixed band consist
of the middle divisors and complements of small divisors.  This is the exact
finite identity used to compare the variable and fixed middle ranges. -/
theorem truncated_middle_plus_complements (m B L : ℕ) (hcap : m < B * (L + 1)) :
    (m.divisors.filter (fun d ↦ B < d ∧ d ≤ L)).card =
      (m.divisors.filter (fun d ↦ B < d ∧ B < m / d)).card +
        (m.divisors.filter (fun r ↦ r ≤ B ∧ B < m / r ∧ m / r ≤ L)).card := by
  let D := m.divisors.filter (fun d ↦ B < d ∧ d ≤ L)
  have hmiddle : D.filter (fun d ↦ B < m / d) =
      m.divisors.filter (fun d ↦ B < d ∧ B < m / d) := by
    ext d
    simp only [D, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, hlo, _⟩, hmid⟩
      exact ⟨hd, hlo, hmid⟩
    · rintro ⟨hd, hlo, hmid⟩
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hle : d ≤ L := by
        by_contra! hlt
        have h1 : B * (L + 1) ≤ B * d := Nat.mul_le_mul_left B (by omega)
        have h2 : B * d ≤ d * (m / d) := by
          rw [Nat.mul_comm B d]
          exact Nat.mul_le_mul_left d (Nat.le_of_lt hmid)
        have heq : d * (m / d) = m := Nat.mul_div_cancel' hdvd
        omega
      exact ⟨⟨hd, hlo, hle⟩, hmid⟩
  have hother : D.filter (fun d ↦ ¬B < m / d) =
      m.divisors.filter (fun d ↦ B < d ∧ d ≤ L ∧ m / d ≤ B) := by
    ext d
    simp only [D, Finset.mem_filter, not_lt, and_assoc]
  have hcomp := card_filter_complements m (fun d ↦ B < d ∧ d ≤ L ∧ m / d ≤ B)
  have hpull : m.divisors.filter (fun r ↦ B < m / r ∧ m / r ≤ L ∧ m / (m / r) ≤ B) =
      m.divisors.filter (fun r ↦ r ≤ B ∧ B < m / r ∧ m / r ≤ L) := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, h1, h2, h3⟩
      obtain ⟨hrdvd, hm⟩ := Nat.mem_divisors.mp hr
      have heq : m / (m / r) = r := Nat.div_div_self hrdvd hm
      exact ⟨hr, by simpa [heq] using h3, h1, h2⟩
    · rintro ⟨hr, h1, h2, h3⟩
      obtain ⟨hrdvd, hm⟩ := Nat.mem_divisors.mp hr
      have heq : m / (m / r) = r := Nat.div_div_self hrdvd hm
      exact ⟨hr, h2, h3, by simpa [heq] using h1⟩
  change (m.divisors.filter (fun d ↦ B < d ∧ d ≤ L)).card = _
  have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun d ↦ B < m / d)
  rw [hmiddle, hother] at hsplit
  change (m.divisors.filter (fun d ↦ B < d ∧ d ≤ L ∧ m / d ≤ B)).card =
    (m.divisors.filter (fun r ↦ B < m / r ∧ m / r ≤ L ∧ m / (m / r) ≤ B)).card at hcomp
  rw [hpull] at hcomp
  dsimp [D] at hsplit
  omega

/-- The fixed-band identity summed over an arbitrary finite family. -/
theorem sum_truncated_middle_plus_complements {α : Type*} (s : Finset α) (F : α → ℕ)
    (B L : ℕ) (hcap : ∀ i ∈ s, F i < B * (L + 1)) :
    (∑ i ∈ s, ((F i).divisors.filter (fun d ↦ B < d ∧ d ≤ L)).card) =
      (∑ i ∈ s, ((F i).divisors.filter (fun d ↦ B < d ∧ B < F i / d)).card) +
        ∑ i ∈ s, ((F i).divisors.filter (fun r ↦ r ≤ B ∧ B < F i / r ∧ F i / r ≤ L)).card := by
  calc
    _ = ∑ i ∈ s, (((F i).divisors.filter (fun d ↦ B < d ∧ B < F i / d)).card +
        ((F i).divisors.filter (fun r ↦ r ≤ B ∧ B < F i / r ∧ F i / r ≤ L)).card) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact truncated_middle_plus_complements (F i) B L (hcap i hi)
    _ = _ := by rw [Finset.sum_add_distrib]

/-- If `m > B²`, each divisor is either small, paired with a small divisor,
or has both it and its complementary divisor greater than `B`. -/
theorem divisor_pair_partition (m B : ℕ) (h : B * B < m) :
    m.divisors.card =
      2 * (m.divisors.filter (fun d ↦ d ≤ B)).card +
        (m.divisors.filter (fun d ↦ B < d ∧ B < m / d)).card := by
  let D := m.divisorsAntidiagonal
  have hdisjoint (p : ℕ × ℕ) (hp : p ∈ D) (hleft : p.1 ≤ B) (hright : p.2 ≤ B) : False := by
    have heq : p.1 * p.2 = m := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hle : p.1 * p.2 ≤ B * B := Nat.mul_le_mul hleft hright
    omega
  have hfilter : (D.filter (fun p ↦ ¬p.1 ≤ B)).filter (fun p ↦ p.2 ≤ B) =
      D.filter (fun p ↦ p.2 ≤ B) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hr⟩
      exact ⟨hp, hr⟩
    · rintro ⟨hp, hr⟩
      refine ⟨⟨hp, ?_⟩, hr⟩
      intro hl
      exact hdisjoint p hp hl hr
  have hpart₁ := Finset.card_filter_add_card_filter_not
    (s := D) (fun p ↦ p.1 ≤ B)
  have hpart₂ := Finset.card_filter_add_card_filter_not
    (s := D.filter (fun p ↦ ¬p.1 ≤ B)) (fun p ↦ p.2 ≤ B)
  rw [hfilter] at hpart₂
  have hmiddle : (D.filter (fun p ↦ ¬p.1 ≤ B)).filter (fun p ↦ ¬p.2 ≤ B) =
      D.filter (fun p ↦ B < p.1 ∧ B < p.2) := by
    ext p
    simp only [Finset.mem_filter, not_le, and_assoc]
  rw [hmiddle] at hpart₂
  have hswap := card_small_factor_pairs_swap m B
  have hD := card_factor_pairs m
  have hsmall := card_small_factor_pairs m B
  have hmid := card_middle_factor_pairs m B
  dsimp [D] at hpart₁ hpart₂
  omega

/-- No divisor and its complement can both exceed `B` when `m ≤ B²`. -/
theorem middle_card_zero_of_le (m B : ℕ) (h : m ≤ B * B) :
    (m.divisors.filter (fun d ↦ B < d ∧ B < m / d)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro d hd
  rintro ⟨hlo, hmid⟩
  have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := by omega
  have h1 : B * B ≤ B * d := Nat.mul_le_mul_left B (Nat.le_of_lt hlo)
  have h2 : B * d < (m / d) * d := Nat.mul_lt_mul_of_pos_right hmid hdpos
  have heq : (m / d) * d = m := Nat.div_mul_cancel hdvd
  omega

/-- The pointwise partition also holds for any finite family of values
whose members are all larger than the square of the cutoff. -/
theorem sum_divisor_pair_partition {α : Type*} (s : Finset α) (F : α → ℕ) (B : ℕ)
    (h : ∀ i ∈ s, B * B < F i) :
    (∑ i ∈ s, (F i).divisors.card) =
      2 * (∑ i ∈ s, ((F i).divisors.filter (fun d ↦ d ≤ B)).card) +
        ∑ i ∈ s, ((F i).divisors.filter (fun d ↦ B < d ∧ B < F i / d)).card := by
  calc
    _ = ∑ i ∈ s, (2 * ((F i).divisors.filter (fun d ↦ d ≤ B)).card +
        ((F i).divisors.filter (fun d ↦ B < d ∧ B < F i / d)).card) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact divisor_pair_partition (F i) B (h i hi)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Exact finite decomposition including the exceptional values `F i ≤ B²`.
This avoids assuming that every member of the family is already large. -/
theorem sum_partition_with_exceptions {α : Type*} (s : Finset α) (F : α → ℕ) (B : ℕ) :
    (∑ i ∈ s, (F i).divisors.card) +
        2 * (∑ i ∈ s.filter (fun i ↦ F i ≤ B * B),
          ((F i).divisors.filter (fun d ↦ d ≤ B)).card) =
      2 * (∑ i ∈ s, ((F i).divisors.filter (fun d ↦ d ≤ B)).card) +
        (∑ i ∈ s.filter (fun i ↦ B * B < F i),
          ((F i).divisors.filter (fun d ↦ B < d ∧ B < F i / d)).card) +
        ∑ i ∈ s.filter (fun i ↦ F i ≤ B * B), (F i).divisors.card := by
  have hsum := sum_divisor_pair_partition (s.filter (fun i ↦ B * B < F i)) F B
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have htotal := Finset.sum_filter_add_sum_filter_not s (fun i ↦ B * B < F i)
    (fun i ↦ (F i).divisors.card)
  have hsmall := Finset.sum_filter_add_sum_filter_not s (fun i ↦ B * B < F i)
    (fun i ↦ ((F i).divisors.filter (fun d ↦ d ≤ B)).card)
  have hfilter : s.filter (fun i ↦ ¬B * B < F i) = s.filter (fun i ↦ F i ≤ B * B) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
  rw [hfilter] at htotal hsmall
  omega

/-- Complete finite identity behind the fixed-modulus reduction.  The last
sum on the left is the complementary-divisor error; the two exceptional
sums account for values at most `B²`. -/
theorem finite_fixed_band_identity {α : Type*} (s : Finset α) (F : α → ℕ)
    (B L : ℕ) (hcap : ∀ i ∈ s, F i < B * (L + 1)) :
    (∑ i ∈ s, (F i).divisors.card) +
      2 * (∑ i ∈ s.filter (fun i ↦ F i ≤ B * B),
        ((F i).divisors.filter (fun d ↦ d ≤ B)).card) +
      (∑ i ∈ s, ((F i).divisors.filter
        (fun r ↦ r ≤ B ∧ B < F i / r ∧ F i / r ≤ L)).card) =
    2 * (∑ i ∈ s, ((F i).divisors.filter (fun d ↦ d ≤ B)).card) +
      (∑ i ∈ s, ((F i).divisors.filter (fun d ↦ B < d ∧ d ≤ L)).card) +
      ∑ i ∈ s.filter (fun i ↦ F i ≤ B * B), (F i).divisors.card := by
  have hpart := sum_partition_with_exceptions s F B
  have hband := sum_truncated_middle_plus_complements s F B L hcap
  have hzero : (∑ i ∈ s.filter (fun i ↦ F i ≤ B * B),
      ((F i).divisors.filter (fun d ↦ B < d ∧ B < F i / d)).card) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact middle_card_zero_of_le (F i) B (Finset.mem_filter.mp hi).2
  have hmid := Finset.sum_filter_add_sum_filter_not s (fun i ↦ B * B < F i)
    (fun i ↦ ((F i).divisors.filter (fun d ↦ B < d ∧ B < F i / d)).card)
  have hfilter : s.filter (fun i ↦ ¬B * B < F i) = s.filter (fun i ↦ F i ≤ B * B) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
  rw [hfilter, hzero, add_zero] at hmid
  omega

/-- An integer count cannot approximate a positive expectation below `1/2`
in absolute error more closely than that expectation.  This is the pointwise
obstruction to summing absolute discrepancies for sparse large moduli. -/
theorem integer_count_abs_discrepancy (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    u ≤ |(n : ℝ) - u| := by
  by_cases hn : n = 0
  · subst n
    simp [abs_of_nonneg hu]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hnonneg : 0 ≤ (n : ℝ) - u := by linarith
    rw [abs_of_nonneg hnonneg]
    linarith

/-- At the normalized level, a positive total limit exists if and only if the
nonnegative middle term has a finite limit, provided the paired small term has
a positive limit and the remainder tends to zero.  No value is prescribed for
the middle limit. -/
theorem positive_limit_iff_middle {α : Type*} {l : Filter α} [l.NeBot]
    (s a m r : α → ℝ) (C : ℝ) (hC : 0 < C)
    (hrel : ∀ᶠ x in l, s x = 2 * a x + m x + r x)
    (ha : Filter.Tendsto a l (𝓝 C))
    (hr : Filter.Tendsto r l (𝓝 0))
    (hmnonneg : ∀ᶠ x in l, 0 ≤ m x) :
    (∃ c > 0, Filter.Tendsto s l (𝓝 c)) ↔
      (∃ v ≥ 0, Filter.Tendsto m l (𝓝 v)) := by
  constructor
  · rintro ⟨c, hc, hs⟩
    have haux : Filter.Tendsto (fun x ↦ s x - 2 * a x - r x) l (𝓝 (c - 2 * C)) := by
      simpa using (hs.sub (tendsto_const_nhds.mul ha)).sub hr
    have hm : Filter.Tendsto m l (𝓝 (c - 2 * C)) := by
      apply haux.congr'
      filter_upwards [hrel] with x hx
      linarith
    exact ⟨c - 2 * C, ge_of_tendsto hm hmnonneg, hm⟩
  · rintro ⟨v, hv, hm⟩
    have haux : Filter.Tendsto (fun x ↦ 2 * a x + m x + r x) l (𝓝 (2 * C + v)) := by
      simpa using ((tendsto_const_nhds.mul ha).add hm).add hr
    have hs : Filter.Tendsto s l (𝓝 (2 * C + v)) := by
      apply haux.congr'
      filter_upwards [hrel] with x hx
      exact hx.symm
    exact ⟨2 * C + v, by linarith, hs⟩

#print axioms card_filter_complements
#print axioms truncated_middle_plus_complements
#print axioms sum_truncated_middle_plus_complements
#print axioms divisor_pair_partition
#print axioms middle_card_zero_of_le
#print axioms sum_divisor_pair_partition
#print axioms sum_partition_with_exceptions
#print axioms finite_fixed_band_identity
#print axioms integer_count_abs_discrepancy
#print axioms positive_limit_iff_middle

end Erdos975Pairing
