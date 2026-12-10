import Submission.Counting

/-!
# High-multiplicity tails and a bounded-multiplicity reduction

The pair-incidence estimate makes circles with a growing number of incident
points negligible, uniformly over all finite configurations. The remaining
little-o problem is equivalent to its restriction to every fixed multiplicity
bound. This is only a reduction, not a proof of the Erdős 104 target.

This module does not import `Submission.Spec` or assume either of its targets.
-/

open Filter
open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Structure

/-- Qualifying unit circles containing at least `k` points of `P`. -/
noncomputable def richCircles (P : Finset ℝ²) (k : ℕ) : Finset (Sphere ℝ²) := by
  classical
  exact (circleFinset P).filter (fun s => k ≤ (pointsOn P s).card)

/-- Qualifying unit circles containing at most `K` points of `P`.
The qualifying condition still requires at least three points. -/
noncomputable def boundedCircles (P : Finset ℝ²) (K : ℕ) : Finset (Sphere ℝ²) := by
  classical
  exact (circleFinset P).filter (fun s => (pointsOn P s).card ≤ K)

@[simp] lemma mem_richCircles {P : Finset ℝ²} {k : ℕ} {s : Sphere ℝ²} :
    s ∈ richCircles P k ↔ s ∈ circleFinset P ∧ k ≤ (pointsOn P s).card := by
  classical
  simp only [richCircles, Finset.mem_filter]

@[simp] lemma mem_boundedCircles {P : Finset ℝ²} {K : ℕ} {s : Sphere ℝ²} :
    s ∈ boundedCircles P K ↔ s ∈ circleFinset P ∧ (pointsOn P s).card ≤ K := by
  classical
  simp only [boundedCircles, Finset.mem_filter]

/-- The sharper binomial-coefficient tail bound, valid for every threshold. -/
theorem choose_mul_richCard_le (P : Finset ℝ²) (k : ℕ) :
    k.choose 2 * (richCircles P k).card ≤ 2 * P.card.choose 2 := by
  classical
  calc
    _ = ∑ s ∈ richCircles P k, k.choose 2 := by simp [mul_comm]
    _ ≤ ∑ s ∈ richCircles P k, (pointsOn P s).card.choose 2 := by
      apply Finset.sum_le_sum
      intro s hs
      exact Nat.choose_le_choose 2 (mem_richCircles.mp hs).2
    _ ≤ _ := pair_incidence_bound P (richCircles P k)
      (fun s hs => ((mem_circleFinset.mp (mem_richCircles.mp hs).1) :
        s ∈ circles P).1)

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose n 2).symm

/-- For `k ≥ 3`, a `k`-rich circle contributes at least `k` pairs. -/
lemma le_choose_two_of_three_le {k : ℕ} (hk : 3 ≤ k) : k ≤ k.choose 2 := by
  have hpred : 2 ≤ k - 1 := by omega
  have hmul := Nat.mul_le_mul_left k hpred
  have heq := two_mul_choose_two k
  nlinarith

/-- An elementary uniform tail bound in natural numbers. -/
theorem mul_richCard_le_sq (P : Finset ℝ²) {k : ℕ} (hk : 3 ≤ k) :
    k * (richCircles P k).card ≤ P.card ^ 2 := by
  calc
    _ ≤ k.choose 2 * (richCircles P k).card :=
      Nat.mul_le_mul_right _ (le_choose_two_of_three_le hk)
    _ ≤ 2 * P.card.choose 2 := choose_mul_richCard_le P k
    _ = P.card * (P.card - 1) := two_mul_choose_two P.card
    _ ≤ P.card * P.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = P.card ^ 2 := (pow_two _).symm

/-- Real-valued form of the elementary tail bound, including empty configurations. -/
theorem mul_richCard_le_sq_real (P : Finset ℝ²) {k : ℕ} (hk : 3 ≤ k) :
    (k : ℝ) * ((richCircles P k).card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
  exact_mod_cast mul_richCard_le_sq P hk

/-- Increasing the multiplicity cutoff makes the tail arbitrarily small,
with one cutoff working for every finite configuration and all larger thresholds. -/
theorem uniform_high_multiplicity_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ (P : Finset ℝ²) (k : ℕ), K ≤ k →
      ((richCircles P k).card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 3 m, le_max_left _ _, ?_⟩
  intro P k hk
  have hmk : (m : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (le_trans (le_max_right 3 m) hk)
  have hcoef : 1 ≤ ε * (k : ℝ) := calc
    1 ≤ (m : ℝ) * ε := ((div_lt_iff₀ hε).mp hm).le
    _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hmk hε.le
    _ = ε * (k : ℝ) := mul_comm _ _
  calc
    ((richCircles P k).card : ℝ) = 1 * ((richCircles P k).card : ℝ) :=
      (one_mul _).symm
    _ ≤ (ε * (k : ℝ)) * ((richCircles P k).card : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ = ε * ((k : ℝ) * ((richCircles P k).card : ℝ)) := mul_assoc _ _ _
    _ ≤ ε * (P.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
      (mul_richCard_le_sq_real P (le_trans (le_max_left 3 m) hk)) hε.le

/-- The high-multiplicity tail is little-o along any sequence of configurations
when the cutoff tends to infinity. No growth assumption on `P n` is needed. -/
theorem richCircles_isLittleO (P : ℕ → Finset ℝ²) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) :
    (fun n : ℕ => ((richCircles (P n) (k n)).card : ℝ)) =o[atTop]
      (fun n : ℕ => ((P n).card : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨K, _, hK⟩ := uniform_high_multiplicity_tail ε hε
  filter_upwards [hk.eventually (eventually_ge_atTop K)] with n hn
  simpa only [Real.norm_natCast, norm_pow] using hK (P n) (k n) hn

/-- Bounded-multiplicity circles form a subfamily of all qualifying circles. -/
lemma boundedCard_le_count (P : Finset ℝ²) (K : ℕ) :
    (boundedCircles P K).card ≤ (circles P).ncard := by
  rw [← card_circleFinset]
  exact Finset.card_le_card (fun _ hs => (mem_boundedCircles.mp hs).1)

/-- Split the qualifying circles into multiplicity at most `K` and at least `K+1`. -/
lemma count_eq_boundedCard_add_richCard (P : Finset ℝ²) (K : ℕ) :
    (circles P).ncard =
      (boundedCircles P K).card + (richCircles P (K + 1)).card := by
  classical
  rw [← card_circleFinset]
  simpa only [boundedCircles, richCircles, Nat.not_le, Nat.add_one_le_iff] using
    (Finset.card_filter_add_card_filter_not (s := circleFinset P)
      (fun s => (pointsOn P s).card ≤ K)).symm

/-- The uniform little-o bound is equivalent to the same uniform bound for each
fixed multiplicity cutoff. The reverse implication uses the uniform tail bound
and an ε/2 split; it does not establish the bounded-multiplicity estimates. -/
theorem uniform_bound_iff_bounded_multiplicity :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → ((circles P).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2) ↔
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → ((boundedCircles P K).card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  constructor
  · intro h K ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun P hP => ?_⟩
    exact (Nat.cast_le.mpr (boundedCard_le_count P K)).trans (hN P hP)
  · intro h ε hε
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨K, _, htail⟩ := uniform_high_multiplicity_tail (ε / 2) hhalf
    obtain ⟨N, hN⟩ := h K (ε / 2) hhalf
    refine ⟨N, fun P hP => ?_⟩
    have hsplit : ((circles P).ncard : ℝ) =
        ((boundedCircles P K).card : ℝ) + ((richCircles P (K + 1)).card : ℝ) := by
      exact_mod_cast count_eq_boundedCard_add_richCard P K
    calc
      _ = ((boundedCircles P K).card : ℝ) +
          ((richCircles P (K + 1)).card : ℝ) := hsplit
      _ ≤ (ε / 2) * (P.card : ℝ) ^ 2 + (ε / 2) * (P.card : ℝ) ^ 2 :=
        add_le_add (hN P hP) (htail P (K + 1) (Nat.le_succ K))
      _ = ε * (P.card : ℝ) ^ 2 := by ring

/-- Reduction of the original maximum-count little-o formulation to uniform
little-o estimates for every fixed multiplicity bound. This is an equivalence,
not a proof of either side. -/
theorem formulation_iff_bounded_multiplicity :
    ((fun n : ℕ => ((sSup (possible n) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → ((boundedCircles P K).card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 :=
  formulation_iff_uniform_bound.trans uniform_bound_iff_bounded_multiplicity

end Erdos104Structure
