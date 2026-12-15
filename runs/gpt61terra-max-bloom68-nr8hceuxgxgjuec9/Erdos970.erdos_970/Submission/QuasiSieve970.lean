import Submission.MertensSieve970
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Truncated inclusion--exclusion for Jacobsthal intervals

The pointwise odd Bonferroni inequality and a weighted geometric estimate for
its omitted terms.  No assertion about the conjectured quadratic bound is used.
-/

open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Kanold

namespace Erdos970Quasi

/-- Subsets of size at most the sieve order. -/
def smallSubsets {α : Type*} [DecidableEq α] (P : Finset α) (q : ℕ) : Finset (Finset α) :=
  P.powerset.filter (fun S ↦ S.card ≤ q)

/-- The alternating sum on truncated subsets grouped by cardinality. -/
lemma smallSubsets_alternating {α : Type*} [DecidableEq α] (P : Finset α) (q : ℕ) :
    (∑ S ∈ smallSubsets P q, (-1 : ℤ) ^ S.card) =
      ∑ j ∈ range (q + 1), (-1 : ℤ) ^ j * (P.card.choose j : ℤ) := by
  classical
  calc
    _ = ∑ S ∈ P.powerset with S.card ∈ range (q + 1), (-1 : ℤ) ^ S.card := by
      congr 1
      ext S
      simp [smallSubsets]
    _ = ∑ j ∈ range (q + 1),
        ∑ S ∈ P.powerset with S.card = j, (-1 : ℤ) ^ S.card :=
      (Finset.sum_fiberwise_eq_sum_filter P.powerset (range (q + 1))
        (fun S ↦ S.card) (fun S ↦ (-1 : ℤ) ^ S.card)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.powersetCard_eq_filter, Finset.sum_powersetCard]
      simp [mul_comm]

/-- The pointwise Bonferroni lower bound, for an arbitrary finite family. -/
theorem odd_bonferroni {α : Type*} [DecidableEq α] (P : Finset α) (q : ℕ)
    (hq : Odd q) :
    (∑ S ∈ smallSubsets P q, (-1 : ℤ) ^ S.card) ≤
      if P = ∅ then 1 else 0 := by
  classical
  by_cases hP : P = ∅
  · subst P
    simp [smallSubsets, Finset.filter_singleton]
  · rw [smallSubsets_alternating]
    have hcard : 0 < P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.card ≠ 0)
    have heq := Int.alternating_sum_range_choose_eq_choose (n := n) (m := q)
    rw [hn] at *
    rw [heq, hq.neg_one_pow]
    simp only [if_neg hP, neg_mul, one_mul]
    exact neg_nonpos.mpr (by positivity)

/-- Odd Bonferroni as a real inequality. -/
lemma odd_bonferroni_real {α : Type*} [DecidableEq α] (P : Finset α) (q : ℕ)
    (hq : Odd q) :
    (∑ S ∈ smallSubsets P q, (-1 : ℝ) ^ S.card) ≤
      if P = ∅ then 1 else 0 := by
  have h := odd_bonferroni P q hq
  have hc : (((∑ S ∈ smallSubsets P q, (-1 : ℤ) ^ S.card) : ℤ) : ℝ) ≤
      ((if P = ∅ then 1 else 0 : ℤ) : ℝ) := by exact_mod_cast h
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ite,
    Int.cast_zero] using hc

/-- There are at most `(q+1)*(k+1)^q` subsets of size at most `q`. -/
lemma smallSubsets_card_le {α : Type*} [DecidableEq α] (P : Finset α) (q k : ℕ)
    (hP : P.card ≤ k) :
    (smallSubsets P q).card ≤ (q + 1) * (k + 1) ^ q := by
  classical
  have heq : (smallSubsets P q).card =
      ∑ j ∈ range (q + 1), P.card.choose j := by
    calc
      (smallSubsets P q).card = ∑ S ∈ P.powerset with S.card ∈ range (q+1), 1 := by
        rw [← Finset.card_eq_sum_ones]
        congr 1
        ext S
        simp [smallSubsets]
      _ = ∑ j ∈ range (q+1), ∑ S ∈ P.powerset with S.card = j, 1 :=
        (Finset.sum_fiberwise_eq_sum_filter P.powerset (range (q+1))
          (fun S ↦ S.card) (fun _ ↦ (1 : ℕ))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.powersetCard_eq_filter]
        simp [Finset.card_powersetCard]
  rw [heq]
  calc
    _ ≤ ∑ _j ∈ range (q + 1), (k+1)^q := by
      apply Finset.sum_le_sum
      intro j hj
      have hjq : j ≤ q := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      calc
        P.card.choose j ≤ P.card ^ j := Nat.choose_le_pow _ _
        _ ≤ (k+1)^j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (k+1)^q := Nat.pow_le_pow_right (by omega) hjq
    _ = (q+1) * (k+1)^q := by simp

/-- Euler density, reciprocal mass, and a positive weighted Euler product. -/
noncomputable def realDensity (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - (p : ℝ)⁻¹)

noncomputable def reciprocalMass (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (p : ℝ)⁻¹

noncomputable def weightedProduct (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 + 2 * (p : ℝ)⁻¹)

noncomputable def truncatedDensity (P : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ S ∈ smallSubsets P q, (-1 : ℝ)^S.card * ∏ p ∈ S, (p : ℝ)⁻¹

noncomputable def omittedMass (P : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ S ∈ P.powerset with q < S.card, ∏ p ∈ S, (p : ℝ)⁻¹

lemma weightedProduct_pos (P : Finset ℕ) : 0 < weightedProduct P := by
  unfold weightedProduct
  apply Finset.prod_pos
  intro p hp
  positivity

lemma realDensity_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ realDensity P := by
  unfold realDensity
  apply Finset.prod_nonneg
  intro p hp
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have h : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    have := one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hpR
    simpa only [one_div] using this
  linarith

/-- For prime reciprocals `x≤1/2`, `(1-x)(1+2x)≥1`. -/
lemma density_mul_weightedProduct_ge_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (1 : ℝ) ≤ realDensity P * weightedProduct P := by
  unfold realDensity weightedProduct
  rw [← Finset.prod_mul_distrib]
  calc
    (1 : ℝ) = ∏ _p ∈ P, (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) * (1 + 2 * (p : ℝ)⁻¹) := by
      apply Finset.prod_le_prod (by intro p hp; positivity)
      intro p hp
      have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      have hi : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        have := one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hpR
        simpa only [one_div] using this
      have hi0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      nlinarith [mul_nonneg hi0 (show (0 : ℝ) ≤ 1 - 2 * (p : ℝ)⁻¹ by linarith)]

/-- The positive weight is controlled by the reciprocal mass. -/
lemma weightedProduct_le_exp (P : Finset ℕ) :
    weightedProduct P ≤ Real.exp (2 * reciprocalMass P) := by
  have h := Real.prod_one_add_le_exp_sum P (f := fun p : ℕ ↦ 2 * (p : ℝ)⁻¹)
    (by intro p; positivity)
  simpa only [weightedProduct, reciprocalMass, Finset.mul_sum] using h

/-- A convenient exponential lower bound for the Euler density. -/
lemma realDensity_ge_exp_neg_two (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Real.exp (-2 * reciprocalMass P) ≤ realDensity P := by
  have hden0 := realDensity_nonneg P hP
  have hweight := weightedProduct_le_exp P
  have hprod : 1 ≤ realDensity P * Real.exp (2 * reciprocalMass P) := by
    have h := density_mul_weightedProduct_ge_one P hP
    have hm := mul_le_mul_of_nonneg_left hweight hden0
    linarith
  apply le_of_mul_le_mul_right _ (Real.exp_pos (2 * reciprocalMass P))
  have heq : Real.exp (-2 * reciprocalMass P) * Real.exp (2 * reciprocalMass P) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [heq]
  exact hprod

lemma omittedMass_nonneg (P : Finset ℕ) (q : ℕ) : 0 ≤ omittedMass P q := by
  unfold omittedMass
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.prod_nonneg
  intro p hp
  positivity

/-- The omitted reciprocal mass is geometrically bounded by the positive
Euler product, without a factorial estimate. -/
lemma omittedMass_geometric (P : Finset ℕ) (q : ℕ) :
    (2 : ℝ) ^ (q+1) * omittedMass P q ≤ weightedProduct P := by
  classical
  unfold omittedMass weightedProduct
  calc
    (2 : ℝ) ^ (q+1) * (∑ S ∈ P.powerset with q < S.card,
        ∏ p ∈ S, (p : ℝ)⁻¹) =
      ∑ S ∈ P.powerset with q < S.card,
        (2 : ℝ) ^ (q+1) * ∏ p ∈ S, (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ ∑ S ∈ P.powerset with q < S.card, ∏ p ∈ S, (2 : ℝ) * (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro S hS
      have hcard : q+1 ≤ S.card := by
        have hh := (Finset.mem_filter.mp hS).2
        omega
      have hpow : (2 : ℝ) ^ (q+1) ≤ 2 ^ S.card :=
        pow_le_pow_right₀ (by norm_num) hcard
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const]
      exact mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg (by intro p hp; positivity))
    _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (2 : ℝ) * (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro S hS hn
      apply Finset.prod_nonneg
      intro p hp
      positivity
    _ = ∏ p ∈ P, (1 + 2 * (p : ℝ)⁻¹) := (Finset.prod_one_add P).symm

lemma realDensity_expansion (P : Finset ℕ) :
    realDensity P = ∑ S ∈ P.powerset,
      (-1 : ℝ)^S.card * ∏ p ∈ S, (p : ℝ)⁻¹ := by
  unfold realDensity
  rw [Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one]

/-- The loss from truncation is at most the mass of the omitted subsets. -/
lemma density_sub_truncated_le_omitted (P : Finset ℕ) (q : ℕ) :
    realDensity P - truncatedDensity P q ≤ omittedMass P q := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not P.powerset
    (fun S ↦ S.card ≤ q) (fun S ↦ (-1 : ℝ)^S.card * ∏ p ∈ S, (p : ℝ)⁻¹)
  have heq : realDensity P - truncatedDensity P q =
      ∑ S ∈ P.powerset with q < S.card,
        (-1 : ℝ)^S.card * ∏ p ∈ S, (p : ℝ)⁻¹ := by
    rw [realDensity_expansion]
    unfold truncatedDensity smallSubsets
    have hsplit' : (∑ S ∈ P.powerset with S.card ≤ q,
        (-1 : ℝ)^S.card * ∏ p ∈ S, (p : ℝ)⁻¹) +
        (∑ S ∈ P.powerset with q < S.card,
          (-1 : ℝ)^S.card * ∏ p ∈ S, (p : ℝ)⁻¹) =
        ∑ S ∈ P.powerset, (-1 : ℝ)^S.card * ∏ p ∈ S, (p : ℝ)⁻¹ := by
      simpa only [not_le] using hsplit
    linarith
  rw [heq]
  unfold omittedMass
  apply Finset.sum_le_sum
  intro S hS
  have hs : (-1 : ℝ)^S.card ≤ 1 := by
    have := le_abs_self ((-1 : ℝ)^S.card)
    simpa only [abs_neg_one_pow] using this
  have hp : 0 ≤ ∏ p ∈ S, (p : ℝ)⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    positivity
  nlinarith

/-- Truncating the prime divisibility indicators is a pointwise lower bound. -/
lemma pointwise_bonferroni (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (q x : ℕ) (hq : Odd q) :
    (∑ S ∈ smallSubsets P q, (-1 : ℝ)^S.card *
      (if subproduct S ∣ x then 1 else 0)) ≤
      if ∀ p ∈ P, ¬ p ∣ x then 1 else 0 := by
  classical
  let T := P.filter (fun p ↦ p ∣ x)
  have hfilter : (smallSubsets P q).filter (fun S ↦ subproduct S ∣ x) =
      smallSubsets T q := by
    ext S
    simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hdvd⟩
      have hsprime : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hsub hp)
      have hall := (subproduct_dvd_iff hsprime x).mp hdvd
      refine ⟨?_, hcard⟩
      intro p hp
      exact Finset.mem_filter.mpr ⟨hsub hp, hall p hp⟩
    · rintro ⟨hsub, hcard⟩
      have hsubP : S ⊆ P := fun p hp ↦ (Finset.mem_filter.mp (hsub hp)).1
      have hsprime : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hsubP hp)
      refine ⟨⟨hsubP, hcard⟩, (subproduct_dvd_iff hsprime x).mpr ?_⟩
      intro p hp
      exact (Finset.mem_filter.mp (hsub hp)).2
  have hzero : T = ∅ ↔ ∀ p ∈ P, ¬ p ∣ x := by
    simp only [T, Finset.filter_eq_empty_iff]
  have h := odd_bonferroni_real T q hq
  simp only [hzero] at h
  have heq : (∑ S ∈ smallSubsets P q, (-1 : ℝ)^S.card *
      (if subproduct S ∣ x then 1 else 0)) =
      ∑ S ∈ smallSubsets T q, (-1 : ℝ)^S.card := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [hfilter]
  rw [heq]
  exact h

/-- The sieve main term is bounded below by the truncated main term minus one
unit of discrepancy per retained subset. -/
theorem survivors_truncated_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a N q : ℕ) (hq : Odd q) :
    (N : ℝ) * truncatedDensity P q - (smallSubsets P q).card ≤
      ((survivors P a N 1).card : ℝ) := by
  classical
  let F := smallSubsets P q
  have hpoint (x : ℕ) := pointwise_bonferroni P hP q x hq
  have hsum := Finset.sum_le_sum (s := Ico a (a+N)) (fun x _ ↦ hpoint x)
  have hcard : (∑ x ∈ Ico a (a+N),
      (if ∀ p ∈ P, ¬ p ∣ x then 1 else 0 : ℝ)) =
      ((survivors P a N 1).card : ℝ) := by
    simp only [survivors, one_dvd, true_and, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hactual : (∑ S ∈ F, (-1 : ℝ)^S.card *
      (((Ico a (a+N)).filter (fun x ↦ subproduct S ∣ x)).card : ℝ)) ≤
      ((survivors P a N 1).card : ℝ) := by
    rw [← hcard]
    calc
      _ = ∑ x ∈ Ico a (a+N), ∑ S ∈ F, (-1 : ℝ)^S.card *
          (if subproduct S ∣ x then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S hS
        rw [← Finset.mul_sum]
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by simpa only [F] using hsum
  have hterm (S : Finset ℕ) (hS : S ∈ F) :
      (-1 : ℝ)^S.card * ((N : ℝ) * ∏ p ∈ S, (p : ℝ)⁻¹) ≤
        (-1 : ℝ)^S.card *
          (((Ico a (a+N)).filter (fun x ↦ subproduct S ∣ x)).card : ℝ) + 1 := by
    have hsub : S ⊆ P := by
      exact Finset.mem_powerset.mp ((Finset.mem_filter.mp hS).1)
    have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ hP p (hsub hp)
    have hd : 0 < subproduct S := subproduct_pos hSp
    have hdisQ := count_dvd_discrepancy a N (subproduct S) hd
    have hdis' : (((|(((Ico a (a+N)).filter (fun x ↦ subproduct S ∣ x)).card : ℚ) -
        (N : ℚ) / (subproduct S : ℕ)| : ℚ) : ℝ)) < 1 := by exact_mod_cast hdisQ
    have hdis : |(((Ico a (a+N)).filter (fun x ↦ subproduct S ∣ x)).card : ℝ) -
        (N : ℝ) / (subproduct S : ℕ)| < 1 := by
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast] using hdis'
    have hp : (∏ p ∈ S, (p : ℝ)⁻¹) = ((subproduct S : ℕ) : ℝ)⁻¹ := by
      simp only [Finset.prod_inv_distrib, subproduct, Nat.cast_prod]
    have habs : |(-1 : ℝ)^S.card *
        ((((Ico a (a+N)).filter (fun x ↦ subproduct S ∣ x)).card : ℝ) -
          (N : ℝ) / (subproduct S : ℕ))| < 1 := by
      simpa only [abs_mul, abs_neg_one_pow, one_mul] using hdis
    have hl := (abs_lt.mp habs).1
    rw [hp]
    simp only [div_eq_mul_inv] at hl
    nlinarith
  have hterms := Finset.sum_le_sum hterm
  have heq : (∑ S ∈ F, (-1 : ℝ)^S.card * ((N : ℝ) * ∏ p ∈ S, (p : ℝ)⁻¹)) =
      (N : ℝ) * truncatedDensity P q := by
    unfold truncatedDensity
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  rw [heq, Finset.sum_add_distrib] at hterms
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hterms
  linarith

/-- If the weighted product is at most `V`, enough truncation terms retain at
least `1/(2V)` of the density. -/
lemma truncatedDensity_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (q : ℕ) (V : ℝ) (hV : 0 < V) (hweight : weightedProduct P ≤ V)
    (hpow : 2 * V^2 ≤ (2 : ℝ)^(q+1)) :
    1 ≤ 2 * V * truncatedDensity P q := by
  have hdensity0 := realDensity_nonneg P hP
  have hdenV : 1 ≤ realDensity P * V := by
    have h := density_mul_weightedProduct_ge_one P hP
    have h' := mul_le_mul_of_nonneg_left hweight hdensity0
    nlinarith
  have homit0 := omittedMass_nonneg P q
  have hgeom := omittedMass_geometric P q
  have homit : 2 * V * omittedMass P q ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hpow homit0
    have hh : V * (2 * V * omittedMass P q) ≤ V * 1 := by
      nlinarith
    exact le_of_mul_le_mul_left hh hV
  have htr := density_sub_truncated_le_omitted P q
  have htr' := mul_le_mul_of_nonneg_left htr (le_of_lt hV)
  nlinarith

/-- A general odd-order sieve criterion using only a bound for the weighted
Euler product.  The stated integer is an actual interval length. -/
theorem isBound_of_weight (k q M : ℕ) (hq : Odd q) (hM : 0 < M)
    (hweight : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
      weightedProduct P ≤ (M : ℝ))
    (hpow : 2 * (M : ℝ)^2 ≤ (2 : ℝ)^(q+1)) :
    IsJacobsthalBound k (2 * M * ((q+1) * (k+1)^q + 1)) := by
  classical
  let N := 2 * M * ((q+1) * (k+1)^q + 1)
  apply (int_iff_nat_starts k N).mpr
  intro n hn hncard a
  by_contra hno
  let P := n.primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hcard : P.card ≤ k := hncard
  have hMt : (0 : ℝ) < M := by exact_mod_cast hM
  have htr := truncatedDensity_lower P hP q M hMt (hweight P hP hcard) hpow
  have hs := survivors_truncated_lower P hP a N q hq
  have hsmall := smallSubsets_card_le P q k hcard
  have hsmallR : ((smallSubsets P q).card : ℝ) ≤
      ((q+1 : ℕ) : ℝ) * (((k+1 : ℕ) : ℝ)^q) := by exact_mod_cast hsmall
  let X : ℝ := ((q+1 : ℕ) : ℝ) * (((k+1 : ℕ) : ℝ)^q) + 1
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hNX : (N : ℝ) = 2 * (M : ℝ) * X := by
    simp only [N, X, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hmul : X ≤ X * (2 * (M : ℝ) * truncatedDensity P q) :=
    le_mul_of_one_le_right hX0 htr
  have hNmain : ((smallSubsets P q).card : ℝ) + 1 ≤
      (N : ℝ) * truncatedDensity P q := by
    rw [hNX]
    dsimp [X] at hsmallR ⊢ hmul
    nlinarith
  have hz : survivors P a N 1 = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hx⟩
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨p, hpP, hpx⟩ := interval_prime_cover n a N hn hno x hx'.1
    exact hx'.2.2 p hpP hpx
  rw [hz] at hs
  simp only [Finset.card_empty, Nat.cast_zero] at hs
  linarith

end Erdos970Quasi
