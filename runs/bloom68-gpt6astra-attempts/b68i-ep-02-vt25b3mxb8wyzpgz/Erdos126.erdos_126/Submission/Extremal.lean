import Submission.Growth

/-!
An attained inverse extremal function and an exact record-maximizer reduction.
These results are independent of either admitted theorem in `Spec.lean`.
They isolate a necessary structure of a counterexample; they do not assert
that such a counterexample exists.
-/

open Filter

namespace Bounds126

/-- A cardinality realizable using at most `r` distinct sum primes. -/
def FeasibleCard (r n : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card = n ∧ pairCount A ≤ r

lemma feasibleCard_zero (r : ℕ) : FeasibleCard r 0 := by
  refine ⟨∅, rfl, ?_⟩
  simp [pairCount, pairProd]

lemma feasibleCard_bound {r n : ℕ} (h : FeasibleCard r n) : n ≤ 2 ^ r + 1 := by
  obtain ⟨A, hA, hr⟩ := h
  have hb := card_bound_of_primeFactors_card_le A r hr
  simpa only [hA] using hb

/-- Largest attainable cardinality at a given prime budget. -/
noncomputable def maxCard (r : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (FeasibleCard r) (2 ^ r + 1)

lemma maxCard_attained (r : ℕ) : FeasibleCard r (maxCard r) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (feasibleCard_zero r)

lemma le_maxCard {r n : ℕ} (h : FeasibleCard r n) : n ≤ maxCard r := by
  classical
  exact Nat.le_findGreatest (feasibleCard_bound h) h

lemma maxCard_le (r : ℕ) : maxCard r ≤ 2 ^ r + 1 :=
  feasibleCard_bound (maxCard_attained r)

lemma card_le_maxCard (A : Finset ℕ) : A.card ≤ maxCard (pairCount A) :=
  le_maxCard ⟨A, rfl, le_rfl⟩

lemma maxCard_monotone : Monotone maxCard := by
  intro r s hrs
  obtain ⟨A, hA, hr⟩ := maxCard_attained r
  exact le_maxCard ⟨A, hA, hr.trans hrs⟩

lemma maxCard_pos (r : ℕ) : 0 < maxCard r := by
  have h : FeasibleCard r 1 := by
    refine ⟨{0}, by simp, ?_⟩
    simp [pairCount, pairProd]
  exact lt_of_lt_of_le (by decide : 0 < 1) (le_maxCard h)

/-- The conjecture's exact finite-set criterion, expressed without a chosen
maximal function. -/
def CardPowerGrowth : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card → A.card ^ k ≤ 2 ^ pairCount A

lemma universal_superlog_iff_cardPowerGrowth :
    (∀ f : ℕ → ℕ, IsMaximalCount f →
      Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop) ↔
      CardPowerGrowth := by
  constructor
  · intro h
    exact (maximal_superlog_iff_card_power_bound minCount_isMaximal).mp
      (h minCount minCount_isMaximal)
  · intro h f hf
    exact (maximal_superlog_iff_card_power_bound hf).mpr h

/-- Failure needs one fixed exponent and arbitrarily large actual finite sets. -/
lemma not_cardPowerGrowth_iff :
    ¬ CardPowerGrowth ↔ ∃ k : ℕ, ∀ N : ℕ, ∃ A : Finset ℕ,
      N ≤ A.card ∧ 2 ^ pairCount A < A.card ^ k := by
  classical
  unfold CardPowerGrowth
  push Not
  rfl

/-- After doubling the exponent, failure gives unbounded normalized extremal
powers. This strengthening is what permits strict record extraction. -/
lemma failure_unbounded_extremal_power (h : ¬ CardPowerGrowth) :
    ∃ k : ℕ, 0 < k ∧ ∀ B : ℕ, ∃ r : ℕ, B * 2 ^ r < maxCard r ^ k := by
  obtain ⟨k, hk⟩ := not_cardPowerGrowth_iff.mp h
  have hkpos : 0 < k := by
    obtain ⟨A, _, hA⟩ := hk 0
    by_contra hzero
    have hkzero : k = 0 := by omega
    simp only [hkzero, pow_zero] at hA
    have := Nat.one_le_pow (pairCount A) 2 (by decide)
    omega
  refine ⟨k * 2, by omega, ?_⟩
  intro B
  obtain ⟨A, hsize, hpow⟩ := hk (B + 1)
  refine ⟨pairCount A, ?_⟩
  have hB : B < A.card ^ k :=
    lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) A.card)
  have hprod : B * 2 ^ pairCount A < (A.card ^ k) * (A.card ^ k) := by
    nlinarith [pow_pos (by decide : 0 < 2) (pairCount A)]
  calc
    B * 2 ^ pairCount A < (A.card ^ k) * (A.card ^ k) := hprod
    _ = A.card ^ (k * 2) := by rw [pow_mul, pow_two]
    _ ≤ maxCard (pairCount A) ^ (k * 2) :=
      Nat.pow_le_pow_left (card_le_maxCard A) _

/-- A strict record after any prescribed index, using an integer common
 denominator rather than a quotient. -/
lemma exists_power_record {F : ℕ → ℕ} (hF : Monotone F) {k : ℕ}
    (hu : ∀ B : ℕ, ∃ r : ℕ, B * 2 ^ r < F r ^ k) (R : ℕ) :
    ∃ r : ℕ, R < r ∧ ∀ q : ℕ, q ≤ r →
      F q ^ k * 2 ^ (r - q) ≤ F r ^ k := by
  classical
  obtain ⟨s, hs⟩ := hu (F R ^ k)
  obtain ⟨r, hr, hmax⟩ := (Finset.range (s + 1)).exists_max_image
    (fun q => F q ^ k * 2 ^ (s - q)) ⟨0, by simp⟩
  have hrs : r ≤ s := by
    have := Finset.mem_range.mp hr
    omega
  have hsm := hmax s (by simp)
  simp only [Nat.sub_self, pow_zero, mul_one] at hsm
  have hRr : R < r := by
    by_contra hnot
    have hrR : r ≤ R := by omega
    have hfr : F r ^ k ≤ F R ^ k := Nat.pow_le_pow_left (hF hrR) k
    have hp : 2 ^ (s - r) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (Nat.sub_le s r)
    have hbound := Nat.mul_le_mul hfr hp
    omega
  refine ⟨r, hRr, ?_⟩
  intro q hqr
  have hqs : q ≤ s := hqr.trans hrs
  have hm := hmax q (by simp only [Finset.mem_range]; omega)
  have he : s - q = (r - q) + (s - r) := by omega
  rw [he, pow_add, ← mul_assoc] at hm
  exact Nat.le_of_mul_le_mul_right hm (pow_pos (by decide : 0 < 2) _)

/-- At a power record, every smaller prime budget has a strictly smaller
extremal cardinality. -/
lemma power_record_strict {r k : ℕ}
    (hr : ∀ q : ℕ, q ≤ r → maxCard q ^ k * 2 ^ (r - q) ≤ maxCard r ^ k)
    {q : ℕ} (hqr : q < r) : maxCard q < maxCard r := by
  by_contra hnot
  have hle : maxCard r ≤ maxCard q := by omega
  have hpow := Nat.pow_le_pow_left hle k
  have hb := hr q hqr.le
  have hp : 2 ≤ 2 ^ (r - q) := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (r - q) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < maxCard q ^ k := pow_pos (maxCard_pos q) k
  nlinarith

/-- A global maximum with a quantitative loss at every smaller prime budget. -/
def IsPowerCritical (k r : ℕ) (A : Finset ℕ) : Prop :=
  A.card = maxCard r ∧ pairCount A = r ∧
    ∀ q : ℕ, q ≤ r → ∀ B : Finset ℕ, pairCount B ≤ q →
      B.card ^ k * 2 ^ (r - q) ≤ A.card ^ k

/-- Failure of the conjecture forces arbitrarily large, globally maximal,
all-budget-critical actual sets. -/
theorem failure_has_power_critical (h : ¬ CardPowerGrowth) :
    ∃ k : ℕ, 0 < k ∧ ∀ R : ℕ, ∃ r : ℕ, ∃ A : Finset ℕ,
      R < r ∧ IsPowerCritical k r A := by
  obtain ⟨k, hk, hu⟩ := failure_unbounded_extremal_power h
  refine ⟨k, hk, ?_⟩
  intro R
  obtain ⟨r, hR, hrecord⟩ := exists_power_record maxCard_monotone hu R
  obtain ⟨A, hcard, hcount⟩ := maxCard_attained r
  have heq : pairCount A = r := by
    by_contra hne
    have hlt := power_record_strict hrecord (show pairCount A < r by omega)
    have hb := card_le_maxCard A
    omega
  refine ⟨r, A, hR, hcard, heq, ?_⟩
  intro q hqr B hB
  have hsize : B.card ≤ maxCard q := le_maxCard ⟨B, rfl, hB⟩
  calc
    B.card ^ k * 2 ^ (r - q) ≤ maxCard q ^ k * 2 ^ (r - q) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize k)
    _ ≤ maxCard r ^ k := hrecord q hqr
    _ = A.card ^ k := by rw [hcard]

/-- The inverse extremal function is unbounded, without any asymptotic
number-theoretic input. -/
lemma maxCard_tendsto : Tendsto maxCard atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (pairCount (Finset.range N))] with r hr
  exact le_maxCard ⟨Finset.range N, Finset.card_range N, hr⟩

/-- The critical-set reduction is an equivalence, not a strengthening assumed
without justification. The exponent is fixed for the whole unbounded family. -/
theorem failure_iff_power_critical :
    ¬ CardPowerGrowth ↔
      ∃ k : ℕ, 0 < k ∧ ∀ R : ℕ, ∃ r : ℕ, ∃ A : Finset ℕ,
        R < r ∧ IsPowerCritical k r A := by
  constructor
  · exact failure_has_power_critical
  · rintro ⟨k, _, h⟩
    apply not_cardPowerGrowth_iff.mpr
    refine ⟨k + 1, ?_⟩
    intro N
    let M := max N 2
    obtain ⟨r, A, hr, hcard, hcount, hcritical⟩ := h (pairCount (Finset.range M))
    have hM : M ≤ maxCard r :=
      le_maxCard ⟨Finset.range M, Finset.card_range M, hr.le⟩
    have hN : N ≤ A.card := by omega
    have htwo : 2 ≤ A.card := by omega
    have hb := hcritical 0 (Nat.zero_le r) {0} (by simp [pairCount, pairProd])
    simp only [Finset.card_singleton, one_pow, Nat.sub_zero, one_mul] at hb
    refine ⟨A, hN, ?_⟩
    rw [hcount, pow_succ]
    have hpos : 0 < A.card ^ k := pow_pos (by omega) k
    nlinarith

end Bounds126
