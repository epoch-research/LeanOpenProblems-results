import FormalConjecturesUtil
import Mathlib.Data.Finset.SymmDiff

/-! Finite anti-concentration lemmas for superincreasing divisor factors. -/

open Finset
open scoped symmDiff

namespace Erdos975Spread

/-- The prime windows used in the analytic argument have a deterministic
superincreasing gap: each lower endpoint dominates all earlier upper
endpoints plus twice the target interval width. -/
theorem geometric_window_gap (u : ℝ) (hu : 0 < u) (j : ℕ) :
    2 * u + (∑ i ∈ range j, 64 * u * (64 : ℝ) ^ i) <
      4 * u * (64 : ℝ) ^ j := by
  have hgeom : (∑ i ∈ range j, (64 : ℝ) ^ i) = ((64 : ℝ) ^ j - 1) / 63 := by
    have h := geom_sum_eq (show (64 : ℝ) ≠ 1 by norm_num) j
    norm_num at h ⊢
    exact h
  have hsum : (∑ i ∈ range j, 64 * u * (64 : ℝ) ^ i) =
      64 * u * (((64 : ℝ) ^ j - 1) / 63) := by
    rw [← Finset.mul_sum, hgeom]
  rw [hsum]
  have hp : (1 : ℝ) ≤ (64 : ℝ) ^ j := by
    exact one_le_pow₀ (by norm_num)
  have hmul : 0 ≤ u * ((64 : ℝ) ^ j - 1) :=
    mul_nonneg (le_of_lt hu) (sub_nonneg.mpr hp)
  nlinarith


/-- If a weight dominates all smaller indices by more than `gap`, then
including it while excluding it from the other subset separates their sums. -/
theorem directional_gap (w : ℕ → ℝ) (gap : ℝ) (s t : Finset ℕ) (m : ℕ)
    (hw : ∀ i, 0 ≤ w i)
    (hlarge : gap + (∑ i ∈ range m, w i) < w m)
    (hm : m ∈ s \ t)
    (hbelow : ∀ i ∈ t \ s, i < m) :
    gap < (∑ i ∈ s, w i) - (∑ i ∈ t, w i) := by
  have hts : t \ s ⊆ range m := by
    intro i hi
    exact mem_range.mpr (hbelow i hi)
  have hsumle : (∑ i ∈ t \ s, w i) ≤ ∑ i ∈ range m, w i := by
    apply sum_le_sum_of_subset_of_nonneg hts
    intro i _ _
    exact hw i
  have hsumge : w m ≤ ∑ i ∈ s \ t, w i := by
    apply single_le_sum
    · intro i _
      exact hw i
    · exact hm
  have hst := sum_inter_add_sum_sdiff s t w
  have hts' := sum_inter_add_sum_sdiff t s w
  rw [inter_comm t s] at hts'
  linarith

/-- Distinct subsets of a superincreasing sequence have sums separated by
more than the chosen gap.  This holds uniformly over the interval's location. -/
theorem subset_sum_gap (w : ℕ → ℝ) (gap : ℝ) (K : ℕ) (s t : Finset ℕ)
    (hs : s ⊆ range K) (ht : t ⊆ range K)
    (hw : ∀ i, 0 ≤ w i)
    (hlarge : ∀ i < K, gap + (∑ j ∈ range i, w j) < w i)
    (hne : s ≠ t) :
    gap < |(∑ i ∈ s, w i) - (∑ i ∈ t, w i)| := by
  let D : Finset ℕ := s ∆ t
  have hD : D.Nonempty := Finset.symmDiff_nonempty.mpr hne
  let m := D.max' hD
  have hm : m ∈ D := D.max'_mem hD
  have hm' : m ∈ s \ t ∨ m ∈ t \ s := by
    simpa only [D, Finset.symmDiff_def, mem_union] using hm
  have hmx : ∀ i ∈ D, i ≤ m := by
    intro i hi
    exact D.le_max' i hi
  have hmK : m < K := by
    rcases hm' with hst | hts
    · exact mem_range.mp (hs (mem_sdiff.mp hst).1)
    · exact mem_range.mp (ht (mem_sdiff.mp hts).1)
  rcases hm' with hst | hts
  · have hbelow : ∀ i ∈ t \ s, i < m := by
      intro i hi
      have hiD : i ∈ D := by simp only [D, Finset.symmDiff_def, mem_union]; exact Or.inr hi
      have hle := hmx i hiD
      have hne' : i ≠ m := by
        intro heq
        subst i
        have h1 := (mem_sdiff.mp hst).1
        have h2 := (mem_sdiff.mp hi).2
        exact h2 h1
      omega
    have h := directional_gap w gap s t m hw (hlarge m hmK) hst hbelow
    have habs : (∑ i ∈ s, w i) - (∑ i ∈ t, w i) ≤
        |(∑ i ∈ s, w i) - (∑ i ∈ t, w i)| := le_abs_self _
    linarith
  · have hbelow : ∀ i ∈ s \ t, i < m := by
      intro i hi
      have hiD : i ∈ D := by simp only [D, Finset.symmDiff_def, mem_union]; exact Or.inl hi
      have hle := hmx i hiD
      have hne' : i ≠ m := by
        intro heq
        subst i
        have h1 := (mem_sdiff.mp hts).1
        have h2 := (mem_sdiff.mp hi).2
        exact h2 h1
      omega
    have h := directional_gap w gap t s m hw (hlarge m hmK) hts hbelow
    have habs : (∑ i ∈ t, w i) - (∑ i ∈ s, w i) ≤
        |(∑ i ∈ s, w i) - (∑ i ∈ t, w i)| := by
      simpa only [neg_sub] using neg_le_abs ((∑ i ∈ s, w i) - (∑ i ∈ t, w i))
    linarith

/-- A short interval contains at most one subset sum, even after a translation. -/
theorem interval_subset_unique (w : ℕ → ℝ) (gap : ℝ) (K : ℕ)
    (s t : Finset ℕ) (hs : s ⊆ range K) (ht : t ⊆ range K)
    (hw : ∀ i, 0 ≤ w i)
    (hlarge : ∀ i < K, gap + (∑ j ∈ range i, w j) < w i)
    (offset lower upper : ℝ) (hwidth : upper - lower ≤ gap)
    (hslo : lower ≤ offset + ∑ i ∈ s, w i)
    (hshi : offset + (∑ i ∈ s, w i) ≤ upper)
    (htlo : lower ≤ offset + ∑ i ∈ t, w i)
    (hthi : offset + (∑ i ∈ t, w i) ≤ upper) : s = t := by
  by_contra hne
  have hgap := subset_sum_gap w gap K s t hs ht hw hlarge hne
  have hbound : |(∑ i ∈ s, w i) - (∑ i ∈ t, w i)| ≤ gap := by
    apply abs_sub_le_iff.mpr
    constructor <;> linarith
  linarith

/-- Candidate divisors represented as a base divisor and a subset of selected primes. -/
noncomputable def windowPairs {α : Type*} [DecidableEq α]
    (B : Finset α) (K : ℕ) (w : ℕ → ℝ) (offset : α → ℝ) (lower upper : ℝ) :
    Finset (α × Finset ℕ) := by
  classical
  exact (B ×ˢ (range K).powerset).filter (fun p ↦
    lower ≤ offset p.1 + ∑ i ∈ p.2, w i ∧
      offset p.1 + (∑ i ∈ p.2, w i) ≤ upper)

/-- At most one selected-prime subset contributes for each base divisor. -/
theorem window_pairs_card_le {α : Type*} [DecidableEq α]
    (B : Finset α) (K : ℕ) (w : ℕ → ℝ) (offset : α → ℝ)
    (gap lower upper : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hlarge : ∀ i < K, gap + (∑ j ∈ range i, w j) < w i)
    (hwidth : upper - lower ≤ gap) :
    (windowPairs B K w offset lower upper).card ≤ B.card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq heq
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    have hps := Finset.mem_powerset.mp (Finset.mem_product.mp hp'.1).2
    have hqs := Finset.mem_powerset.mp (Finset.mem_product.mp hq'.1).2
    have hs : p.2 = q.2 := by
      apply interval_subset_unique w gap K p.2 q.2 hps hqs hw hlarge (offset p.1) lower upper hwidth
      · exact hp'.2.1
      · exact hp'.2.2
      · simpa [heq] using hq'.2.1
      · simpa [heq] using hq'.2.2
    exact Prod.ext heq hs

/-- Equivalently, no more than a `2^(-K)` fraction of all represented pairs
can lie in a short interval. -/
theorem window_pairs_fraction {α : Type*} [DecidableEq α]
    (B : Finset α) (K : ℕ) (w : ℕ → ℝ) (offset : α → ℝ)
    (gap lower upper : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hlarge : ∀ i < K, gap + (∑ j ∈ range i, w j) < w i)
    (hwidth : upper - lower ≤ gap) :
    (windowPairs B K w offset lower upper).card * 2 ^ K ≤
      (B ×ˢ (range K).powerset).card := by
  have h := Nat.mul_le_mul_right (2 ^ K)
    (window_pairs_card_le B K w offset gap lower upper hw hlarge hwidth)
  simpa only [Finset.card_product, Finset.card_powerset, Finset.card_range] using h


#print axioms geometric_window_gap
#print axioms directional_gap
#print axioms subset_sum_gap
#print axioms interval_subset_unique
#print axioms window_pairs_card_le
#print axioms window_pairs_fraction

end Erdos975Spread
