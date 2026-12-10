import Submission.TorusBits

/-! # A fair-table tail bound for a word with repeated keys

Each distinct key contributes one independent sign, weighted by its number of visits.
The finite powerset product formula and `cosh x ≤ exp (x²/2)` suffice: no probability
measure or auxiliary table-law module is needed.
-/

namespace Torus138

open Finset

noncomputable section

variable {I : Type*}

/-- The signed sum corresponding to a particular table on `S`. -/
private def signedSum (S r : Finset I) (a : I → ℝ) : ℝ := by
  classical exact (∑ i ∈ r, a i) - ∑ i ∈ S \ r, a i

private theorem signedSum_neg (S r : Finset I) (a : I → ℝ) :
    signedSum S r (fun i => -a i) = -signedSum S r a := by
  classical
  simp only [signedSum, sum_neg_distrib]
  ring

/-- Factorization of the Rademacher exponential moment, including repeated or zero weights. -/
private theorem fairMoment (S : Finset I) (a : I → ℝ) :
    (∑ r ∈ S.powerset, bitWeight (1/2) S r * Real.exp (signedSum S r a)) =
      ∏ i ∈ S, Real.cosh (a i) := by
  classical
  calc
    _ = ∑ r ∈ S.powerset, (∏ i ∈ r, (1/2 : ℝ) * Real.exp (a i)) *
        ∏ i ∈ S \ r, (1/2 : ℝ) * Real.exp (-(a i)) := by
      refine sum_congr rfl fun r hr => ?_
      rw [signedSum, sub_eq_add_neg, Real.exp_add, ← sum_neg_distrib]
      simp only [Real.exp_sum, prod_mul_distrib, prod_const, bitWeight,
        card_sdiff_of_subset (mem_powerset.mp hr)]
      rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num]
      ring
    _ = _ := by
      rw [← prod_add]
      refine prod_congr rfl fun i _ => ?_
      rw [Real.cosh_eq]
      ring

/-- Finite two-sided exponential Markov bound for any event contained in the tails. -/
private theorem fairTwoTails (S : Finset I) (a : I → ℝ) (c : ℝ) (P : Finset I → Prop)
    (hP : ∀ r ⊆ S, P r → c ≤ signedSum S r a ∨ c ≤ -signedSum S r a) :
    bitProb (1/2) S P ≤ 2 * Real.exp ((∑ i ∈ S, (a i)^2 / 2) - c) := by
  classical
  have h : bitProb (1/2) S P * Real.exp c ≤
      (∑ r ∈ S.powerset, bitWeight (1/2) S r * Real.exp (signedSum S r a)) +
      ∑ r ∈ S.powerset, bitWeight (1/2) S r * Real.exp (signedSum S r (fun i => -a i)) := by
    rw [bitProb, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    have hw : 0 ≤ bitWeight (1/2) S r := by unfold bitWeight; positivity
    rw [signedSum_neg]
    by_cases h : P r
    · rw [if_pos h]
      rcases hP r (mem_powerset.mp hr) h with hp | hn
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp) hw)
          (mul_nonneg hw (Real.exp_pos _).le)
      · exact le_add_of_nonneg_of_le (mul_nonneg hw (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hn) hw)
    · rw [if_neg h, zero_mul]
      exact add_nonneg (mul_nonneg hw (Real.exp_pos _).le) (mul_nonneg hw (Real.exp_pos _).le)
  have hprod : (∏ i ∈ S, Real.cosh (a i)) ≤ Real.exp (∑ i ∈ S, (a i)^2 / 2) := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun i _ => (Real.cosh_pos _).le) fun i _ => Real.cosh_le_exp_half_sq _
  simp only [fairMoment, Real.cosh_neg] at h
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  linarith only [h, hprod]

/-- Failure of balance forces a signed deviation of at least half the word length. -/
private theorem deviation_of_unbalanced {k : ℕ} (P : Fin k → Prop) (h : ¬ Balanced P) :
    (k : ℝ)/2 ≤ (visits P : ℝ) - visits (fun t => ¬ P t) ∨
      (k : ℝ)/2 ≤ -((visits P : ℝ) - visits (fun t => ¬ P t)) := by
  classical
  have ht : visits P + visits (fun t => ¬ P t) = k := by
    unfold visits
    convert! card_filter_add_card_filter_not (s := univ) P using 1 <;> try simp
    congr
  have ht' : (visits P : ℝ) + visits (fun t => ¬ P t) = k := by exact_mod_cast ht
  by_cases hp : k ≤ 4 * visits P
  · left
    have hn : 4 * visits (fun t => ¬ P t) < k := lt_of_not_ge fun hq => h ⟨hp, hq⟩
    have hn' : 4 * (visits (fun t => ¬ P t) : ℝ) < k := by exact_mod_cast hn
    linarith only [ht', hn']
  · right
    have hn : 4 * (visits P : ℝ) < k := by exact_mod_cast (lt_of_not_ge hp)
    linarith only [ht', hn]

/-- Word visits to a set are the sum of its key multiplicities over that set. -/
private theorem sum_keyVisits {k : ℕ} (w : Fin k → I) (r : Finset I) :
    ∑ i ∈ r, visits (fun t => w t = i) = visits (fun t => w t ∈ r) := by
  classical
  unfold visits
  convert! sum_card_fiberwise_eq_card_filter univ r w using 1
  congr

/-- Weighted fair-word Hoeffding bound, for an arbitrary positive real multiplicity cap. -/
theorem fairAux_unbalanced_le_real {k : ℕ} (w : Fin k → I) {W : ℝ} (hW : 0 < W)
    (hm : ∀ i ∈ wordKeys w, (visits (fun t => w t = i) : ℝ) ≤ W) :
    bitProb (1/2) (wordKeys w) (fun r => ¬ Balanced (fun t => w t ∈ r)) ≤
      2 * Real.exp (-(k : ℝ) / (8 * W)) := by
  classical
  let m (i : I) : ℝ := visits (fun t => w t = i)
  let u : ℝ := 1 / (2 * W)
  let a (i : I) : ℝ := u * m i
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have huW : u * W = 1/2 := by dsimp [u]; field_simp
  have hsum (r : Finset I) : ∑ i ∈ r, m i = (visits (fun t => w t ∈ r) : ℝ) := by
    dsimp only [m]
    exact_mod_cast sum_keyVisits w r
  have htotal : ∑ i ∈ wordKeys w, m i = (k : ℝ) := by simp [hsum, visits]
  have hsigned (r : Finset I) : signedSum (wordKeys w) r a =
      u * ((visits (fun t => w t ∈ r) : ℝ) - visits (fun t => w t ∉ r)) := by
    simp only [signedSum, a, ← mul_sum, hsum, mem_sdiff, mem_wordKeys_apply, true_and, mul_sub]
  have hsq : (∑ i ∈ wordKeys w, (a i)^2/2) ≤ u * (k : ℝ)/4 := by
    calc
      _ ≤ ∑ i ∈ wordKeys w, a i/4 := by
        refine sum_le_sum fun i hi => ?_
        have h0 : 0 ≤ a i := mul_nonneg hu (Nat.cast_nonneg _)
        have h1 : a i ≤ 1/2 := (mul_le_mul_of_nonneg_left (hm i hi) hu).trans_eq huW
        nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
      _ = _ := by
        dsimp only [a]
        rw [← sum_div, ← mul_sum, htotal]
  calc
    _ ≤ 2 * Real.exp ((∑ i ∈ wordKeys w, (a i)^2/2) - u * ((k : ℝ)/2)) := by
      apply fairTwoTails
      intro r _ hr
      rw [hsigned, ← mul_neg]
      exact (deviation_of_unbalanced _ hr).imp (fun h => mul_le_mul_of_nonneg_left h hu)
        (fun h => mul_le_mul_of_nonneg_left h hu)
    _ ≤ 2 * Real.exp (u * (k : ℝ)/4 - u * ((k : ℝ)/2)) := by gcongr
    _ = _ := by
      congr 2
      dsimp only [u]
      ring

/-- Fair-table imbalance bound with exponent `-k/(8W)` for a natural multiplicity cap. -/
theorem fairAux_unbalanced_le_eighth {k W : ℕ} (w : Fin k → I) (hW : 0 < W)
    (hm : ∀ i ∈ wordKeys w, visits (fun t => w t = i) ≤ W) :
    bitProb (1/2) (wordKeys w) (fun r => ¬ Balanced (fun t => w t ∈ r)) ≤
      2 * Real.exp (-(k : ℝ) / (8 * (W : ℝ))) := by
  apply fairAux_unbalanced_le_real w (by exact_mod_cast hW)
  intro i hi
  exact_mod_cast hm i hi

/-- The weaker denominator-32 form for callers using a more conservative fair rate. -/
theorem fairAux_unbalanced_le {k W : ℕ} (w : Fin k → I) (hW : 0 < W)
    (hm : ∀ i ∈ wordKeys w, visits (fun t => w t = i) ≤ W) :
    bitProb (1/2) (wordKeys w) (fun r => ¬ Balanced (fun t => w t ∈ r)) ≤
      2 * Real.exp (-(k : ℝ) / (32 * (W : ℝ))) := by
  refine (fairAux_unbalanced_le_eighth w hW hm).trans ?_
  have h : 0 < (W : ℝ) := by exact_mod_cast hW
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h.le]

end

end Torus138
