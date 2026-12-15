import Submission.AgentAK_LimPrimes
import Submission.AgentAK_RealLog
import Submission.AgentP_Bounds

/-!
# Concrete marked real-logarithm stages

The same real slope is used at every stage.  The digits are ordered from
most to least significant before being packed with stage markers.  These
results construct and count the raw finite stages unconditionally, but do
not yet bound mixed-stage collisions.
-/

open Filter
open AgentAK

namespace AgentAKLim

noncomputable section

/-- Successive precisions determine the source-block bit widths. -/
def realWidth (i : ℕ) : ℕ := precisionExponent (i+1) - precisionExponent i

def realRadix (i : ℕ) : ℕ := 2^(realWidth i)

def realPrecision (i : ℕ) : ℕ := 2^(precisionExponent i)

lemma realWidth_precision (i : ℕ) : AgentP.precision realWidth i = precisionExponent i := by
  induction i with
  | zero => simp [AgentP.precision, precisionExponent_zero]
  | succ i ih =>
    rw [AgentP.precision, Finset.sum_range_succ]
    change AgentP.precision realWidth i + realWidth i = precisionExponent (i+1)
    rw [ih]
    unfold realWidth
    have h := (precisionExponent_strictMono (show i < i+1 by omega)).le
    omega

theorem realRadix_product (i : ℕ) :
    AgentP.sourceWeight realRadix i = realPrecision i := by
  change AgentP.sourceWeight (fun t => 2^realWidth t) i = 2^(precisionExponent i)
  rw [AgentP.prime_block_weight, realWidth_precision]

/-- Reversed source radices permit the coarse fractional-log blocks to be
packed at the lower marked positions. -/
def reversedRealRadix (i t : ℕ) : ℕ := realRadix (i-1-t)

theorem reversedRealRadix_product (i : ℕ) :
    AgentP.sourceWeight (reversedRealRadix i) i = realPrecision i := by
  calc
    AgentP.sourceWeight (reversedRealRadix i) i = AgentP.sourceWeight realRadix i := by
      unfold AgentP.sourceWeight reversedRealRadix
      exact Finset.prod_range_reflect realRadix i
    _ = realPrecision i := realRadix_product i

/-- The digit extracted at marked position `t` is the corresponding
coarse-to-fine digit of one common rounded real logarithm. -/
noncomputable def realLogDigit (α : ℝ) (i p t : ℕ) : ℕ :=
  if t < i then
    AgentP.sourceDigit (reversedRealRadix i)
      (circularLogPrefix (realPrecision i) α p) (i-1-t)
  else 0

theorem realLogDigit_lt (α : ℝ) (i p t : ℕ) : realLogDigit α i p t < realRadix t := by
  have hpos : 0 < realRadix t := by unfold realRadix; positivity
  by_cases ht : t < i
  · have hrev : i-1-(i-1-t) = t := by omega
    unfold realLogDigit
    rw [if_pos ht]
    unfold AgentP.sourceDigit reversedRealRadix
    rw [hrev]
    exact Nat.mod_lt _ hpos
  · simp only [realLogDigit, if_neg ht]
    exact hpos

/-- Weights reconstruct the original rounded log prefix from its reversed
mixed-radix block digits. -/
def realLogWeight (i t : ℕ) : ℕ :=
  AgentP.sourceWeight (reversedRealRadix i) (i-1-t)

theorem realLogDigit_reconstruct (α : ℝ) (i p : ℕ) :
    (∑ t ∈ Finset.range i, realLogWeight i t * realLogDigit α i p t) =
      circularLogPrefix (realPrecision i) α p := by
  let B := reversedRealRadix i
  let x := circularLogPrefix (realPrecision i) α p
  have heq : (∑ t ∈ Finset.range i, realLogWeight i t * realLogDigit α i p t) =
      ∑ t ∈ Finset.range i, AgentP.sourceWeight B t * AgentP.sourceDigit B x t := by
    rw [← Finset.sum_range_reflect
      (fun t => AgentP.sourceWeight B t * AgentP.sourceDigit B x t) i]
    apply Finset.sum_congr rfl
    intro t ht
    have hlt := Finset.mem_range.mp ht
    simp only [realLogWeight, realLogDigit, if_pos hlt, B, x]
  rw [heq, AgentP.sourceDigit_reconstruct, reversedRealRadix_product]
  apply Nat.mod_eq_of_lt
  exact circularLogPrefix_lt _ _ _ (by unfold realPrecision; positivity)

/-- The first three trivial stages are discarded so that the product
separation precision holds uniformly at all remaining stages. -/
def realLogLabels (i : ℕ) : Finset ℕ :=
  if 3 ≤ i then primeBand i else ∅

/-- The actual marked finite stage. -/
noncomputable def realLogStages (α : ℝ) : ℕ → Finset ℕ :=
  AgentP.markedStage realRadix (realLogDigit α) realLogLabels

/-- Equal raw two-sums identify the multiset of stage indices.  This holds
for every real slope, with no prime-distribution assumption. -/
theorem realLogStages_categories (α : ℝ) : StageCategories (realLogStages α) := by
  apply AgentP.markedStage_categories
  · intro t
    unfold realRadix
    positivity
  · intro i x hx t
    exact realLogDigit_lt α i x t

/-- The bottom of the prime band is exactly one sixty-fourth of its top. -/
theorem primeTop_eq_64_bottom (i : ℕ) (hi : 2 ≤ i) :
    primeTop i = 64 * primeBottom i := by
  have he : 6 ≤ primeExponent i := by
    have hh := Nat.pow_le_pow_left hi 4
    norm_num at hh
    unfold primeExponent
    omega
  rw [primeTop_eq_pow, primeBottom_eq_pow]
  have hh : primeExponent i - 6 + 6 = primeExponent i := Nat.sub_add_cancel he
  conv_lhs => rw [← hh, pow_add]
  norm_num [Nat.mul_comm]

/-- The variable precision resolves unequal same-stage prime products. -/
theorem realPrecision_large (i : ℕ) (hi : 3 ≤ i) :
    128 * (primeTop i)^2 ≤ realPrecision i := by
  rw [primeTop_eq_pow]
  unfold realPrecision
  change 2^7 * (2^(primeExponent i))^2 ≤ 2^(precisionExponent i)
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have hb := precisionExponent_ge_twice i
  have hc : 7 ≤ 10*i^3 := by
    have hh := Nat.pow_le_pow_left hi 3
    norm_num at hh
    omega
  omega

theorem realLogLabels_spec (i p : ℕ) (hp : p ∈ realLogLabels i) :
    3 ≤ i ∧ p.Prime ∧ p ≤ primeTop i ∧ primeTop i ≤ 64*p := by
  by_cases hi : 3 ≤ i
  · simp only [realLogLabels, if_pos hi] at hp
    have hband := (mem_primeBand i p).1 hp
    have heq := primeTop_eq_64_bottom i (by omega)
    refine ⟨hi, hband.1, hband.2.2, ?_⟩
    rw [heq]
    exact Nat.mul_le_mul_left 64 (le_of_lt hband.2.1)
  · simp only [realLogLabels, if_neg hi, Finset.notMem_empty] at hp

/-- No two distinct prime labels have the same marked code in one stage. -/
theorem realLogStage_code_injOn (α : ℝ) (i : ℕ)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32) :
    Set.InjOn (fun p => AgentP.markedCode realRadix (realLogDigit α i p) i)
      (realLogLabels i : Set ℕ) := by
  intro p hp q hq heq
  change AgentP.markedCode realRadix (realLogDigit α i p) i =
    AgentP.markedCode realRadix (realLogDigit α i q) i at heq
  have hpinfo := realLogLabels_spec i p hp
  have hqinfo := realLogLabels_spec i q hq
  have hB : ∀ t, 0 < realRadix t := by intro t; unfold realRadix; positivity
  have hD (x : ℕ) : ∀ t, realLogDigit α i x t < realRadix t := realLogDigit_lt α i x
  have hsum : AgentP.markedCode realRadix (realLogDigit α i p) i +
      AgentP.markedCode realRadix (realLogDigit α i p) i =
      AgentP.markedCode realRadix (realLogDigit α i q) i +
      AgentP.markedCode realRadix (realLogDigit α i q) i := by rw [heq]
  have hweighted := AgentP.markedCode_same_stage_weighted_sum
    realRadix (realLogDigit α i p) (realLogDigit α i q)
    (realLogDigit α i p) (realLogDigit α i q) (realLogWeight i) i
    hB (hD p) (hD q) (hD p) (hD q) hsum
  simp only [realLogDigit_reconstruct] at hweighted
  have hprefix : circularLogPrefix (realPrecision i) α p =
      circularLogPrefix (realPrecision i) α q := by omega
  have hs : ∀ x ∈ realLogLabels i, x.Prime ∧ x ≤ primeTop i ∧ primeTop i ≤ 64*x := by
    intro x hx
    exact (realLogLabels_spec i x hx).2
  exact circular_prefix_injOn (primeTop i) (realPrecision i) α (realLogLabels i)
    hs halow haup (realPrecision_large i hpinfo.1) hp hq hprefix

/-- Every raw stage is Sidon. It is a finite claim; mixed-stage collisions
remain possible. -/
theorem realLogStage_sidon (α : ℝ) (i : ℕ)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32) :
    IsSidon (realLogStages α i : Set ℕ) := by
  intro a ha b hb c hc d hd heq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  have hpinfo := realLogLabels_spec i p hp
  have hB : ∀ t, 0 < realRadix t := by intro t; unfold realRadix; positivity
  have hD (x : ℕ) : ∀ t, realLogDigit α i x t < realRadix t := realLogDigit_lt α i x
  have hweighted := AgentP.markedCode_same_stage_weighted_sum
    realRadix (realLogDigit α i p) (realLogDigit α i q)
    (realLogDigit α i r) (realLogDigit α i s) (realLogWeight i) i
    hB (hD p) (hD q) (hD r) (hD s) heq
  simp only [realLogDigit_reconstruct] at hweighted
  have hS : ∀ x ∈ realLogLabels i, x.Prime ∧ x ≤ primeTop i ∧ primeTop i ≤ 64*x := by
    intro x hx
    exact (realLogLabels_spec i x hx).2
  let f := circularLogPrefix (realPrecision i) α
  have hp' : f p ∈ (realLogLabels i).image f := Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have hq' : f q ∈ (realLogLabels i).image f := Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hr' : f r ∈ (realLogLabels i).image f := Finset.mem_image.mpr ⟨r,hr,rfl⟩
  have hs' : f s ∈ (realLogLabels i).image f := Finset.mem_image.mpr ⟨s,hs,rfl⟩
  have hsid := circular_prefix_prime_sidon (primeTop i) (realPrecision i) α
    (realLogLabels i) hS halow haup (realPrecision_large i hpinfo.1)
  have hinj := circular_prefix_injOn (primeTop i) (realPrecision i) α
    (realLogLabels i) hS halow haup (realPrecision_large i hpinfo.1)
  rcases hsid (f p) hp' (f q) hq' (f r) hr' (f s) hs' hweighted with h | h
  · have hpq := hinj hp hq h.1
    have hrs := hinj hr hs h.2
    subst q
    subst s
    exact Or.inl ⟨rfl,rfl⟩
  · have hps := hinj hp hs h.1
    have hrq := hinj hr hq h.2
    subst s
    subst q
    exact Or.inr ⟨rfl,rfl⟩

/-- Exactly one marked code per prime label, not just a lower bound. -/
theorem realLogStage_card (α : ℝ) (i : ℕ)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32) :
    (realLogStages α i).card = (realLogLabels i).card := by
  exact Finset.card_image_of_injOn (realLogStage_code_injOn α i halow haup)

/-- Every code is positive and lies below the guarded quadratic endpoint. -/
theorem realLogStage_bound (α : ℝ) (i x : ℕ) (hx : x ∈ realLogStages α i) :
    1 ≤ x ∧ x ≤ limCutoff i := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  have hi : 0 < i := by have := (realLogLabels_spec i p hp).1; omega
  have hB : ∀ t, 0 < realRadix t := by intro t; unfold realRadix; positivity
  have hd : ∀ t, realLogDigit α i p t < realRadix t := realLogDigit_lt α i p
  have hb := AgentP.markedCode_pos_and_lt realRadix (realLogDigit α i p) i hi hB hd
  have hprod : (∏ t ∈ Finset.range i, 4 * realRadix t) = limCutoff i := by
    change (∏ t ∈ Finset.range i, 4 * 2 ^ realWidth t) = 2^(precisionExponent i+2*i)
    rw [AgentP.prime_marked_radix, realWidth_precision]
    have h4 : 4^i = 2^(2*i) := by
      rw [pow_mul]
      norm_num
    rw [h4, ← pow_add]
    congr 1
    omega
  rw [hprod] at hb
  exact ⟨hb.1, le_of_lt hb.2⟩

/-- Chebyshev supplies the raw stage population uniformly over every slope
in the indicated interval. -/
theorem realLogStage_population : ∀ᶠ i : ℕ in atTop,
    ∀ α : ℝ, (1 : ℝ)/64 ≤ α → α ≤ (1 : ℝ)/32 →
      limPopulation i ≤ (realLogStages α i).card := by
  filter_upwards [primeBand_population, eventually_ge_atTop (3 : ℕ)] with i hpop hi
  intro α ha hb
  rw [realLogStage_card α i ha hb]
  simpa only [realLogLabels, if_pos hi] using hpop

#print axioms realWidth_precision
#print axioms reversedRealRadix_product
#print axioms realLogDigit_reconstruct
#print axioms realLogStages_categories
#print axioms realPrecision_large
#print axioms realLogStage_code_injOn
#print axioms realLogStage_sidon
#print axioms realLogStage_card
#print axioms realLogStage_bound
#print axioms realLogStage_population

end

end AgentAKLim
