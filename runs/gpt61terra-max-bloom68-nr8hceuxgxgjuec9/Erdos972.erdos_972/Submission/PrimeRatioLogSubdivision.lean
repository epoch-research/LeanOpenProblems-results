import Submission.PrimeLogBridge

/-!
# Fixed-width logarithmic prime-mass bounds

The small-width bridge can be used for a fixed, possibly much larger width:
subdivide that width only *after* choosing the error tolerance.  All intervals
are closed, so boundary primes can be counted more than once, which only
strengthens the upper cover.
-/

open scoped BigOperators

noncomputable section

namespace Erdos972.PrimeRatioDensity

open Erdos972.BrunTitchmarsh Erdos972.PrimeEstimates

/-- The prime weight in a closed interval is subadditive under a split.
No hypothesis on the order of the three endpoints is needed. -/
theorem primeLogInterval_le_split (u v w : ℝ) (hv : 0 ≤ v) :
    primeLogInterval u w ≤ primeLogInterval u v + primeLogInterval v w := by
  classical
  let s : Finset ℕ := (Finset.Icc ⌈u⌉₊ ⌊w⌋₊).filter Nat.Prime
  let s₁ : Finset ℕ := (Finset.Icc ⌈u⌉₊ ⌊v⌋₊).filter Nat.Prime
  let s₂ : Finset ℕ := (Finset.Icc ⌈v⌉₊ ⌊w⌋₊).filter Nat.Prime
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (p : ℝ)
  have hsub : s ⊆ s₁ ∪ s₂ := by
    intro p hp
    have hp' : ⌈u⌉₊ ≤ p ∧ p ≤ ⌊w⌋₊ ∧ p.Prime := by
      simpa only [s, Finset.mem_filter, Finset.mem_Icc, and_assoc] using hp
    rcases le_total (p : ℝ) v with hpv | hvp
    · apply Finset.mem_union_left
      simp only [s₁, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp'.1, (Nat.le_floor_iff hv).2 hpv⟩, hp'.2.2⟩
    · apply Finset.mem_union_right
      simp only [s₂, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.ceil_le.2 hvp, hp'.2.1⟩, hp'.2.2⟩
  have hf (p : ℕ) : 0 ≤ f p :=
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hs : (∑ p ∈ s, f p) ≤ ∑ p ∈ s₁ ∪ s₂, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p)
  have hi : 0 ≤ ∑ p ∈ s₁ ∩ s₂, f p := Finset.sum_nonneg (fun p _ => hf p)
  have hu := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  change (∑ p ∈ s, f p) ≤ (∑ p ∈ s₁, f p) + ∑ p ∈ s₂, f p
  linarith

/-- A closed interval is covered, in weight, by a nonempty chain of adjacent
closed intervals. -/
theorem primeLogInterval_le_chain (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    primeLogInterval (x 0) (x (n + 1)) ≤
      ∑ i ∈ Finset.range (n + 1), primeLogInterval (x i) (x (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      primeLogInterval (x 0) (x (n + 1 + 1)) ≤
          primeLogInterval (x 0) (x (n + 1)) +
            primeLogInterval (x (n + 1)) (x (n + 1 + 1)) :=
        primeLogInterval_le_split _ _ _ (hx _)
      _ ≤ _ := by linarith [ih]

/-- The `(2 + ε)` log-bin upper bound for *any fixed* positive bin width.
Its threshold may depend on the width and on `ε`. -/
theorem exists_fixed_logBins_mass_upper_bound {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ n : ℕ,
      primeLogInterval (Real.exp (t + (n : ℝ) * h))
        (Real.exp (t + ((n + 1 : ℕ) : ℝ) * h)) ≤ (2 + ε) * h := by
  obtain ⟨η, hη, hsmall⟩ := exists_logBins_mass_upper_bound hε
  obtain ⟨k, hk⟩ := exists_nat_gt (h / η)
  have hkpos : 0 < (k : ℝ) := lt_trans (div_pos hh hη) hk
  have hkNat : 0 < k := by exact_mod_cast hkpos
  have hdiv : h / (k : ℝ) ≤ η := by
    have hmult : h < (k : ℝ) * η := (div_lt_iff₀ hη).1 hk
    exact ((div_lt_iff₀ hkpos).2 (by nlinarith)).le
  let d : ℝ := h / (k : ℝ)
  have hd : 0 < d := div_pos hh hkpos
  obtain ⟨T, hT⟩ := hsmall d hd hdiv
  refine ⟨T, ?_⟩
  intro t ht n
  let t' : ℝ := t + (n : ℝ) * h
  have ht' : T ≤ t' := by
    dsimp [t']
    have hn : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
    linarith
  let x : ℕ → ℝ := fun i => Real.exp (t' + (i : ℝ) * d)
  have hkdeq : (k : ℝ) * d = h := by
    dsimp [d]
    field_simp
  have hsum : primeLogInterval (x 0) (x k) ≤
      ∑ i ∈ Finset.range k, primeLogInterval (x i) (x (i + 1)) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkNat)
    exact primeLogInterval_le_chain x (fun i => (Real.exp_pos _).le) j
  have hbound : (∑ i ∈ Finset.range k, primeLogInterval (x i) (x (i + 1))) ≤
      (k : ℝ) * ((2 + ε) * d) := by
    calc
      (∑ i ∈ Finset.range k, primeLogInterval (x i) (x (i + 1))) ≤
          ∑ _i ∈ Finset.range k, (2 + ε) * d := by
        apply Finset.sum_le_sum
        intro i hi
        exact hT t' ht' i
      _ = _ := by simp [nsmul_eq_mul]
  have hfirst : x 0 = Real.exp (t + (n : ℝ) * h) := by simp [x, t']
  have hlast : x k = Real.exp (t + ((n + 1 : ℕ) : ℝ) * h) := by
    dsimp [x, t']
    congr 1
    push_cast
    rw [hkdeq]
    ring
  rw [hfirst, hlast] at hsum
  calc
    primeLogInterval (Real.exp (t + (n : ℝ) * h))
        (Real.exp (t + ((n + 1 : ℕ) : ℝ) * h)) ≤
        (k : ℝ) * ((2 + ε) * d) := hsum.trans hbound
    _ = (2 + ε) * h := by rw [← hkdeq]; ring

#print axioms primeLogInterval_le_chain
#print axioms exists_fixed_logBins_mass_upper_bound

end Erdos972.PrimeRatioDensity
