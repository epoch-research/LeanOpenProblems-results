import Submission.PositiveGap.Primes

/-!
# A positive supply of medium consecutive-prime gaps

The small-gap pair sieve and telescoping leave a positive proportion of gaps
in a fixed nonzero logarithmic band on every sufficiently large dyadic block.
-/

open Filter Real Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000

namespace PositiveGap.Medium

open PositiveGap.Sieve PositiveGap.Counting PositiveGap.Primes GPY.Bridge

noncomputable def shortIndices (X H : ℕ) : Finset ℕ := by
  classical
  exact (candidates X H).filter fun i => 2 * primeGap i ≤ H

noncomputable def longIndices (X H : ℕ) : Finset ℕ := by
  classical
  exact (candidates X H).filter fun i => 2 * Real.log (X : ℝ) < (primeGap i : ℝ)

noncomputable def mediumIndices (X H : ℕ) : Finset ℕ := by
  classical
  exact (candidates X H).filter fun i => H < 2 * primeGap i ∧
    (primeGap i : ℝ) ≤ 2 * Real.log (X : ℝ)

/-- A short consecutive gap gives a short (not necessarily constrained to
be consecutive) prime pair, and the map is injective. -/
theorem shortIndices_card_le_closePairs (X H : ℕ) :
    (shortIndices X H).card ≤ (closePairs X H).card := by
  classical
  let f : ℕ → ℕ × ℕ := fun i => (Nat.nth Nat.Prime i, Nat.nth Nat.Prime (i + 1))
  have hmap : Set.MapsTo f (shortIndices X H) (closePairs X H) := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hb := candidates_bounds hi'.1
    have hinc : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
    have hgap : Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i = primeGap i := rfl
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_Ioc.mpr
        dsimp [f]
        omega
      · apply Finset.mem_Ioc.mpr
        dsimp [f]
        have hp := (Nat.prime_nth_prime (i + 1)).pos
        omega
    · dsimp [f]
      exact ⟨Nat.prime_nth_prime i, Nat.prime_nth_prime (i + 1), hinc, by simpa [hgap] using hi'.2⟩
  have hinj : Set.InjOn f (shortIndices X H) := by
    intro i hi j hj heq
    have hp := congrArg Prod.fst heq
    exact (Nat.nth_injective Nat.infinite_setOfPred_prime) hp
  exact Finset.card_le_card_of_injOn f hmap hinj

/-- Long gaps cannot be too numerous: their lengths add to at most `X`. -/
theorem longIndices_bound (X H : ℕ) (hX : 2 ≤ X)
    (hne : (candidates X H).Nonempty) :
    ((longIndices X H).card : ℝ) ≤ (X : ℝ) / (2 * Real.log (X : ℝ)) := by
  classical
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hsub : longIndices X H ⊆ candidates X H := Finset.filter_subset _ _
  have hlow : ((longIndices X H).card : ℝ) * (2 * Real.log (X : ℝ)) ≤
      ∑ i ∈ longIndices X H, (primeGap i : ℝ) := by
    calc
      _ = ∑ _i ∈ longIndices X H, 2 * Real.log (X : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_of_lt (Finset.mem_filter.mp hi).2
  have hupper : (∑ i ∈ longIndices X H, (primeGap i : ℝ)) ≤ (X : ℝ) := by
    calc
      _ ≤ ∑ i ∈ candidates X H, (primeGap i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i hi hn; positivity)
      _ ≤ _ := sum_candidate_gaps_le X H (by omega) hne
  exact (le_div_iff₀ (by positivity)).2 (hlow.trans hupper)

/-- Every candidate is short, long, or medium.  The inequality does not
assume these three classes are disjoint. -/
theorem candidates_card_le_three_classes (X H : ℕ) :
    (candidates X H).card ≤
      (shortIndices X H).card + (longIndices X H).card + (mediumIndices X H).card := by
  classical
  let U := shortIndices X H ∪ longIndices X H ∪ mediumIndices X H
  have hsub : candidates X H ⊆ U := by
    intro i hi
    by_cases hs : 2 * primeGap i ≤ H
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hs⟩))
    · by_cases hl : 2 * Real.log (X : ℝ) < (primeGap i : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hl⟩))
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        exact ⟨hi, by omega, le_of_not_gt hl⟩
  calc
    _ ≤ U.card := Finset.card_le_card hsub
    _ ≤ (shortIndices X H ∪ longIndices X H).card + (mediumIndices X H).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- One fixed positive window size.  It depends only on the unconditional
sieve-mass constant, not on `X`. -/
noncomputable def eta : ℝ := 1 / (8192 * massBound)

theorem eta_pos : 0 < eta := by
  unfold eta
  positivity [massBound_pos]

theorem sieve_factor_eta : (1024 * massBound) * eta = (1 / 8 : ℝ) := by
  unfold eta
  have hK : massBound ≠ 0 := ne_of_gt massBound_pos
  field_simp
  <;> norm_num

/-- Every sufficiently large dyadic interval contains at least a fixed
positive multiple of `X/log X` medium consecutive-prime gaps. -/
theorem eventually_many_medium :
    ∀ᶠ X : ℕ in atTop,
      (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((mediumIndices X (window eta X)).card : ℝ) := by
  have hpair := eventually_closePairs_le eta eta_pos
  have hcand := eventually_many_candidates eta eta_pos
  filter_upwards [hpair, hcand, eventually_ge_atTop 2] with X hpair hcand hX
  let H := window eta X
  let L := Real.log (X : ℝ)
  let x : ℝ := X
  let Q : ℝ := (candidates X H).card
  let S : ℝ := (shortIndices X H).card
  let T : ℝ := (longIndices X H).card
  let M : ℝ := (mediumIndices X H).card
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hQ : (3 / 4 : ℝ) * x / L ≤ Q := hcand
  have hne : (candidates X H).Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < (Q : ℝ) := lt_of_lt_of_le (by positivity) hQ
    dsimp [Q] at hpos
    exact_mod_cast hpos
  have hS : S ≤ (1 / 8 : ℝ) * x / L := by
    have hcard : S ≤ ((closePairs X H).card : ℝ) := by
      dsimp [S]
      exact_mod_cast shortIndices_card_le_closePairs X H
    have hpair' : ((closePairs X H).card : ℝ) ≤ (1 / 8 : ℝ) * x / L := by
      change ((closePairs X H).card : ℝ) ≤ (1024 * massBound) * eta * x / L at hpair
      rw [sieve_factor_eta] at hpair
      exact hpair
    exact hcard.trans hpair'
  have hT : T ≤ (1 / 2 : ℝ) * x / L := by
    have ht := longIndices_bound X H hX hne
    change T ≤ x / (2 * L) at ht
    convert ht using 1 <;> ring
  have hpartition : Q ≤ S + T + M := by
    dsimp [Q, S, T, M]
    exact_mod_cast candidates_card_le_three_classes X H
  change (1 / 8 : ℝ) * x / L ≤ M
  simp only [mul_div_assoc] at hQ hS hT ⊢
  linarith

#print axioms shortIndices_card_le_closePairs
#print axioms longIndices_bound
#print axioms candidates_card_le_three_classes
#print axioms eventually_many_medium

end PositiveGap.Medium
