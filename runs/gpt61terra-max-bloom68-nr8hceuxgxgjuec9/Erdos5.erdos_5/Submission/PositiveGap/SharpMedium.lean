import Submission.PositiveGap.SharpSupply
import Submission.PositiveGap.Medium

/-!
# Positive proportions of medium gaps below any `B > 1`

The small-pair constant is uniform in the window size.  Combining it with the
sharp prime supply and telescoping gives medium gaps for every fixed upper
threshold greater than the mean gap.
-/

open Filter Real Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 10000000

namespace PositiveGap.SharpMedium

open PositiveGap.Sieve PositiveGap.Counting PositiveGap.Primes PositiveGap.Medium
open PositiveGap.SharpSupply GPY.Bridge

noncomputable def longIndicesB (B : ℝ) (X H : ℕ) : Finset ℕ := by
  classical
  exact (candidates X H).filter fun i => B * Real.log (X : ℝ) < (primeGap i : ℝ)

noncomputable def mediumIndicesB (B : ℝ) (X H : ℕ) : Finset ℕ := by
  classical
  exact (candidates X H).filter fun i => H < 2 * primeGap i ∧
    (primeGap i : ℝ) ≤ B * Real.log (X : ℝ)

theorem longIndicesB_bound (B : ℝ) (hB : 0 < B) (X H : ℕ) (hX : 2 ≤ X)
    (hne : (candidates X H).Nonempty) :
    ((longIndicesB B X H).card : ℝ) ≤ (X : ℝ) / (B * Real.log (X : ℝ)) := by
  classical
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hsub : longIndicesB B X H ⊆ candidates X H := Finset.filter_subset _ _
  have hlow : ((longIndicesB B X H).card : ℝ) * (B * Real.log (X : ℝ)) ≤
      ∑ i ∈ longIndicesB B X H, (primeGap i : ℝ) := by
    calc
      _ = ∑ _i ∈ longIndicesB B X H, B * Real.log (X : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_of_lt (Finset.mem_filter.mp hi).2
  have hupper : (∑ i ∈ longIndicesB B X H, (primeGap i : ℝ)) ≤ (X : ℝ) := by
    calc
      _ ≤ ∑ i ∈ candidates X H, (primeGap i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i hi hn; positivity)
      _ ≤ _ := sum_candidate_gaps_le X H (by omega) hne
  exact (le_div_iff₀ (mul_pos hB hL)).2 (hlow.trans hupper)

theorem candidates_card_le_B_classes (B : ℝ) (X H : ℕ) :
    (candidates X H).card ≤
      (shortIndices X H).card + (longIndicesB B X H).card + (mediumIndicesB B X H).card := by
  classical
  let U := shortIndices X H ∪ longIndicesB B X H ∪ mediumIndicesB B X H
  have hsub : candidates X H ⊆ U := by
    intro i hi
    by_cases hs : 2 * primeGap i ≤ H
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hs⟩))
    · by_cases hl : B * Real.log (X : ℝ) < (primeGap i : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hl⟩))
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        exact ⟨hi, by omega, le_of_not_gt hl⟩
  calc
    _ ≤ U.card := Finset.card_le_card hsub
    _ ≤ (shortIndices X H ∪ longIndicesB B X H).card + (mediumIndicesB B X H).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- Margin below the average-gap threshold. -/
noncomputable def rho (B : ℝ) : ℝ := 1 - 1 / B

lemma rho_pos (B : ℝ) (hB : 1 < B) : 0 < rho B := by
  unfold rho
  have hB0 : 0 < B := by linarith
  have h := (div_lt_one hB0).2 hB
  linarith

lemma rho_lt_one (B : ℝ) (hB : 1 < B) : rho B < 1 := by
  unfold rho
  have : 0 < 1 / B := by positivity
  linarith

/-- Window size chosen from the single uniform sieve constant. -/
noncomputable def etaB (B : ℝ) : ℝ := rho B / (8192 * massBound)

lemma etaB_pos (B : ℝ) (hB : 1 < B) : 0 < etaB B := by
  unfold etaB
  exact div_pos (rho_pos B hB) (by positivity [massBound_pos])

lemma sieve_factor_etaB (B : ℝ) : (1024 * massBound) * etaB B = rho B / 8 := by
  unfold etaB
  have hK : massBound ≠ 0 := ne_of_gt massBound_pos
  field_simp
  <;> ring

/-- For every fixed `B > 1`, a positive proportion of the consecutive gaps
in every sufficiently large dyadic interval lie in a fixed nonzero band
whose upper edge is `B log X`. -/
theorem eventually_many_mediumB (B : ℝ) (hB : 1 < B) :
    ∀ᶠ X : ℕ in atTop,
      (3 / 8 : ℝ) * rho B * (X : ℝ) / Real.log (X : ℝ) ≤
        ((mediumIndicesB B X (window (etaB B) X)).card : ℝ) := by
  let r := rho B
  let e := etaB B
  let c : ℝ := 1 - r / 2
  have hr : 0 < r := rho_pos B hB
  have he : 0 < e := etaB_pos B hB
  have hc : c < 1 := by dsimp [c]; linarith
  have hpair := eventually_closePairs_le e he
  have hcand := eventually_candidates_ge e c he hc
  filter_upwards [hpair, hcand, eventually_ge_atTop 2] with X hpair hcand hX
  let H := window e X
  let L := Real.log (X : ℝ)
  let x : ℝ := X
  let Q : ℝ := (candidates X H).card
  let S : ℝ := (shortIndices X H).card
  let T : ℝ := (longIndicesB B X H).card
  let M : ℝ := (mediumIndicesB B X H).card
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hc0 : 0 < c := by
    dsimp [c, r]
    have h := rho_lt_one B hB
    linarith
  have hQ : c * x / L ≤ Q := hcand
  have hne : (candidates X H).Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
    dsimp [Q] at hpos
    exact_mod_cast hpos
  have hS : S ≤ (r / 8) * x / L := by
    have hcard : S ≤ ((closePairs X H).card : ℝ) := by
      dsimp [S]
      exact_mod_cast shortIndices_card_le_closePairs X H
    have hpair' : ((closePairs X H).card : ℝ) ≤ (r / 8) * x / L := by
      change ((closePairs X H).card : ℝ) ≤ (1024 * massBound) * etaB B * x / L at hpair
      rw [sieve_factor_etaB] at hpair
      exact hpair
    exact hcard.trans hpair'
  have hT : T ≤ (1 / B) * x / L := by
    have ht := longIndicesB_bound B (by linarith) X H hX hne
    change T ≤ x / (B * L) at ht
    convert ht using 1 <;> ring
  have hpartition : Q ≤ S + T + M := by
    dsimp [Q, S, T, M]
    exact_mod_cast candidates_card_le_B_classes B X H
  change (3 / 8 : ℝ) * r * x / L ≤ M
  simp only [mul_div_assoc] at hQ hS hT ⊢
  dsimp [c, r, rho] at hQ hS ⊢
  ring_nf at hQ hS hT ⊢
  linarith

#print axioms longIndicesB_bound
#print axioms candidates_card_le_B_classes
#print axioms eventually_many_mediumB
end PositiveGap.SharpMedium
