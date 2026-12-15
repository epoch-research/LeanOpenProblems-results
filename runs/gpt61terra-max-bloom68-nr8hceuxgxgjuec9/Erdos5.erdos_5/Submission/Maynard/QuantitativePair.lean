import Submission.Maynard.QuantitativeBridge
import Submission.Maynard.QuantitativeRemoval

/-!
# Finite pair pigeonhole and quantitative gap-hit injection

A translation with consecutive prime tuple entries is covered by one of
`k²` ordered coordinate pairs.  For a fixed pair, the map from its qualifying
translations to the corresponding prime-gap indices is injective.  Once the
uniform normalization bridge applies, this gives a lower bound for actual
normalized-gap neighborhood counts without losing multiplicity.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

namespace Maynard.QuantitativePair

open Maynard.QuantitativeBridge Maynard.QuantitativeRemoval Maynard.QuantitativeSupport

/-- Translations on one dyadic scale with a specified consecutive prime pair. -/
noncomputable def pairBases {k : ℕ} (X : ℕ) (a : Fin k → ℕ)
    (i j : Fin k) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X)).filter
    (fun n => ConsecutiveEndpoints X (a i) (a j) n)

/-- All consecutive-entry translations are covered by the ordered-pair
translation sets. -/
theorem consecutiveBases_card_le_pair_sum {k : ℕ} (X : ℕ) (a : Fin k → ℕ) :
    (consecutiveBases (Finset.Ioc X (2 * X)) a).card ≤
      ∑ ij : Fin k × Fin k, (pairBases X a ij.1 ij.2).card := by
  classical
  let U := (Finset.univ : Finset (Fin k × Fin k)).biUnion
    (fun ij => pairBases X a ij.1 ij.2)
  have hsub : consecutiveBases (Finset.Ioc X (2 * X)) a ⊆ U := by
    intro n hn
    have hn' : n ∈ Finset.Ioc X (2 * X) ∧ HasConsecutiveEntry a n := by
      simpa only [consecutiveBases, Finset.mem_filter] using hn
    obtain ⟨i, j, hij, hp, hq, hv⟩ := hn'.2
    have hbase := Finset.mem_Ioc.mp hn'.1
    have hep : ConsecutiveEndpoints X (a i) (a j) n :=
      ⟨hbase.1.le, hbase.2, hij, hp, hq, hv⟩
    have hpair : n ∈ pairBases X a i j := by
      simpa only [pairBases, Finset.mem_filter] using ⟨hn'.1, hep⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨(i, j), Finset.mem_univ _, hpair⟩
  calc
    _ ≤ U.card := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le

/-- One ordered coordinate pair carries at least a `1/k²` share of the
consecutive-entry translations. -/
theorem exists_pair_card_ge {k : ℕ} (hk : 0 < k) (X : ℕ) (a : Fin k → ℕ) :
    ∃ ij : Fin k × Fin k,
      (consecutiveBases (Finset.Ioc X (2 * X)) a).card ≤
        k ^ 2 * (pairBases X a ij.1 ij.2).card := by
  classical
  let D : Finset (Fin k × Fin k) := Finset.univ
  have hD : D.Nonempty := ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  obtain ⟨ij, hij, hmax⟩ := Finset.exists_max_image D
    (fun ij => (pairBases X a ij.1 ij.2).card) hD
  have hsum : (∑ ij ∈ D, (pairBases X a ij.1 ij.2).card) ≤
      k ^ 2 * (pairBases X a ij.1 ij.2).card := by
    calc
      _ ≤ ∑ _x ∈ D, (pairBases X a ij.1 ij.2).card :=
        Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = _ := by simp [D, pow_two]
  exact ⟨ij, (consecutiveBases_card_le_pair_sum X a).trans hsum⟩

/-- For a specified ordered pair, normalization closeness for every endpoint
and a shift-size bound give an injective map into gap-index neighborhood
hits up to `3X`. -/
theorem pairBases_card_le_neighborhoodHits {k : ℕ} (X : ℕ)
    (a : Fin k → ℕ) (i j : Fin k) (C ε : ℝ)
    (hsize : a i ≤ X)
    (hclose : ∀ n : ℕ, ConsecutiveEndpoints X (a i) (a j) n →
      |Erdos5.normalizedGap (Nat.count Nat.Prime (n + a i)) - C| < ε) :
    (pairBases X a i j).card ≤ (neighborhoodHits (3 * X) C ε).card := by
  classical
  let P := pairBases X a i j
  let f : ℕ → ℕ := fun n => Nat.count Nat.Prime (n + a i)
  have hf : Set.InjOn f P := by
    intro n hn m hm heq
    have hnP : n ∈ P := hn
    have hmP : m ∈ P := hm
    have hn' : ConsecutiveEndpoints X (a i) (a j) n := by
      have hmem : n ∈ Finset.Ioc X (2 * X) ∧ ConsecutiveEndpoints X (a i) (a j) n := by
        simpa only [P, pairBases, Finset.mem_filter] using hnP
      exact hmem.2
    have hm' : ConsecutiveEndpoints X (a i) (a j) m := by
      have hmem : m ∈ Finset.Ioc X (2 * X) ∧ ConsecutiveEndpoints X (a i) (a j) m := by
        simpa only [P, pairBases, Finset.mem_filter] using hmP
      exact hmem.2
    have hnthn := Nat.nth_count hn'.2.2.2.1
    have hnthm := Nat.nth_count hm'.2.2.2.1
    have heq' := congrArg (Nat.nth Nat.Prime) heq
    change Nat.nth Nat.Prime (Nat.count Nat.Prime (n + a i)) =
      Nat.nth Nat.Prime (Nat.count Nat.Prime (m + a i)) at heq'
    rw [hnthn, hnthm] at heq'
    omega
  have hsub : P.image f ⊆ neighborhoodHits (3 * X) C ε := by
    intro u hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    have hn' : n ∈ Finset.Ioc X (2 * X) ∧ ConsecutiveEndpoints X (a i) (a j) n := by
      simpa only [P, pairBases, Finset.mem_filter] using hn
    have hmle : f n ≤ 3 * X := by
      have hh := (Nat.count_le Nat.Prime : Nat.count Nat.Prime (n + a i) ≤ n + a i)
      have hnupper := (Finset.mem_Ioc.mp hn'.1).2
      dsimp [f]
      omega
    have hmem : f n ∈ Finset.Icc 0 (3 * X) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmle⟩
    have hnear : |Erdos5.normalizedGap (f n) - C| < ε := hclose n hn'.2
    simpa only [neighborhoodHits, Finset.mem_filter] using ⟨hmem, hnear⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hf] at hcard
  exact hcard

#print axioms consecutiveBases_card_le_pair_sum
#print axioms exists_pair_card_ge
#print axioms pairBases_card_le_neighborhoodHits

end Maynard.QuantitativePair
