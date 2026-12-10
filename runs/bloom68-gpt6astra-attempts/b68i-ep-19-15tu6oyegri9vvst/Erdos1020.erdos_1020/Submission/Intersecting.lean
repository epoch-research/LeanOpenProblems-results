import Submission.FiniteModel
import Submission.Constructions
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# The two-edge case of the Erdős matching conjecture

For positive uniformity, a family with no two disjoint edges is intersecting.
Converting its edges to finsets allows us to apply Mathlib's Erdős–Ko–Rado
theorem. Together with the explicit lower constructions, this determines
`ErdosMatching.maximum n r 2`, including the endpoint `n = 2 * r - 1`.

This file does not use `Submission.Spec` or assert the general matching conjecture.
-/

namespace ErdosMatching

/-- Positive uniformity also rules out a self-disjoint edge, as required by
`Set.Intersecting`, not just a pair of distinct disjoint edges. -/
theorem MatchingFree.intersecting_of_uniform {α : Type*} {F : Set (Set α)} {r : ℕ}
    (hM : MatchingFree F 2) (hU : Uniform F r) (hr : 0 < r) : F.Intersecting := by
  intro e he f hf hdis
  have hne : e ≠ f := by
    rintro rfl
    have hempty : e = ∅ := disjoint_self.mp hdis
    have hcard := hU e he
    rw [hempty, Set.ncard_empty] at hcard
    omega
  exact hM ⟨{e, f}, Set.pair_subset he hf, Set.ncard_pair hne,
    Set.pairwise_pair.mpr (fun _ => ⟨hdis, hdis.symm⟩)⟩

/-- Erdős–Ko–Rado for the set-of-sets finite model: a positive-uniformity family
with no matching of size two has at most the size of a star when `2 * r ≤ n`. -/
theorem Uniform.ncard_le_star_of_matchingFree_two {n r : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F r) (hM : MatchingFree F 2) (hr : 0 < r) (hn : 2 * r ≤ n) :
    F.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  let A : Finset (Finset (Fin n)) := F.toFinset.image (fun e => e.toFinset)
  have hI : F.Intersecting := hM.intersecting_of_uniform hU hr
  have hAI : (A : Set (Finset (Fin n))).Intersecting := by
    intro e he f hf hdis
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    exact hI (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
      (Set.disjoint_toFinset.mp hdis)
  have hAS : (A : Set (Finset (Fin n))).Sized r := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact (Set.ncard_eq_toFinset_card' a).symm.trans (hU a (Set.mem_toFinset.mp ha))
  have hcard : A.card = F.ncard := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ (fun e f h => Set.toFinset_inj.mp h)]
    exact (Set.ncard_eq_toFinset_card' F).symm
  rw [← hcard]
  exact Finset.erdos_ko_rado hAI hAS (by omega)

/-- The Erdős–Ko–Rado upper bound for the extremal count. -/
theorem maximum_two_le_star {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) :
    maximum n r 2 ≤ (n - 1).choose (r - 1) :=
  maximum_le fun _ hU hM => hU.ncard_le_star_of_matchingFree_two hM hr hn

/-- Pascal's identity identifies the one-vertex-cover count with the star count. -/
theorem two_cover_count_eq_star {n r : ℕ} (hr : 0 < r) (hn : 2 ≤ n) :
    n.choose r - (n - 2 + 1).choose r = (n - 1).choose (r - 1) := by
  have hpred : n - 2 + 1 = n - 1 := by omega
  rw [hpred]
  have hchoose : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
      (Nat.choose_succ_left (n - 1) r hr)
  rw [hchoose, Nat.add_sub_cancel]

/-- The cover construction gives the second candidate as a lower bound. -/
theorem maximum_two_ge_cover {n r : ℕ} (hn : 2 ≤ n) :
    n.choose r - (n - 2 + 1).choose r ≤ maximum n r 2 := by
  exact le_maximum ⟨Constructions.coverFamily n r 2,
    Constructions.coverFamily_uniform n r 2,
    Constructions.coverFamily_matchingFree (by decide) (by omega),
    Constructions.coverFamily_ncard (by decide) hn⟩

/-- Above the two-edge vertex threshold, a star is an extremal family.
This exact formula only needs `r > 0`, not `r ≥ 3`. -/
theorem maximum_two_eq_star {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) :
    maximum n r 2 = (n - 1).choose (r - 1) := by
  apply le_antisymm (maximum_two_le_star hr hn)
  rw [← two_cover_count_eq_star hr (show 2 ≤ n by omega)]
  exact maximum_two_ge_cover (by omega)

/-- At `n = 2 * r - 1`, all `r`-element sets form a matching-free family. -/
theorem maximum_two_endpoint {r : ℕ} (hr : 0 < r) :
    maximum (2 * r - 1) r 2 = (2 * r - 1).choose r := by
  apply maximum_eq_choose_of_lt_mul
  omega

/-- The Erdős matching formula for `k = 2`, throughout its conjectured range.
The two construction bounds give the lower inequality; the upper inequality is
the complete-family bound at the endpoint and Erdős–Ko–Rado above it. -/
theorem maximum_two {n r : ℕ} (hr : 3 ≤ r) (hn : 2 * r - 1 ≤ n) :
    maximum n r 2 =
      max ((2 * r - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
  apply le_antisymm
  · by_cases hlarge : 2 * r ≤ n
    · calc
        maximum n r 2 ≤ (n - 1).choose (r - 1) :=
          maximum_two_le_star (by omega) hlarge
        _ = n.choose r - (n - 2 + 1).choose r :=
          (two_cover_count_eq_star (by omega) (by omega)).symm
        _ ≤ max ((2 * r - 1).choose r) (n.choose r - (n - 2 + 1).choose r) :=
          le_max_right _ _
    · have heq : n = 2 * r - 1 := by omega
      calc
        maximum n r 2 = (2 * r - 1).choose r := by
          rw [heq]
          exact maximum_two_endpoint (by omega)
        _ ≤ max ((2 * r - 1).choose r) (n.choose r - (n - 2 + 1).choose r) :=
          le_max_left _ _
  · apply max_le
    · have hclique := le_maximum
        (Constructions.exists_clique_construction (n := n) (k := 2)
          hr (by decide) (by omega))
      simpa only [Nat.mul_comm] using hclique
    · exact le_maximum
        (Constructions.exists_cover_construction (n := n) (k := 2)
          hr (by decide) (by omega))

end ErdosMatching
