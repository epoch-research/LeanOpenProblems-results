import Submission.LowerRealization

/-!
# The classical sharp Erdős--Szekeres lower bound

For every `n ≥ 3` we construct `2^(n-2)` points in general position with no
convex `n`-gon. This is the known lower bound, not the open sharp upper bound.

The construction first builds Pascal-recursive cup/cap blocks of size
`choose (a+b) a`, with cup and cap bounds `a+1` and `b+1`. High-joining the
diagonal blocks `(0,m), (1,m-1), ..., (m,0)` gives `2^m` points with every
convex-independent subset of size at most `m+1`.

The entire proof is independent of `Submission.Spec` and of `erdos_107`.
-/

open EuclideanGeometry
open scoped BigOperators
namespace ESLower

/-- The classical binomial cups--caps blocks, with a sufficient convex bound. -/
theorem exists_cupcap_block (a b : ℕ) :
    ∃ S : Finset ℝ², S.card = Nat.choose (a + b) a ∧
      Profile S (a + 1) (b + 1) (a + b + 1) := by
  classical
  revert a b
  refine Nat.pincerRecursion ?_ ?_ ?_
  · intro a
    exact ⟨{0}, by simp, (profile_singleton 0).mono (by omega) (by omega) (by omega)⟩
  · intro b
    exact ⟨{0}, by simp, (profile_singleton 0).mono (by omega) (by omega) (by omega)⟩
  · intro a b hL hR
    obtain ⟨L, hLc, hL⟩ := hL
    obtain ⟨R, hRc, hR⟩ := hR
    obtain ⟨S, hSc, hS⟩ := exists_profile_join hL hR
    refine ⟨S, ?_, hS.mono (by omega) (by omega) (by omega)⟩
    rw [hSc, hLc, hRc,
      show a + 1 + b = a + (b + 1) by omega,
      show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega,
      Nat.choose_succ_succ]

/-- The prefix of the diagonal band through block `(k,m-k)`. -/
theorem exists_band_prefix (m k : ℕ) (hk : k ≤ m) :
    ∃ S : Finset ℝ², S.card = ∑ i ∈ Finset.range (k + 1), Nat.choose m i ∧
      Profile S (k + 1) (m + 1) (m + 1) := by
  classical
  induction k with
  | zero =>
    exact ⟨{0}, by simp, (profile_singleton 0).mono (by omega) (by omega) (by omega)⟩
  | succ k ih =>
    obtain ⟨L, hLc, hL⟩ := ih (by omega)
    obtain ⟨R, hRc, hR⟩ := exists_cupcap_block (k + 1) (m - (k + 1))
    have he : k + 1 + (m - (k + 1)) = m := by omega
    rw [he] at hRc hR
    obtain ⟨S, hSc, hS⟩ := exists_profile_join hL hR
    refine ⟨S, ?_, hS.mono (by omega) (by omega) (by omega)⟩
    rw [hSc, hLc, hRc]
    exact (Finset.sum_range_succ (fun i => Nat.choose m i) (k + 1)).symm

/-- The full diagonal band has power-of-two size and convex rank at most `m+1`. -/
theorem exists_power_profile (m : ℕ) :
    ∃ S : Finset ℝ², S.card = 2 ^ m ∧ Profile S (m + 1) (m + 1) (m + 1) := by
  obtain ⟨S, hSc, hS⟩ := exists_band_prefix m m le_rfl
  exact ⟨S, (Nat.sum_range_choose m) ▸ hSc, hS⟩

/-- A stronger form of the lower construction, bounding every convex subset. -/
theorem exists_bounded_convex_subsets (n : ℕ) (hn : 3 ≤ n) :
    ∃ S : Finset ℝ², S.card = 2 ^ (n - 2) ∧ NonTrilinear (S : Set ℝ²) ∧
      ∀ T : Finset ℝ², T ⊆ S → ConvexIndep (T : Set ℝ²) → T.card ≤ n - 1 := by
  obtain ⟨S, hSc, hS⟩ := exists_power_profile (n - 2)
  refine ⟨S, hSc, hS.nonTrilinear, ?_⟩
  intro T hT hC
  have hcard := hS.convex T hT hC
  omega

end ESLower

namespace Erdos107

/-- The known sharp lower bound: `2^(n-2)` points need not contain a convex `n`-gon. -/
theorem lower_bound_construction (n : ℕ) (hn : 3 ≤ n) :
    ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧ NonTrilinear (pts : Set ℝ²) ∧
      ¬ HasConvexNGon n (pts : Set ℝ²) := by
  obtain ⟨S, hSc, hS, hbound⟩ := ESLower.exists_bounded_convex_subsets n hn
  refine ⟨S, hSc, hS, ?_⟩
  rintro ⟨T, hTc, hT, hC⟩
  have hcard := hbound T (Finset.coe_subset.mp hT) hC
  omega

end Erdos107

