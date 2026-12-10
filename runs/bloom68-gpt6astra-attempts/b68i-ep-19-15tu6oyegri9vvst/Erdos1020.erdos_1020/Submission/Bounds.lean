import Submission.Intersecting
import Submission.PerfectBoundary

/-!
# Verified bounds for the finite Erdős matching problem

The two constructions establish the full conjectured lower bound. The upper
bound in the general intermediate range is not assumed in this file.
-/

namespace ErdosMatching

/-- Both extremal constructions are admissible throughout the stated range. -/
theorem conjectured_bound_le_maximum {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤
      maximum n r k := by
  exact max_le
    (le_maximum (Constructions.exists_clique_construction hr hk hn))
    (le_maximum (Constructions.exists_cover_construction hr hk hn))

/-- The conjectured equality is equivalent to its family-wise upper bound. -/
theorem maximum_eq_conjectured_iff {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    (maximum n r k =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)) ↔
    (∀ F : Set (Set (Fin n)), Uniform F r → MatchingFree F k →
      F.ncard ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  rw [← maximum_le_iff]
  exact ⟨fun h => h.le, fun h => le_antisymm h (conjectured_bound_le_maximum hr hk hn)⟩

/-- The conjectured equality at the smallest permitted number of vertices. -/
theorem maximum_endpoint {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    maximum (r * k - 1) r k = (r * k - 1).choose r := by
  apply maximum_eq_choose_of_lt_mul
  exact Nat.sub_lt (Nat.mul_pos hr hk) Nat.zero_lt_one

/-- In the two smallest ambient sizes, the clique construction is optimal. -/
theorem maximum_eq_conjectured_of_le_mul {n r k : ℕ} (hr : 3 ≤ r)
    (hk : 0 < k) (hn : r * k - 1 ≤ n) (hn' : n ≤ r * k) :
    maximum n r k =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  have heq : maximum n r k = (r * k - 1).choose r := by
    rcases eq_or_lt_of_le hn' with h | h
    · subst n
      exact maximum_mul (by omega) hk
    · have hn'' : n = r * k - 1 := by omega
      subst n
      exact maximum_endpoint (by omega) hk
  apply le_antisymm
  · rw [heq]
    exact le_max_left _ _
  · exact conjectured_bound_le_maximum hr hk hn

/-- Forbidding a single edge gives the stated formula throughout its domain. -/
theorem maximum_eq_conjectured_one {n r : ℕ} (hr : 3 ≤ r)
    (hn : r * 1 - 1 ≤ n) :
    maximum n r 1 =
      max ((r * 1 - 1).choose r) (n.choose r - (n - 1 + 1).choose r) := by
  have hnpos : 0 < n := by omega
  have hlt : r - 1 < r := Nat.sub_lt (by omega) Nat.zero_lt_one
  simp [maximum_one, Nat.choose_eq_zero_of_lt hlt, Nat.sub_add_cancel hnpos]

end ErdosMatching
