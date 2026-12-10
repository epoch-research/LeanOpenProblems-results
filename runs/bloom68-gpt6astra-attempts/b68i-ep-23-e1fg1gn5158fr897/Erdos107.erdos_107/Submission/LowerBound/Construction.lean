import FormalConjecturesUtil
import Submission.LowerBound.Join

/-!
# The sharp Erdős–Szekeres lower construction

First build the standard binomial cups-and-caps blocks by recursive high joins.
Then join all the blocks in one binomial row, keeping every convex subset
bounded by the row index plus one.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace ErdosSzekeresLower
noncomputable section

/-- Binomial-sized cups-and-caps blocks. The last bound is deliberately loose,
which makes it valid for singleton blocks too. -/
theorem exists_block (p q : ℕ) :
    ∃ P : Finset ℝ², P.card = (p + q).choose p ∧ Bounds P (p + 1) (q + 1) (p + q + 1) := by
  classical
  induction p generalizing q with
  | zero =>
    refine ⟨{0}, by simp, (Bounds.singleton 0).mono (by omega) (by omega) (by omega)⟩
  | succ p ih =>
    induction q with
    | zero =>
      refine ⟨{0}, by simp, (Bounds.singleton 0).mono (by omega) (by omega) (by omega)⟩
    | succ q ihq =>
      obtain ⟨A, hAc, hA⟩ := ih (q + 1)
      obtain ⟨B, hBc, hB⟩ := ihq
      obtain ⟨P, hPc, hP⟩ := exists_join hA hB
      refine ⟨P, ?_, hP.mono (by omega) (by omega) (by omega)⟩
      rw [hPc, hAc, hBc]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using (Nat.choose_succ_succ (p + q + 1) p).symm

/-- The first `k+1` binomial blocks in row `m`, joined with increasing cup bound. -/
theorem exists_prefix (m k : ℕ) (hk : k ≤ m) :
    ∃ P : Finset ℝ², P.card = ∑ i ∈ Finset.range (k + 1), m.choose i ∧
      Bounds P (k + 1) (m + 1) (m + 1) := by
  classical
  induction k with
  | zero =>
    refine ⟨{0}, by simp, (Bounds.singleton 0).mono (by omega) (by omega) (by omega)⟩
  | succ k ih =>
    obtain ⟨A, hAc, hA⟩ := ih (by omega)
    obtain ⟨B, hBc, hB⟩ := exists_block (k + 1) (m - (k + 1))
    have heq : k + 1 + (m - (k + 1)) = m := by omega
    rw [heq] at hBc hB
    obtain ⟨P, hPc, hP⟩ := exists_join hA hB
    refine ⟨P, ?_, hP.mono (by omega) (by omega) (by omega)⟩
    rw [hPc, hAc, hBc]
    exact (Finset.sum_range_succ (fun i => m.choose i) (k + 1)).symm

/-- For every row there are `2^m` points in general position with all
convex-independent subsets of size at most `m+1`. -/
theorem exists_power_configuration (m : ℕ) :
    ∃ P : Finset ℝ², P.card = 2 ^ m ∧ NonTrilinear (P : Set ℝ²) ∧
      ∀ S : Finset ℝ², S ⊆ P → ConvexIndep (S : Set ℝ²) → S.card ≤ m + 1 := by
  obtain ⟨P, hPc, hP⟩ := exists_prefix m m le_rfl
  refine ⟨P, ?_, nonTrilinear_of_orderedGP hP.distinctX hP.gp, ?_⟩
  · simpa only [Nat.sum_range_choose] using hPc
  · intro S hs hS
    exact hP.convex S hs (convexLike_of_convexIndep hS)

/-- The classical sharp lower-bound construction for the planar Erdős–Szekeres problem. -/
theorem sharp_lower_bound :
    ∀ n ≥ 3, ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧
      NonTrilinear (pts : Set ℝ²) ∧ ¬HasConvexNGon n (pts : Set ℝ²) := by
  intro n hn
  obtain ⟨P, hPc, hPg, hP⟩ := exists_power_configuration (n - 2)
  refine ⟨P, hPc, hPg, ?_⟩
  rintro ⟨S, hSc, hsub, hS⟩
  have hbound := hP S hsub hS
  omega

end
end ErdosSzekeresLower

