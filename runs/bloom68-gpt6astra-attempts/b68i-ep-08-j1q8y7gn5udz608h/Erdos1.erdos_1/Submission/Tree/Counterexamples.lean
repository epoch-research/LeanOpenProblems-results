import Submission.Tree.Construction
import Submission.Tree.PerfectCode
import Submission.Tree.FiniteSet

/-!
# Sum-distinct sets with arbitrarily small normalized maximum

A bounded congruent averaging lift of the auxiliary tree at a square height,
reflected about a suitable multiple of its root, gives the required sets.
The estimates are finite inequalities; the final choice is Archimedean.
-/

namespace ErdosTree

/-- The counterexample family at square height, with its exact cardinality. -/
theorem square_height_set (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : Finset ℕ,
      A.card = nodes (r * r) + 1 ∧
      A ⊆ Finset.Icc 1 (3 * (2 * r + 2) * codeSize (r * r)) ∧
      Function.Injective (fun s : {S : Finset ℕ // S ∈ A.powerset} => s.val.sum id) := by
  obtain ⟨β, hβavg, hβroot, hβbound, hβrel⟩ := exists_bounded_auxiliary_square r hr
  let N : ℕ := 3 * (2 * r + 2) * codeSize (r * r)
  let t : ℤ := 2 * (r : ℤ) + 2
  let w : Tree (r * r) ℤ :=
    Tree.map (fun b => (2 * t + 1) * (codeSize (r * r) : ℤ) - b) β
  have hq : (0 : ℤ) < codeSize (r * r) := by exact_mod_cast codeSize_pos (r * r)
  have ht : 0 < t := by dsimp [t]; positivity
  have hN : 0 < N := Nat.mul_pos (by positivity) (codeSize_pos (r * r))
  have hNcast : (N : ℤ) = 3 * (t * (codeSize (r * r) : ℤ)) := by
    dsimp [N, t]
    ring
  have hb : Tree.All (fun z => 0 < z ∧ z ≤ (N : ℤ)) w := by
    dsimp only [w]
    rw [Tree.all_map]
    apply Tree.all_mono hβbound
    intro b hb
    rw [hNcast]
    dsimp [t]
    have hrz : (1 : ℤ) ≤ r := by exact_mod_cast hr
    constructor <;> nlinarith [hb.1, hb.2]
  have hinj : Function.Injective (fun p : Bool × Tree (r * r) Bool =>
      (if p.1 then (N : ℤ) else 0) + Tree.sum w p.2) := by
    rw [hNcast]
    exact final_subset_sum_injective β hβavg hβroot hβrel t ht
  obtain ⟨A, hcard, hsubset, hsum⟩ := exists_finset_of_tree w hN hb hinj
  exact ⟨A, hcard, hsubset, hsum⟩

/-- For every positive constant there is a sum-distinct positive-integer set
whose normalized maximum is smaller than that constant. -/
theorem arbitrarily_small_normalized_max (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.Icc 1 N ∧
      Function.Injective (fun s : {S : Finset ℕ // S ∈ A.powerset} => s.val.sum id) ∧
      (N : ℝ) < ε * 2 ^ A.card := by
  obtain ⟨r, hr, hsmall⟩ := exists_small_square_height ε hε
  obtain ⟨A, hcard, hsubset, hsum⟩ := square_height_set r hr
  let N := 3 * (2 * r + 2) * codeSize (r * r)
  have hN : 0 < N := Nat.mul_pos (by positivity) (codeSize_pos (r * r))
  refine ⟨N, A, hN, hsubset, hsum, ?_⟩
  have hpow : (2 : ℝ) ^ A.card = 2 * (mass (r * r) : ℝ) := by
    rw [hcard, pow_succ]
    simp only [mass, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hpow]
  simpa only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hsmall

end ErdosTree
