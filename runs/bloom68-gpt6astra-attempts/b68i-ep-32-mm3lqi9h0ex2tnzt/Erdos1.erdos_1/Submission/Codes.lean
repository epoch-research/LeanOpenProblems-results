import Submission.Core
import Submission.Codes.Coordinates
import Submission.Codes.Bounds

/-!
# Perfect cyclic packing of the recursive detecting tags

The auxiliary scalar recursion is
`a' = (2 U a, 2 (U-r) a, r (2 U-r))`.
The root-addition rule forces coverage of all root residues.  The number of
tags is exactly the root, so this coverage is a bijection on tags and excludes
every balanced ternary relation.  Finally `r/U ≤ 2/(l+4)` supplies arbitrarily
small ratios.  No uniqueness of scalar sums modulo `U` is needed.
-/

set_option autoImplicit false

namespace Erdos1Counterexample

/-- Arbitrarily efficient balanced cyclic codes, with an odd number of
coordinates and a distinguished coefficient coprime to the modulus. -/
theorem balanced_codes (ε : ℝ) (hε : 0 < ε) :
    ∃ (n r : ℕ) (a : Fin (n+1) → ℤ),
      Odd (n+1) ∧ 1 < r ∧ IsCoprime (a 0) (r : ℤ) ∧
        BalancedMod a r ∧ (r : ℝ) < ε * 2^(n+1) := by
  classical
  obtain ⟨k,hk⟩ := Codes.exists_small_successor ε hε
  let n := 2 * Codes.dim k
  have hc : Fintype.card (Codes.Index (k+1)) = n+1 := Codes.card_index (k+1)
  let e₀ : Fin (n+1) ≃ Codes.Index (k+1) := (Fintype.equivFinOfCardEq hc).symm
  let e : Fin (n+1) ≃ Codes.Index (k+1) :=
    e₀.trans (Equiv.swap (e₀ 0) (Codes.first (k+1)))
  have he : e 0 = Codes.first (k+1) := by
    simp only [e, Equiv.trans_apply, Equiv.swap_apply_left]
  refine ⟨n, Codes.root (k+1), fun i => Codes.coeff (e i),
    ⟨Codes.dim k, rfl⟩, Codes.root_one_lt k, ?_, Codes.balanced_fin e, ?_⟩
  · change IsCoprime (Codes.coeff (e 0)) (Codes.root (k+1) : ℤ)
    rw [he]
    exact Codes.first_coeff_coprime (k+1)
  · simpa only [Codes.cap, Nat.cast_pow, Nat.cast_ofNat, Codes.dim_succ, n] using hk

end Erdos1Counterexample
