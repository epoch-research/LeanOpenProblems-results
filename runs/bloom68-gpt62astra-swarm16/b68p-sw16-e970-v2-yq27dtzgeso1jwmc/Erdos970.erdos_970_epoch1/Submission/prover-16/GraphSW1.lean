import Submission.SW9.SWZero9

/-! # Unconditional dyadic Siegel–Walfisz input for small-graph rows -/

namespace Erdos970.GraphSW1

open Filter Finset Real

/-- Exactly `GraphWindow5.DyadicSW` (f521), without importing the graph or sieve. -/
theorem dyadicSW :
    ∀ A C : ℝ, 0 < A → 0 < C → ∀ᶠ R : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (log R) ^ C →
      ∀ a : ZMod q, IsUnit a → ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2 * R →
        |(((Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℝ) -
          (∫ t in u..v, 1 / log t) / q.totient| ≤ R / (log R) ^ A :=
  SWAP.eventually_prime_count_dyadic_Ioc SWZero.nonprincipal_intervals SWZero.zeta_intervals

/-- The same true `(u,v]` prime count for natural representatives and a positive modulus. -/
theorem dyadicSW_modEq (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ R : ℝ in atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (log R) ^ C →
      ∀ a : ℕ, a.Coprime q → ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2 * R →
        |(((Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) -
          (∫ t in u..v, 1 / log t) / q.totient| ≤ R / (log R) ^ A := by
  filter_upwards [dyadicSW A C hA hC] with R h
  intro q hq hqR a ha u v hu huv hv
  let : NeZero q := ⟨hq.ne'⟩
  simpa only [ZMod.natCast_eq_natCast_iff] using
    h q hqR a ((ZMod.isUnit_iff_coprime _ _).mpr ha) u v hu huv hv

end Erdos970.GraphSW1
