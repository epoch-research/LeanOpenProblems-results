import Submission.Proof.EdgeModelRecursion
import Submission.Proof.EdgeBracket

/-! # Large-seed comparison with the parity-sifted spline

`high_seed_sifted` compares the actual `liv` cardinality with `sifted` for
*any* subset of the allowed small primes. Its eventual threshold precedes
all the choices, including the width `h` and sign `σ`. The model is on a
separate positive interval with conductor one, so its sign at scale `T` is
`σ`, not `σ * lam d` for the actual conductor `d`.

`high_seed_recursion` charges that same budget for one first-hit step of an
arbitrary finite prime pool. `high_seed_root` is the full-prefix version,
with no restriction on the root upper bound and a strict `primesBelow p`
sieve at each child. Neither bounds an unsplit large-prime gap by the seed
error alone.
-/

namespace Erdos970.Research.Brun.Edge.Model
open Finset Filter Real Parity
noncomputable section

/-- Absolute budget for the whole small-prime comparison, not per prime. -/
def seedError (h T : ℝ) : ℝ := 2 * T / log T ^ 6 + massBudget / h^3 * T * (1 + log T)

/-- The unsieved intersection data for the bracket. Division by `k` only
twists the sign and changes the scale; the additive row error is zero. -/
theorem unsieved_row_error {σ h T : ℝ} (hσ : |σ| ≤ 1) (hh : 0 < h) {k : ℕ} (hk : 0 < k)
    (ht : 1 ≤ T/k) : |rowMass σ h T ∅ k - T/k| ≤ massBudget / h^3 * T/k := by
  have ht₀ := zero_lt_one.trans_le ht
  have htwist : |σ * lam k| ≤ 1 := by rwa [abs_mul, abs_lam hk.ne', mul_one]
  have he := mass_relative_error htwist hh ht
  have hrep (x : ℝ) : x / (T/k) - 1 = (x - T/k) / (T/k) := by rw [sub_div, div_self ht₀.ne']
  rw [hrep, abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀] at he
  simpa only [rowMass_div hk (P := ∅) (by simp), sifted_empty, mul_div_assoc] using he

/-- **Uniform high seed.** No sifted information is assumed on either side.
In particular use `σ = 1` or `σ = -1` at any common positive width. -/
theorem high_seed_sifted : ∀ᶠ T : ℝ in atTop,
    ∀ {P : Finset ℕ}, P ⊆ Nat.primesLE ⌊bracketCutoff T⌋₊ →
    ∀ {d : ℕ}, 0 < d → (∀ p ∈ P, d.Coprime p) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ) / d = T → ∀ {σ h : ℝ}, |σ| ≤ 1 → 0 < h →
      |((liv P d a m).card : ℝ) - sifted σ h T P| ≤
        2 * T / log T ^ 6 + massBudget / h^3 * T * (1 + log T) := by
  filter_upwards [high_seed_compare, eventually_ge_atTop (1 : ℝ)] with T hbr hT
  intro P hP d hd hc a m hlen σ h hσ hh
  have hE := div_nonneg massBudget_pos.le (pow_nonneg hh.le 3)
  have hrow (A : Finset ℕ) (hA : A ⊆ P) (hcut : (denom A : ℝ) ≤ sqrt T) :
      |livMass (fun x => parityWeight σ h T x.natAbs) ∅ (1 * denom A) 1 (supportEnd h T) - T/denom A| ≤
        massBudget / h^3 * T/denom A + 0 := by
    have hk : 0 < denom A := prod_pos fun p hp => (Nat.prime_of_mem_primesLE (hP (hA hp))).pos
    have ht : 1 ≤ T/denom A := (one_le_div (Nat.cast_pos.mpr hk)).mpr
      (hcut.trans (sqrt_le_self_iff.mpr (Or.inr hT)))
    rw [one_mul, livMass_eq_rowMass, add_zero]
    exact unsieved_row_error hσ hh hk ht
  have hcmp := hbr hP (d' := 1) (by decide) (by simp) hd hc
    (fun x _ => parityWeight_nonneg hσ hh.le (zero_le_one.trans hT) x.natAbs)
    a m hlen hE (u := 0) le_rfl hrow
  rw [abs_sub_comm]
  simpa only [sifted, livMass_eq_rowMass, zero_mul, add_zero, mul_div_assoc] using hcmp

/-- One-step interface for any finite root or recursive pool. The small
part may stop earlier than the full bracket (e.g. just before a prime).
There is **no** size restriction on the labels of `P` above `r`. -/
theorem high_seed_recursion : ∀ᶠ T : ℝ in atTop,
    ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime) → ∀ (r : ℕ), r ≤ ⌊bracketCutoff T⌋₊ →
    ∀ {d : ℕ}, 0 < d → (∀ p ∈ P, d.Coprime p) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ) / d = T → ∀ {σ h : ℝ}, |σ| ≤ 1 → 0 < h →
      |gap σ h T P d a m + ∑ p ∈ P.filter (r < ·), gap (-σ) h (T/p) (P.filter (· < p)) (d*p) a m| ≤
        seedError h T := by
  filter_upwards [high_seed_sifted] with T hseed
  intro P hP r hr d hd hc a m hlen σ h hσ hh
  rw [gap_buchstab hP hc]
  exact hseed (fun q hq => Nat.mem_primesLE.mpr
    ⟨(mem_filter.mp hq).2.trans hr, hP q (mem_filter.mp hq).1⟩)
    hd (fun q hq => hc q (mem_filter.mp hq).1) a m hlen hσ hh

/-- Full-prefix root, at an arbitrary *real* inclusive upper bound `z`.
The sum is empty if the root stops in the seed. At a prime upper endpoint
that prime is charged, but it is **not** one of its own child's exclusions. -/
theorem high_seed_root : ∀ᶠ T : ℝ in atTop,
    ∀ (z : ℝ) {d : ℕ}, 0 < d → (∀ p ∈ Nat.primesLE ⌊z⌋₊, d.Coprime p) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ) / d = T → ∀ {σ h : ℝ}, |σ| ≤ 1 → 0 < h →
      |gap σ h T (Nat.primesLE ⌊z⌋₊) d a m +
        ∑ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊bracketCutoff T⌋₊,
          gap (-σ) h (T/p) (Nat.primesBelow p) (d*p) a m| ≤ seedError h T := by
  filter_upwards [high_seed_recursion] with T hrec
  intro z d hd hc a m hlen σ h hσ hh
  let P := Nat.primesLE ⌊z⌋₊
  let r := ⌊bracketCutoff T⌋₊
  have hset : P.filter (r < ·) = P \ Nat.primesLE r := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp, hlt⟩
      exact Finset.mem_sdiff.mpr ⟨hp, fun h => hlt.not_ge (Nat.le_of_mem_primesLE h)⟩
    · intro h
      obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp h
      exact ⟨hp, lt_of_not_ge fun hle => hn (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hp⟩)⟩
  have hsum : (∑ p ∈ P.filter (r < ·), gap (-σ) h (T/p) (P.filter (· < p)) (d*p) a m) =
      ∑ p ∈ P \ Nat.primesLE r, gap (-σ) h (T/p) (Nat.primesBelow p) (d*p) a m := by
    refine sum_congr hset fun p hp => ?_
    rw [strict_primesLE (Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1)]
  simpa only [hsum] using hrec (P := P) (fun _ => Nat.prime_of_mem_primesLE) r le_rfl hd hc a m hlen hσ hh

end
end Erdos970.Research.Brun.Edge.Model
