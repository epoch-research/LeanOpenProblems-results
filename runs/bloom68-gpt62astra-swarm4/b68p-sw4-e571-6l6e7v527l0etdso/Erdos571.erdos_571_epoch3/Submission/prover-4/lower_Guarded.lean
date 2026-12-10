import Submission.lower_Sampling
import Submission.lower_Pairs
import Submission.lower_Asymp
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# From a finite-field guard to an extremal lower bound

If nonvanishing of a fixed coefficient polynomial guarantees `H`-freeness,
then over each sufficiently large extension of `ZMod p` we can sample an
`H`-free graph with at least half the expected number of edges. Interpolating
the resulting extremal numbers gives the lower bound for all large orders.
-/

namespace Erdos571.LowerGuarded

open Asymptotics Filter SimpleGraph
open LowerChannels LowerPairs

open scoped Classical in
/-- On the original vertex type `Fin b → K`, one coefficient assignment witnesses
both the nonvanishing of the guard and the lower bound on the edge count. -/
theorem exists_dense_guarded_graph {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] {a b m : ℕ} (hm : 2 ≤ m) (hk : 4 * (b + 2 * b) < Fintype.card F)
    (Δ : MvPolynomial (Coeff F a m) F) (hΔ : Δ ≠ 0)
    (hsize : 4 * Δ.totalDegree ≤ Fintype.card K)
    (hmean : 8 ≤ ((Fintype.card K ^ b).choose 2 : ℚ) / (Fintype.card K : ℚ) ^ a) :
    ∃ c : Coeff F a m → K, MvPolynomial.aeval c Δ ≠ 0 ∧
      ((Fintype.card K ^ b).choose 2 : ℚ) / (2 * (Fintype.card K : ℚ) ^ a) ≤
        ((graph (b := b) (LowerSampling.E c)).edgeFinset.card : ℚ) := by
  classical
  obtain ⟨c, hc, hcount⟩ := LowerSampling.exists_dense_guarded (encode (b := b) (R := K))
    encode_injective hm hk Δ hΔ hsize (by rwa [card_offdiag_pow])
  refine ⟨c, hc, ?_⟩
  rw [card_edgeFinset_eq_count]
  simpa only [card_offdiag_pow, LowerDensity.count_eq_filter] using hcount

/-- For `N = q^b ≥ 17`, `N.choose 2 ≥ 8 * N`, and `q^a ≤ N`. -/
private theorem mean_ge_eight {a b q : ℕ} (hab : a < b) (hq : 17 ≤ q) :
    8 ≤ ((q ^ b).choose 2 : ℚ) / (q : ℚ) ^ a := by
  have hpos : 0 < q := by omega
  have hn : (17 : ℚ) ≤ (q : ℚ) ^ b := by
    exact_mod_cast hq.trans (Nat.le_self_pow (Nat.zero_lt_of_lt hab).ne' q)
  have hab' : (q : ℚ) ^ a ≤ (q : ℚ) ^ b := by
    exact_mod_cast Nat.pow_le_pow_right hpos hab.le
  rw [le_div_iff₀ (by positivity), Nat.cast_choose_two, Nat.cast_pow]
  nlinarith [mul_nonneg (by positivity : 0 ≤ (q : ℚ) ^ b) (sub_nonneg.mpr hn)]

/-- Conditional lower bound: if avoiding the fixed guard makes the sampled graph
`H`-free over every finite extension of `ZMod p`, then `n^(2-a/b) = O(ex(n,H))`.
No finiteness or other assumption on the forbidden graph is required. -/
theorem isBigO_of_guard {a b m p : ℕ} [hp : Fact p.Prime] (ha : 0 < a) (hab : a < b)
    (hm : 2 ≤ m) (hk : 4 * (b + 2 * b) < p)
    (Δ : MvPolynomial (Coeff (ZMod p) a m) (ZMod p)) (hΔ : Δ ≠ 0)
    {V : Type*} (H : SimpleGraph V)
    (hfree : ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
      (c : Coeff (ZMod p) a m → K), MvPolynomial.aeval c Δ ≠ 0 →
        H.Free (graph (b := b) (LowerSampling.E c))) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / b)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := by
  classical
  apply LowerAsymp.isBigO_extremalNumber_of_samples H (ha.trans hab) hp.out.one_lt
  have hq := tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt
  filter_upwards [eventually_ge_atTop 1, hq.eventually_ge_atTop (4 * Δ.totalDegree),
    hq.eventually_ge_atTop 17] with k hk₁ hsize hlarge
  let K := GaloisField p k
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k (Nat.one_le_iff_ne_zero.mp hk₁)
  obtain ⟨c, hc, he⟩ := exists_dense_guarded_graph (K := K) hm (by simpa only [ZMod.card] using hk)
    Δ hΔ (by simpa only [hcard] using hsize) (by rw [hcard]; exact mean_ge_eight hab hlarge)
  dsimp only
  rw [div_div, mul_comm _ (2 : ℚ), ← hcard]
  refine he.trans (Nat.cast_le.mpr ?_)
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    card_edgeFinset_le_extremalNumber (hfree K c hc)

end Erdos571.LowerGuarded
