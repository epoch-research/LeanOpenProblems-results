import Submission.P773GateMain
import Submission.P773GateRecords
import Submission.P773Angle
import Submission.P773EndpointArithClient

/-! # The first-slot finite inverse for sorted native charts

The count and both queried peaks come from the chart signal on the actual
family. The additional divisor budget through `2*N` is used by the endpoint
arithmetic; it is not part of `P773Gate.Family`'s shorter divisor window.
-/

namespace P773FiniteInverse
open Finset P773Native P773Gate P773EndpointArith

/-- The first slot of a power-flat chart family has an ordinary quadratic
chirp. The same absolute exponent controls both scale separation and loss. -/
theorem family_first_chirp :
    ∃ A : ℕ, 0 < A ∧ ∀ {E : Finset (ℕ × ℕ)} {P N K : ℕ},
      Family E mnDir P N K → K^A ≤ P →
      (∀ p ∈ E, 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4*P) → DivisorBudget (2*N) K →
      ∀ (f a g w : ℤ → ℂ), slot N f → slot N a → slot N g → slot N w →
      (E.card : ℝ) ≤ (K : ℝ) * ∑ p ∈ E, ‖chart N (mnDir p) f a g w‖ →
      HasChirp N f ((K : ℝ)^A) := by
  obtain ⟨A, hA, go⟩ := P773EndpointArith.shell_queries_to_chirps
  refine ⟨A, hA, ?_⟩
  intro E P N K H sep hpairs budget f a g w hf ha hg hw signal
  have dense := P773Gate.count H f a g w hf ha hg hw signal
  let Q := P773Gate.gateQueries H hpairs f g w dense
  exact (go H.scale Q.bigK sep false _ Q.window Q.heights budget Q.dense
    f g hf hg (Q.query false)).1

/-- Before pruning, `k` is the chart extraction loss and `K ≥ k` also
bounds the divisor counts. A single separation hypothesis at the original
base `K` suffices for both angular pruning and the inverse at base `K^16`. -/
theorem prime_family_first_chirp :
    ∃ C : ℕ, 0 < C ∧ ∀ {E : Finset (ℕ × ℕ)} {P N k K : ℕ},
      0 < P → N = P^32 → K^C ≤ P → k ≤ K → P^2 ≤ E.card*k →
      (∀ p ∈ E, 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 4*P) →
      (∀ p ∈ E, (P773Angle.dir p).Proper) →
      (∀ p ∈ E, P^2 ≤ (P773Angle.dir p).q ∧ (P773Angle.dir p).q ≤ 16*P^2) →
      (∀ j : ℕ, (E.filter (fun p => (P773Angle.dir p).q = j)).card ≤ 2) →
      DivisorBudget (max (4096*P^6) (2*N)) K →
      ∀ (f a g w : ℤ → ℂ), slot N f → slot N a → slot N g → slot N w →
      (E.card : ℝ) ≤ (k : ℝ) * ∑ p ∈ E, ‖chart N (P773Angle.dir p) f a g w‖ →
      HasChirp N f ((K : ℝ)^C) := by
  obtain ⟨A, _, go⟩ := family_first_chirp
  let C := max 64 (16*A)
  refine ⟨C, (by decide : 0 < 64).trans_le (le_max_left ..), ?_⟩
  intro E P N k K hP hn sep hk dense pairs proper heights qfiber budget f a g w hf ha hg hw signal
  have hK : 0 < K := (by decide : 0 < 4).trans_le (P773Angle.four_le_of_budget hP budget)
  have short : K^64 ≤ P := (Nat.pow_le_pow_right hK (le_max_left 64 (16*A))).trans sep
  have power : K^(16*A) ≤ K^C := Nat.pow_le_pow_right hK (le_max_right ..)
  have sep' : (K^16)^A ≤ P := by simpa only [← pow_mul] using power.trans sep
  have D := P773Angle.prune_prime_family hP hn short hk dense pairs proper heights qfiber
    budget f a g w hf ha hg hw signal
  obtain ⟨s, t, hit⟩ := go D.family sep' D.pairs D.divCap f a g w hf ha hg hw D.signal
  refine ⟨s, t, hit.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  rw [Nat.cast_pow, ← pow_mul]; exact_mod_cast power

end P773FiniteInverse
