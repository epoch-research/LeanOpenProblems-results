import Submission.EGOracles
import Submission.EGCost

/-! Shared definitions for an independent global cost ledger using the three local oracles. -/

namespace Erdos184.EG.BackupLedger

open Finset
universe u
variable {V : Type u}

/-- Dyadic reserves at the distinct integer exponent levels through `t`. -/
def reserve (n t : ℕ) : ℕ := ∑ q ∈ range (t + 1), n / 2 ^ q

/-- A scale itinerary. Stopping at exponent `L` is safe if `E` fits the corresponding capacity. -/
structure Itinerary (t L K : ℕ) where
  count : ℕ
  time : ℕ → ℕ
  start : time 0 = t
  done_ : time count < L
  active : ∀ i < count, L ≤ time i
  drop : ∀ i < count, time (i + 1) + 2 ≤ time i
  nextCap : ∀ i < count, (2 ^ time i) ^ 9995 ≤ (2 ^ time (i + 1)) ^ 10000
  window : ∀ j, j + K < count → (2 ^ time (j + K)) ^ 9995 ≤ (2 ^ time j) ^ 4

/-- A trajectory of successive extractions, recording both the weak residue and all bank lists. -/
structure Run (E : Edges V) (S : Finset V) (N : ℕ) (t : ℕ → ℕ) where
  w : ℕ → Edges V
  b : ℕ → List (Bank V)
  start : w 0 = E
  loop : ∀ i ≤ N, Loopless (w i)
  supp : ∀ i ≤ N, Supported (w i) S
  cap : ∀ i ≤ N, (w i).card ≤ S.card * (2 ^ t i) ^ 10000
  step : ∀ i < N, ∃ r : Round (w i) S (2 ^ t i), r.weak = w (i+1) ∧ r.banks = b i

noncomputable def Run.u {E : Edges V} {S : Finset V} {N : ℕ} {t : ℕ → ℕ} (run : Run E S N t) (i : ℕ) : ℕ :=
  (bankUnion (run.b i)).card

end Erdos184.EG.BackupLedger
