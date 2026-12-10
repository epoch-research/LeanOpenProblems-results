import Submission.TokenGraphStep.Geometry
import Submission.TokenGraphStep.Outputs

/-!
# An unconditional geometric online step for path tokens

Fresh length-2-to-4 path candidates for a sufficiently large endpoint rectangle
always allow a real `TokenStore.Step`: store at a free key, or extract and pay
for an old original cycle, then insert at one of its freed admissible keys.

Freshness concerns the entire immutable creation history. The clearing cycle
is proved from current label frequencies, not supplied as an oracle. Importing
this root also exposes the actual paid-cycle output and ledger theorems.
-/

namespace TokenGraphStep

variable {V T I : Type*} {G : SimpleGraph V} {l : ℕ}

open scoped Classical in
/-- The concrete online step, with no clearing-cycle or final-decomposition
premise and no finiteness assumption on the token or source type. -/
theorem exists_step [Fintype V] [DecidableEq V] [DecidableEq T] [DecidableEq I]
    (D : TokenPath.PathData G T l) (hl2 : 2 ≤ l) (hl4 : l ≤ 4)
    (source : T → I) (w : T → ℝ) (τ : ℝ) (state : TokenStore.State T)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    (i : I) (hfresh : i ∉ state.created.image source)
    (A B : Finset V) (M : ℕ) (hM : 3 ≤ M)
    (hA : 64 * M ≤ A.card) (hB : 64 * M ≤ B.card)
    (hfreq : ∀ v, (state.stored.filter (fun t => v ∈ D.labels t)).card ≤ M)
    (c : ℝ) (hc : 0 ≤ c) (hw : ∀ t ∈ state.stored, c ≤ w t)
    (hτ : τ ≤ (M : ℝ) * c)
    (hnew : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → ∃ t : T,
      source t = i ∧ D.key t = s(a, b) ∧
        ∀ old ∈ state.created, Disjoint (D.resources t) (D.resources old)) :
    ∃ state', TokenStore.Step source D.key D.resources (TokenPath.GoodBatch D)
      w τ state i state' := by
  exact exists_step_of_occupied_clearing D source w τ state hstate i hfresh A B M
    (exists_clearing_batch D hl2 hl4 state.stored hstate.key_injective A B M
      hM hA hB hfreq) c hc hw hτ hnew

end TokenGraphStep
