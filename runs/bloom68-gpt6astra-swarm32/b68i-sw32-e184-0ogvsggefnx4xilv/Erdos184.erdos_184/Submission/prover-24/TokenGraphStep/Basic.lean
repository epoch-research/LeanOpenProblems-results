import Submission.TokenPath
import Submission.TokenStore

/-!
# A concrete online step from fresh candidates and one clearing batch

The geometric rectangle theorem is separate. This module performs the actual
immutable-history insertion/emission step, including its real weight charge.
All resource freshness is against the entire created history.
-/

namespace TokenGraphStep

variable {V T I : Type*} {G : SimpleGraph V} {l : ℕ}

open scoped Classical in
/-- Every distinct candidate endpoint pair can be represented by a token of the
new source, using no resource consumed by any previously created token. -/
def FreshCandidates (D : TokenPath.PathData G T l) (source : T → I)
    (state : TokenStore.State T) (i : I) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ≠ b → ∃ t : T,
    source t = i ∧ D.key t = s(a, b) ∧
      ∀ old ∈ state.created, Disjoint (D.resources t) (D.resources old)

open scoped Classical in
/-- A genuine original cycle removes enough currently stored tokens and frees
an admissible candidate key. This is the output, not a hypothesis on the final
partition, of the occupied-rectangle geometry theorem. -/
def ClearingBatch [DecidableEq V] [Fintype V] (D : TokenPath.PathData G T l)
    (stored : Finset T) (A B : Finset V) (M : ℕ) : Prop :=
  ∃ batch : Finset T,
    batch ⊆ stored ∧ batch.Nonempty ∧ TokenPath.GoodBatch D batch ∧
      M ≤ batch.card ∧
        ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ ∃ old ∈ batch, D.key old = s(a, b)

/-- Pointwise lower weights and a cardinality lower bound charge a batch.
This permits all batch tokens to be older than the newly inserted source. -/
theorem batch_heavy [DecidableEq T] {stored batch : Finset T} {w : T → ℝ}
    {M : ℕ} {c τ : ℝ} (hsub : batch ⊆ stored) (hcard : M ≤ batch.card)
    (hc : 0 ≤ c) (hw : ∀ t ∈ stored, c ≤ w t) (hτ : τ ≤ (M : ℝ) * c) :
    τ ≤ ∑ t ∈ batch, w t := by
  calc
    τ ≤ (M : ℝ) * c := hτ
    _ ≤ (batch.card : ℝ) * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
    _ = ∑ _t ∈ batch, c := by simp
    _ ≤ ∑ t ∈ batch, w t := Finset.sum_le_sum fun t ht => hw t (hsub ht)

open scoped Classical in
/-- An absent candidate key inserts immediately, with no output. -/
theorem exists_step_of_free_key [DecidableEq V] [Fintype V] [DecidableEq T]
    [DecidableEq I] (D : TokenPath.PathData G T l) (source : T → I)
    (w : T → ℝ) (τ : ℝ) (state : TokenStore.State T) (i : I)
    (hfresh : i ∉ state.created.image source) (A B : Finset V)
    (hnew : FreshCandidates D source state i A B)
    (hfree : ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ s(a, b) ∉ state.stored.image D.key) :
    ∃ state', TokenStore.Step source D.key D.resources (TokenPath.GoodBatch D)
      w τ state i state' := by
  classical
  obtain ⟨a, ha, b, hb, hab, hkey⟩ := hfree
  obtain ⟨t, hsource, htkey, hresources⟩ := hnew a ha b hb hab
  refine ⟨state.insert t, ?_⟩
  rw [← hsource]
  exact TokenStore.Step.store state t (by simpa only [hsource] using hfresh)
    (by simpa only [htkey] using hkey) hresources

open scoped Classical in
/-- Emit the geometric clearing batch and insert a fresh candidate at one of
its freed keys. All old resources remain permanently consumed. -/
theorem exists_step_of_clearing [DecidableEq V] [Fintype V] [DecidableEq T]
    [DecidableEq I] (D : TokenPath.PathData G T l) (source : T → I)
    (w : T → ℝ) (τ : ℝ) (state : TokenStore.State T)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    (i : I) (hfresh : i ∉ state.created.image source) (A B : Finset V) (M : ℕ)
    (hclear : ClearingBatch D state.stored A B M)
    (c : ℝ) (hc : 0 ≤ c) (hw : ∀ t ∈ state.stored, c ≤ w t)
    (hτ : τ ≤ (M : ℝ) * c) (hnew : FreshCandidates D source state i A B) :
    ∃ state', TokenStore.Step source D.key D.resources (TokenPath.GoodBatch D)
      w τ state i state' := by
  classical
  obtain ⟨batch, hsub, hne, hgood, hcard, a, ha, b, hb, hab, old, hold, holdkey⟩ := hclear
  obtain ⟨t, hsource, htkey, hresources⟩ := hnew a ha b hb hab
  refine ⟨(state.emit batch).insert t, ?_⟩
  rw [← hsource]
  exact TokenStore.Step.emit_at_key hstate t batch
    (by simpa only [hsource] using hfresh) hsub hne hgood
    (batch_heavy hsub hcard hc hw hτ)
    ⟨old, hold, htkey.trans holdkey.symm⟩ hresources

open scoped Classical in
/-- The purely finite online step, with its geometric clearing assertion made
explicit. The callback is needed only when every candidate pair is occupied. -/
theorem exists_step_of_occupied_clearing [DecidableEq V] [Fintype V] [DecidableEq T]
    [DecidableEq I] (D : TokenPath.PathData G T l) (source : T → I)
    (w : T → ℝ) (τ : ℝ) (state : TokenStore.State T)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    (i : I) (hfresh : i ∉ state.created.image source) (A B : Finset V) (M : ℕ)
    (hclear : (∀ a ∈ A, ∀ b ∈ B, a ≠ b → s(a, b) ∈ state.stored.image D.key) →
      ClearingBatch D state.stored A B M)
    (c : ℝ) (hc : 0 ≤ c) (hw : ∀ t ∈ state.stored, c ≤ w t)
    (hτ : τ ≤ (M : ℝ) * c) (hnew : FreshCandidates D source state i A B) :
    ∃ state', TokenStore.Step source D.key D.resources (TokenPath.GoodBatch D)
      w τ state i state' := by
  classical
  by_cases hfree : ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ s(a, b) ∉ state.stored.image D.key
  · exact exists_step_of_free_key D source w τ state i hfresh A B hnew hfree
  · apply exists_step_of_clearing D source w τ state hstate i hfresh A B M
      (hclear ?_) c hc hw hτ hnew
    intro a ha b hb hab
    by_contra hnot
    exact hfree ⟨a, ha, b, hb, hab, hnot⟩

end TokenGraphStep
