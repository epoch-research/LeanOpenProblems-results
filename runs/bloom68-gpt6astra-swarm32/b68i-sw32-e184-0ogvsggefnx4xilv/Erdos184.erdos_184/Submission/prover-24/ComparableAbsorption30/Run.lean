import Submission.ComparableAbsorption30.TokenData

/-!
# Finite comparable-edge insertion from occupied-rectangle clearing

This is the actual source-edge traversal and immutable token run.  The one local
geometric premise is isolated explicitly, so it can be discharged by the shared
mixed-role rectangle theorem without altering any bank or source bookkeeping.
-/

set_option linter.style.openClassical false
open scoped Classical
open Finset SimpleGraph

namespace ComparableAbsorption30

variable {V : Type*} [Fintype V]
variable {G F : SimpleGraph V} {N : V → Finset V} {prior : Finset (Sym2 V)}

open Classical in
/-- Exactly the standalone occupied-rectangle conclusion needed by the finite
run.  This is not an assumed decomposition of the source graph. -/
def ClearingAvailable (D : TokenPath.PathData G (Token G F N prior) 3) (M : ℕ) : Prop :=
  ∀ (stored : Finset (Token G F N prior)) (A B : Finset V),
    Set.InjOn D.key (stored : Set (Token G F N prior)) →
    (∀ v, (stored.filter (fun t => v ∈ D.labels t)).card ≤ M) →
    64 * M ≤ A.card → 64 * M ≤ B.card →
    (∀ a ∈ A, ∀ b ∈ B, a ≠ b → s(a, b) ∈ stored.image D.key) →
    TokenGraphStep.ClearingBatch D stored A B M

open Classical in
/-- A current valid history has enough fresh owned candidates for its next
source edge, even after arbitrary earlier outputs. -/
theorem exists_step_of_clearing_available
    (hFG : F ≤ G)
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hN : ∀ u a, a ∈ N u → G.Adj u a)
    (hprior : Disjoint F.edgeFinset prior)
    (M : ℕ) (_hM : 3 ≤ M) (hdegree : ∀ v, F.degree v ≤ M)
    (hsupply : ∀ v, 0 < F.degree v →
      64 * M + ((prior ∩ neighborBank v (N v)).card + F.degree v) + 2 ≤ (N v).card)
    (hclear : ClearingAvailable (Token.data G F N prior) M)
    (state : TokenStore.State (Token G F N prior))
    (hstate : TokenStore.Valid Token.source (Token.data G F N prior).key
      (Token.data G F N prior).resources (TokenPath.GoodBatch (Token.data G F N prior))
      (fun _ => 1) (M : ℝ) state)
    (e : Sym2 V) (he : e ∈ F.edgeFinset)
    (hnew : e ∉ state.created.image Token.source) :
    ∃ state', TokenStore.Step Token.source (Token.data G F N prior).key
      (Token.data G F N prior).resources (TokenPath.GoodBatch (Token.data G F N prior))
      (fun _ => 1) (M : ℝ) state e state' := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have huv := F.mem_edgeFinset.mp he
    obtain ⟨A, B, hA, hB, hfresh⟩ := Token.exists_fresh_candidates hFG howned hF hN hprior
      state hstate.source_injective huv hnew (64 * M)
      (hsupply u huv.degree_pos_left) (hsupply v huv.degree_pos_right)
    have hfreq (x : V) :
        (state.stored.filter (fun t => x ∈ (Token.data G F N prior).labels t)).card ≤ M := by
      apply (Finset.card_le_card (Finset.filter_subset_filter _ hstate.stored_subset_created)).trans
      exact (Token.history_label_budget state.created hstate.source_injective x).trans (hdegree x)
    apply TokenGraphStep.exists_step_of_occupied_clearing (Token.data G F N prior)
      Token.source (fun _ => 1) (M : ℝ) state hstate s(u, v) hnew A B M
      (hclear state.stored A B hstate.key_injective hfreq (by omega) (by omega))
      1 (by norm_num) (by intros; rfl) (by simp) hfresh

open Classical in
/-- Run through every original source edge exactly once.  The final natural
potential includes both already emitted batches and surviving tokens. -/
theorem exists_run_of_clearing_available
    (hFG : F ≤ G)
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hN : ∀ u a, a ∈ N u → G.Adj u a)
    (hprior : Disjoint F.edgeFinset prior)
    (M : ℕ) (hM : 3 ≤ M) (hdegree : ∀ v, F.degree v ≤ M)
    (hsupply : ∀ v, 0 < F.degree v →
      64 * M + ((prior ∩ neighborBank v (N v)).card + F.degree v) + 2 ≤ (N v).card)
    (hclear : ClearingAvailable (Token.data G F N prior) M) :
    ∃ state : TokenStore.State (Token G F N prior),
      TokenStore.Run Token.source (Token.data G F N prior).key
        (Token.data G F N prior).resources (TokenPath.GoodBatch (Token.data G F N prior))
        (fun _ => 1) (M : ℝ) TokenStore.State.empty F.edgeFinset.toList state ∧
      TokenStore.Valid Token.source (Token.data G F N prior).key
        (Token.data G F N prior).resources (TokenPath.GoodBatch (Token.data G F N prior))
        (fun _ => 1) (M : ℝ) state ∧
      state.created.image Token.source = F.edgeFinset ∧
      state.created.card = F.edgeFinset.card ∧
      state.emitted.card * M + state.stored.card ≤ F.edgeFinset.card ∧
      state.emitted.card + state.stored.card / M ≤ F.edgeFinset.card / M := by
  classical
  have hnext : TokenStore.CanProcess Token.source (Token.data G F N prior).key
      (Token.data G F N prior).resources (TokenPath.GoodBatch (Token.data G F N prior))
      (fun _ => (1 : ℝ)) (M : ℝ) F.edgeFinset.toList := by
    intro pre e suffix state hsched hstate _ hnew
    have he : e ∈ F.edgeFinset := by
      rw [← Finset.mem_toList, hsched]
      simp
    exact exists_step_of_clearing_available hFG howned hF hN hprior M hM hdegree
      hsupply hclear state hstate e he hnew
  obtain ⟨state, hrun, hvalid, hcover, hcard, _⟩ :=
    TokenStore.exists_run_weighted (source := @Token.source V G F N prior)
      (key := (Token.data G F N prior).key) (resources := (Token.data G F N prior).resources)
      (GoodBatch := TokenPath.GoodBatch (Token.data G F N prior))
      F.edgeFinset.toList F.edgeFinset.nodup_toList (fun _ => (1 : ℝ))
      (by intros; norm_num) hnext
  have hc : state.created.card = F.edgeFinset.card := by simpa using hcard
  have hp : state.emitted.card * M + state.stored.card ≤ F.edgeFinset.card := by
    have h := hvalid.cost_add_stored_le
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc] at h
    exact_mod_cast h
  refine ⟨state, hrun, hvalid, by simpa using hcover, hc, hp, ?_⟩
  rw [← Nat.mul_add_div (by omega : 0 < M)]
  exact Nat.div_le_div_right (by simpa [Nat.mul_comm] using hp)

end ComparableAbsorption30
