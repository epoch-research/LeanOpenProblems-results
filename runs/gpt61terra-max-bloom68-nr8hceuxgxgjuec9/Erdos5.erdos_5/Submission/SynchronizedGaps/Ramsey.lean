import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import Mathlib

/-!
# A finite synchronization lemma for several scale-dependent edge sets

Each `P` represents a scale at which an edge (a prescribed gap) is realized.
If every `k`-vertex subset contains some `P`-edge, iterated two-colour Ramsey
produces one edge belonging to all finitely many predicates.  This checks
only the finite combinatorics, not the prime input.
-/

open Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SynchronizedGaps

/-- A scale succeeds somewhere inside every `k`-element vertex set. -/
def Hits {m : ℕ} (k : ℕ) (P : Finset (Fin m) → Prop)
    (V : Finset (Fin m)) : Prop :=
  ∀ U ⊆ V, U.card = k → ∃ e ⊆ U, e.card = 2 ∧ P e

/-- Explicit but deliberately crude iterated Ramsey bound. -/
def budget (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | r + 1 => Nat.choose (k + budget k r) k

/-- A scale with no `k`-vertex bad clique has a good `t`-clique once
there are at least the stated number of vertices. -/
theorem good_clique_of_hits {m k t : ℕ} (P : Finset (Fin m) → Prop)
    (V : Finset (Fin m)) (hV : Nat.choose (k + t) k ≤ V.card)
    (hhit : Hits k P V) :
    ∃ W ⊆ V, W.card = t ∧ ∀ e ⊆ W, e.card = 2 → P e := by
  classical
  let c : Finset (Fin m) → Bool := fun e => decide (P e)
  have hR : Combinatorics.Diagonal.HasRamseyProperty (Nat.choose (k + t) k) k t :=
    Combinatorics.Diagonal.hasRamseyProperty_choose k t
  rcases hR c V hV with ⟨U, hUV, hUk, hfalse⟩ | ⟨W, hWV, hWt, htrue⟩
  · obtain ⟨e, heU, he2, heP⟩ := hhit U hUV hUk
    have hf := hfalse e heU he2
    simp [c, heP] at hf
  · refine ⟨W, hWV, hWt, ?_⟩
    intro e heW he2
    have ht := htrue e heW he2
    simpa only [c, decide_eq_true_eq] using ht

/-- If each of finitely many scales succeeds in every `k`-subset, one edge
succeeds at every scale.  The edge predicates can be completely unrelated. -/
theorem common_edge_of_finite_hits {m k : ℕ}
    (ps : List (Finset (Fin m) → Prop)) (V : Finset (Fin m))
    (hV : budget k ps.length ≤ V.card)
    (hhit : ∀ P ∈ ps, Hits k P V) :
    ∃ e ⊆ V, e.card = 2 ∧ ∀ P ∈ ps, P e := by
  classical
  induction ps generalizing V with
  | nil =>
      have htwo : 2 ≤ V.card := by simpa [budget] using hV
      obtain ⟨e, heV, he2⟩ := Finset.exists_subset_card_eq htwo
      exact ⟨e, heV, he2, by simp⟩
  | cons P ps ih =>
      have hc : Nat.choose (k + budget k ps.length) k ≤ V.card := by
        simpa [budget] using hV
      have hp : Hits k P V := hhit P (by simp)
      obtain ⟨W, hWV, hWcard, hgood⟩ := good_clique_of_hits P V hc hp
      have htail : ∀ Q ∈ ps, Hits k Q W := by
        intro Q hQ U hUW hUk
        exact hhit Q (by simp [hQ]) U (hUW.trans hWV) hUk
      obtain ⟨e, heW, he2, heall⟩ := ih W (by simp [hWcard]) htail
      refine ⟨e, heW.trans hWV, he2, ?_⟩
      intro Q hQ
      simp only [List.mem_cons] at hQ
      rcases hQ with rfl | hQ
      · exact hgood e heW he2
      · exact heall Q hQ

#print axioms good_clique_of_hits
#print axioms common_edge_of_finite_hits

end SynchronizedGaps
