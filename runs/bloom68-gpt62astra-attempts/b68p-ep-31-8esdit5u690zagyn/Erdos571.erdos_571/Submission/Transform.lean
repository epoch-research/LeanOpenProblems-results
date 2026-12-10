import Submission.TransformAux
import Submission.TransformCore
import Submission.TransformLift

/-! # Ordinary extremal-number interface for two-hub lifting

`Pattern.web_transfer` is the interface for the upper recursion. A full web
lifts without any connectivity hypothesis. For the other alternative, a copy
of the old power in the ordinary, unordered terminal-pair graph lifts as soon
as all private vertices belong to a common component (`Pattern.HasCore`).
The latter invariant holds for `Pattern.rootedEdge` and is preserved by
`Pattern.HasCore.transform`. No monochromatic-side condition is imposed on
isolated roots: they retain their distinct terminal images, which are already
off the two hubs and every path interior. The extremal bound is evaluated at
the *actual* number of terminals; no monotonicity with isolates is needed. -/
namespace Erdos571.Work.Pattern
open SimpleGraph Function
variable {U : Type} {G : SimpleGraph U} {k t : ℕ} {P : Pattern} {w : Web G k}

private theorem agreement_step {a b c d : Bool} (h : a ≠ b) (h' : c ≠ d) : (a = c ↔ b = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Two proper two-colorings agree everywhere on a component or nowhere on it. -/
private theorem agreement_iff (f : Copy (P.graph t) w.auxGraph) {a b : P.V t}
    (h : (P.graph t).Reachable a b) : P.col a = w.sideOf (f a) ↔ P.col b = w.sideOf (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons he _ ih => exact (agreement_step (P.col_ne_of_adj he) (w.sideOf_ne_of_adj (f.toHom.map_adj he))).trans ih

/-- An ordinary auxiliary copy admits a consistent placement, possibly after
reversing the entire web. Only the common component needs to be oriented. -/
theorem placement_of_aux_copy (hc : P.HasCore t) (f : Copy (P.graph t) w.auxGraph) :
    Nonempty (w.Placement P t) ∨ Nonempty (w.flip.Placement P t) := by
  obtain ⟨r,hr⟩ := hc
  let F : P.V t ↪ U := ⟨fun z => (f z).val,fun _ _ h => f.injective (Subtype.ext h)⟩
  by_cases h : P.col r = w.sideOf (f r)
  · have side {z} (hz : (P.graph t).Reachable r z) : w.sideOf (f z) = P.col z := ((agreement_iff f hz).mp h).symm
    refine Or.inl ⟨⟨F,fun z => (f z).prop,?_,?_⟩⟩
    · intro j a; exact (w.sideOf_eq_iff ..).mp (side (hr j a))
    · intro j i
      exact w.pair_of_aux_adj (f.toHom.map_adj (P.graph_edge j i))
        ((side (P.reachable_ends hr j i).1).trans (by simp [P.hx]))
  · have side {z} (hz : (P.graph t).Reachable r z) : w.sideOf (f z) = !(P.col z) :=
      Bool.eq_not_of_ne (fun e => h ((agreement_iff f hz).mpr e.symm))
    refine Or.inr ⟨⟨F,fun z => w.terminals_flip ▸ (f z).prop,?_,?_⟩⟩
    · intro j a; rw [Web.side_flip]; exact (w.sideOf_eq_iff ..).mp (side (hr j a))
    · intro j i
      apply w.mem_flip_pairs.mpr
      exact w.swap_pair_of_aux_adj (f.toHom.map_adj (P.graph_edge j i))
        ((side (P.reachable_ends hr j i).1).trans (by simp [P.hx]))

theorem transform_isContained_of_aux (hc : P.HasCore t) (hf : P.graph t ⊑ w.auxGraph) :
    (P.transform k).graph t ⊑ G := by
  obtain ⟨f⟩ := hf
  rcases placement_of_aux_copy hc f with hg | hg <;> exact hg.map Web.Placement.lift

theorem aux_free_of_transform_free (hc : P.HasCore t) (w : Web G k) (hf : ((P.transform k).graph t).Free G) :
    (P.graph t).Free w.auxGraph := fun h => hf (transform_isContained_of_aux hc h)

/-- A transformed-power-free host bounds the number of web pairs by an
**ordinary** extremal number, including when the old power has isolated roots. -/
theorem pairs_card_le_extremalNumber (hc : P.HasCore t) (w : Web G k) (hf : ((P.transform k).graph t).Free G) :
    w.pairs.card ≤ extremalNumber w.terminals.card (P.graph t) := by
  classical
  simpa only [Web.card_aux_edges,Fintype.card_coe] using card_edgeFinset_le_extremalNumber (aux_free_of_transform_free hc w hf)

/-- Packaged interface for `web_dichotomy`: the positive threshold is independent
of `k`, the host, and its degree bounds. In a free host, the full alternative is
impossible; the other alternative counts at most `ex(m, P.graph t)` pairs for
some `m ≤ 2 * G.maxDegree`. -/
theorem web_transfer (hc : P.HasCore t) :
    ∃ s : ℕ, 0 < s ∧ ∀ (k : ℕ) (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
      (w : Web G k), ((P.transform k).graph t).Free G →
        ¬ w.Full s ∧ ∃ m ≤ 2 * G.maxDegree, w.pairs.card ≤ extremalNumber m (P.graph t) := by
  refine ⟨P.fullSize t,P.fullSize_pos t,?_⟩
  intro k U _ G _ w hf
  exact ⟨fun hw => hf (P.transform_isContained_of_full t w hw),w.terminals.card,w.card_aux_le,
    pairs_card_le_extremalNumber hc w hf⟩

end Erdos571.Work.Pattern
