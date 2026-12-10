import Submission.AnchorGenerate
import Submission.AnchorBase
import Submission.AnchorIndependent
import Submission.Erdos571Connect
import Submission.LowerGraph

/-! # From the anchored power upper step to a single bipartite witness

The rational generation theorem is applied to templates, not graphs: one template
retains the required bound for *every* positive power. The final lower-bound
connector can therefore choose a sufficiently high power of that same template.
The parameter `k` in `Step` counts the interior vertices of a subdivided edge.
-/

open SimpleGraph Filter
open scoped Asymptotics

namespace Erdos571.Anchor

abbrev Upper {V : Type*} (H : SimpleGraph V) (β : ℝ) : Prop :=
  (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(1+β))

/-- The only combinatorial upper transfer still needed by `conclude`. -/
abbrev Step : Prop :=
  ∀ {R A : Type} [Fintype R] [Fintype A] (T : SimpleGraph (R ⊕ A))
    (c : R ⊕ A → Bool) (k p : ℕ), AnchorGraph.Proper T c →
    (∀ x y : R, ¬ T.Adj (.inl x) (.inl y)) → 0 < p →
    (RootPower.graph T p).Connected → ∀ β : ℝ, 0 ≤ β → β < 1 →
    Upper (RootPower.graph T p) β →
    Upper (RootPower.graph (AnchorGraph.graph T c k) p) (1/((k:ℝ) + 2 - β))

private structure Witness (β : ℚ) where
  R : Type
  A : Type
  finR : Finite R
  finA : Finite A
  r : R
  T : SimpleGraph (R ⊕ A)
  c : R ⊕ A → Bool
  proper : AnchorGraph.Proper T c
  root_ind : ∀ x y : R, ¬ T.Adj (.inl x) (.inl y)
  preconn : T.Preconnected
  free_edge : ∃ a b : A, T.Adj (.inr a) (.inr b)
  pos_edges : 0 < Nat.card T.edgeSet
  ratio : β = 1 - (Nat.card A : ℚ)/(Nat.card T.edgeSet : ℚ)
  powers : ∀ p : ℕ, 0 < p → Upper (RootPower.graph T p) (β : ℝ)

private theorem start : Nonempty (Witness 0) := by
  refine ⟨{ R := Unit, A := Bool, finR := inferInstance, finA := inferInstance, r := (),
            T := AnchorBase.base, c := AnchorBase.color,
            proper := fun {_ _} h => AnchorBase.proper_color h,
            root_ind := AnchorBase.root_independent,
            preconn := fun x y => (AnchorBase.base_reachable x).symm.trans (AnchorBase.base_reachable y),
            free_edge := ⟨false, true, AnchorBase.free_edge⟩, pos_edges := ?_, ratio := ?_, powers := ?_ }⟩
  · rw [AnchorBase.edges]; decide
  · rw [AnchorBase.edges]; norm_num [Nat.card_eq_fintype_card]
  · intro p _; simpa [Upper] using AnchorBase.upper p

private theorem next (step : Step) (n : ℕ) (hn : 1 ≤ n) (β : ℚ) (h0 : 0 ≤ β) (h1 : β < 1)
    (prev : Nonempty (Witness β)) : Nonempty (Witness (1 / ((n : ℚ) + 1 - β))) := by
  classical
  obtain ⟨w⟩ := prev
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let _ : Finite w.R := w.finR
  let _ : Finite w.A := w.finA
  let _ : Fintype w.R := Fintype.ofFinite _
  let _ : Fintype w.A := Fintype.ofFinite _
  let T' := AnchorGraph.graph w.T w.c k
  have hfree := AnchorGraph.natCard_newFree _ _ k w.proper
  have hedges := AnchorGraph.natCard_edges _ _ k w.proper
  refine ⟨{ R := AnchorGraph.NewRoot w.R, A := AnchorGraph.NewFree w.T w.c k,
            finR := inferInstance, finA := inferInstance, r := .inr w.r,
            T := T', c := AnchorGraph.color w.T w.c k,
            proper := AnchorGraph.proper_color _ _ _ w.proper,
            root_ind := Connect.anchored_independent _ _ _ w.root_ind,
            preconn := Connect.anchored_preconnected _ _ _ w.proper w.preconn w.free_edge,
            free_edge := Connect.anchored_free_edge _ _ _ w.proper w.free_edge,
            pos_edges := ?_, ratio := ?_, powers := ?_ }⟩
  · dsimp only [T']; rw [hedges]; have h := w.pos_edges; positivity
  · dsimp only [T']; rw [hfree,hedges]
    conv_lhs => rw [w.ratio]
    simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      (excess_subdivision_eq (Nat.card w.A) (Nat.card w.T.edgeSet) k w.pos_edges).symm
  · intro p hp
    have h := step w.T w.c k p w.proper w.root_ind hp (Orient.rootPower_connected w.preconn w.r hp)
      (β:ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1) (w.powers p hp)
    have he : ((1 / ((k.succ:ℚ) + 1 - β) : ℚ) : ℝ) = 1/((k:ℝ) + 2 - (β:ℝ)) := by
      push_cast; ring
    rw [he]; exact h

/-- A single upper transfer for anchored powers gives exactly the single-graph Spec. -/
theorem conclude (step : Step) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hlo hhi
  obtain ⟨w⟩ := generate start (next step) (α - 1) (by linarith) (by linarith)
  let _ : Finite w.R := w.finR
  let _ : Finite w.A := w.finA
  have hα : α = 2 - (Nat.card w.A : ℚ)/(Nat.card w.T.edgeSet : ℚ) := by linarith [w.ratio]
  have hα' := congrArg (fun x : ℚ => (x : ℝ)) hα
  push_cast at hα'
  refine LowerGraph.realize_of_power_upper (α : ℝ) w.T (AnchorGraph.isBipartite_of_proper w.proper)
    w.root_ind w.pos_edges hα' ?_
  intro H
  refine ⟨H+1, by omega, ?_⟩
  simpa [Upper] using w.powers (H+1) (by omega)

end Erdos571.Anchor
