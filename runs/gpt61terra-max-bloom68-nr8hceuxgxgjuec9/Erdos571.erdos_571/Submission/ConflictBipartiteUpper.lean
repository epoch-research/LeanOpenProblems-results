import Submission.ConflictBicliqueSelection
import Submission.DiameterTwoConflictExtremal

/-!
# A coarse local-conflict-robust bound for every fixed bipartite graph

A sufficiently large ordinary biclique contains a jointly clean copy by
the bounded-fiber selection theorem.  Therefore joint-clean avoidance
implies ordinary biclique avoidance, and Kővári–Sós–Turán gives an explicit
subquadratic exponent.  This is deliberately weaker than the sharp theta
exponent `1+1/k` and does not use global conflict bounds.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ConflictBipartite

open E571CompleteBipartiteUpper E571EdgeConflict E571VertexEdgeConflict
open E571ConflictBiclique E571DiameterTwoConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- If a nonempty bipartite pattern has no jointly clean copy, the host
contains no ordinary copy of the displayed large biclique.  Symmetry of
the relations is not needed for this implication. -/
theorem biclique_free_of_joint_free {m : ℕ} (F : SimpleGraph (Fin m))
    (hm : 0 < m) (hbip : F.IsBipartite) (qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE F) :
    (K (bicliqueSize m qV qE) (bicliqueSize m qV qE)).Free G := by
  intro hc
  obtain ⟨i⟩ := hc
  obtain ⟨col⟩ := hbip
  have hN : budget m qV qE < bicliqueSize m qV qE := by simp [bicliqueSize]
  exact hfree (joint_of_biclique_copy G RV RE F col i hm qV qE hV hE hN)

/-- Explicit polynomial upper bound, uniformly for all finite hosts and
all locally bounded vertex and edge relations. -/
theorem edges_pow_le {m : ℕ} (F : SimpleGraph (Fin m))
    (hm : 0 < m) (hbip : F.IsBipartite) (qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE F) :
    G.edgeFinset.card^(bicliqueSize m qV qE) ≤
      (bicliqueSize m qV qE + (bicliqueSize m qV qE)^2) *
        (Fintype.card V)^(2*bicliqueSize m qV qE-1) := by
  have hK := biclique_free_of_joint_free G RV RE F hm hbip qV qE hV hE hfree
  exact E571CompleteBipartiteUpper.edges_pow_le G _ _ (bicliqueSize_pos m qV qE) hK

/-- The corresponding all-orders real-power bound. -/
theorem edges_le_rpow {m : ℕ} (F : SimpleGraph (Fin m))
    (hm : 0 < m) (hbip : F.IsBipartite) (qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE F) :
    (G.edgeFinset.card : ℝ) ≤
      (bicliqueSize m qV qE + (bicliqueSize m qV qE)^2 : ℕ) *
        (Fintype.card V : ℝ)^(2 - 1/(bicliqueSize m qV qE : ℝ)) := by
  have hK := biclique_free_of_joint_free G RV RE F hm hbip qV qE hV hE hfree
  exact E571CompleteBipartiteUpper.edges_le_rpow G _ _ (bicliqueSize_pos m qV qE) hK

/-- The actual maximum over joint conflicts is bounded by the ordinary
extremal number of one explicit large complete bipartite graph. -/
theorem jointExtremal_le_bicliqueExtremal {m : ℕ} (F : SimpleGraph (Fin m))
    (hm : 0 < m) (hbip : F.IsBipartite) (qV qE n : ℕ) :
    jointExtremal F qV qE n ≤
      SimpleGraph.extremalNumber n (K (bicliqueSize m qV qE) (bicliqueSize m qV qE)) := by
  classical
  change (jointAdmissible F qV qE n).sup (fun G => G.edgeFinset.card) ≤ _
  apply Finset.sup_le
  intro G hG
  obtain ⟨RV, RE, _, _, hV, hE, hfree⟩ := (Finset.mem_filter.mp hG).2
  have hK := biclique_free_of_joint_free G RV RE F hm hbip qV qE hV hE hfree
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber hK
  simpa only [Fintype.card_fin] using h

/-- Every fixed nonempty bipartite pattern has a subquadratic jointly
robust extremal bound, with an explicit but generally nonsharp exponent. -/
theorem jointExtremal_isBigO (m : ℕ) (F : SimpleGraph (Fin m))
    (hm : 0 < m) (hbip : F.IsBipartite) (qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal F qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2 - 1/(bicliqueSize m qV qE : ℝ))) := by
  let N := bicliqueSize m qV qE
  have hdom : (fun n : ℕ => (jointExtremal F qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (K N N) : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have h : (jointExtremal F qV qE n : ℝ) ≤
        (SimpleGraph.extremalNumber n (K N N) : ℝ) := by
      exact_mod_cast jointExtremal_le_bicliqueExtremal F hm hbip qV qE n
    simpa [Real.norm_eq_abs] using h
  exact hdom.trans (E571CompleteBipartiteUpper.extremalNumber_isBigO N N (bicliqueSize_pos m qV qE))

/-- The displayed exponent is genuinely smaller than two. -/
theorem coarse_exponent_lt_two (m qV qE : ℕ) :
    (2 : ℝ) - 1/(bicliqueSize m qV qE : ℝ) < 2 := by
  have hN : (0 : ℝ) < (bicliqueSize m qV qE : ℝ) := by
    exact_mod_cast bicliqueSize_pos m qV qE
  have hfrac : 0 < (1 : ℝ)/(bicliqueSize m qV qE : ℝ) := one_div_pos.mpr hN
  linarith

end E571ConflictBipartite
