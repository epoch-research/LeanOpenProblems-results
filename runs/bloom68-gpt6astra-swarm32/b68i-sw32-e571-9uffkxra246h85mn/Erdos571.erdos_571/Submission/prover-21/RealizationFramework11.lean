import FormalConjecturesUtil
import Submission.RootedPower
import Submission.BalancedUnion
import Submission.Helpers3
import Submission.AnchoredExponentClosure
import Submission.BaseRooted11

/-! Final realization interface for the anchored-subdivision approach.
All inputs are explicit theorem hypotheses, not axioms. -/

open Filter SimpleGraph Asymptotics Finset
open scoped Classical

namespace Erdos571.RealizationFramework11

structure RootedBipartiteData where
  Left : Type
  Right : Type
  [instLeft : Fintype Left]
  [instRight : Fintype Right]
  [instDecLeft : DecidableEq Left]
  [instDecRight : DecidableEq Right]
  graph : SimpleGraph (Left ⊕ Right)
  [instAdj : DecidableRel graph.Adj]
  roots : Finset (Left ⊕ Right)
  no_left : ∀ a b : Left, ¬graph.Adj (.inl a) (.inl b)
  no_right : ∀ a b : Right, ¬graph.Adj (.inr a) (.inr b)
  connected : graph.Connected
  no_isolated : ∀ v, ∃ w, graph.Adj v w
  roots_nonempty : roots.Nonempty
  roots_independent : graph.IsIndepSet (roots : Set (Left ⊕ Right))
  left_nonroot : ∃ a : Left, Sum.inl a ∉ roots
  right_nonroot : ∃ b : Right, Sum.inr b ∉ roots
  a_pos : 0 < (univ \ roots).card
  a_le_b : (univ \ roots).card ≤ graph.edgeFinset.card
  balanced : BalancedUnion.HasDensity (univ \ roots).card graph.edgeFinset.card
    roots univ graph.edgeFinset

attribute [instance] RootedBipartiteData.instLeft RootedBipartiteData.instRight
  RootedBipartiteData.instDecLeft RootedBipartiteData.instDecRight RootedBipartiteData.instAdj

namespace RootedBipartiteData

abbrev Vertex (D : RootedBipartiteData) := D.Left ⊕ D.Right
noncomputable def a (D : RootedBipartiteData) : ℕ := (univ \ D.roots).card
noncomputable def b (D : RootedBipartiteData) : ℕ := D.graph.edgeFinset.card
noncomputable def exponent (D : RootedBipartiteData) : ℚ := 2 - (D.a : ℚ) / D.b
noncomputable def power (D : RootedBipartiteData) (t : ℕ) :=
  RootedPower.graph D.graph (D.roots : Set D.Vertex) (Fin t)

def HasUpper (D : RootedBipartiteData) : Prop :=
  ∀ᶠ t : ℕ in atTop,
    IsBigO atTop (fun n : ℕ => (extremalNumber n (D.power t) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (D.exponent : ℝ))

def HasLower (D : RootedBipartiteData) : Prop :=
  ∀ᶠ t : ℕ in atTop,
    IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (D.exponent : ℝ))
      (fun n : ℕ => (extremalNumber n (D.power t) : ℝ))

theorem b_pos (D : RootedBipartiteData) : 0 < D.b :=
  lt_of_lt_of_le D.a_pos D.a_le_b

theorem exponent_bounds (D : RootedBipartiteData) : 1 ≤ D.exponent ∧ D.exponent < 2 := by
  have ha : (0 : ℚ) < D.a := by exact_mod_cast D.a_pos
  have hb : (0 : ℚ) < D.b := by exact_mod_cast D.b_pos
  have hab : (D.a : ℚ) ≤ D.b := by exact_mod_cast D.a_le_b
  have hp : 0 < (D.a : ℚ) / D.b := div_pos ha hb
  have hq : (D.a : ℚ) / D.b ≤ 1 := (div_le_one hb).mpr hab
  dsimp [exponent]
  constructor <;> linarith

theorem bipartite (D : RootedBipartiteData) : D.graph.IsBipartite := by
  have hb : (completeBipartiteGraph D.Left D.Right).IsBipartite := by
    simpa using (SimpleGraph.CompleteBipartiteGraph.bicoloring D.Left D.Right).colorable
  apply SimpleGraph.Colorable.mono_left ?_ hb
  intro u v h
  cases u with
  | inl a =>
    cases v with
    | inl b => exact (D.no_left a b h).elim
    | inr b => simp
  | inr a =>
    cases v with
    | inl b => simp
    | inr b => exact (D.no_right a b h).elim

theorem power_bipartite (D : RootedBipartiteData) (t : ℕ) : (D.power t).IsBipartite :=
  RootedPower.isBipartite D.bipartite _ _

theorem finite_witness (D : RootedBipartiteData) (hu : D.HasUpper) (hl : D.HasLower) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (D.exponent : ℝ)) := by
  obtain ⟨t, htu, htl⟩ := (hu.and hl).exists
  exact Erdos571.finite_witness_to_fin (D.power t) (D.exponent : ℝ)
    (D.power_bipartite t) ⟨htu, htl⟩

end RootedBipartiteData

noncomputable def base : RootedBipartiteData where
  Left := Bool
  Right := Unit
  graph := BaseRooted11.graph
  roots := BaseRooted11.roots
  no_left := BaseRooted11.no_left_edges
  no_right := BaseRooted11.no_right_edges
  connected := BaseRooted11.connected
  no_isolated := BaseRooted11.no_isolated
  roots_nonempty := BaseRooted11.roots_nonempty
  roots_independent := BaseRooted11.roots_independent
  left_nonroot := BaseRooted11.left_nonroot
  right_nonroot := BaseRooted11.right_nonroot
  a_pos := by rw [BaseRooted11.nonroot_card]; norm_num
  a_le_b := by rw [BaseRooted11.nonroot_card, BaseRooted11.edge_card]
  balanced := by
    rw [BaseRooted11.nonroot_card, BaseRooted11.edge_card]
    exact BaseRooted11.balanced

@[simp] theorem base_exponent : base.exponent = 1 := by
  change 2 - (((univ \ BaseRooted11.roots).card : ℕ) : ℚ) /
    (BaseRooted11.graph.edgeFinset.card : ℚ) = 1
  rw [BaseRooted11.nonroot_card, BaseRooted11.edge_card]
  norm_num

theorem rational_exponents_of_balanced_bounds
    (hbase : base.HasUpper)
    (hlower : ∀ D : RootedBipartiteData, D.HasLower)
    (hstep : ∀ D : RootedBipartiteData, D.HasUpper → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∃ E : RootedBipartiteData,
        E.exponent = 1 + 1 / ((ℓ : ℚ) + 2 - D.exponent) ∧ E.HasUpper) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  have hreal : ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ D : RootedBipartiteData, D.exponent = α ∧ D.HasUpper := by
    apply Erdos571.rational_exponents_of_anchored_closures
      (fun α => ∃ D : RootedBipartiteData, D.exponent = α ∧ D.HasUpper)
    · exact ⟨base, base_exponent, hbase⟩
    · intro ℓ hℓ α _ _ hα
      obtain ⟨D, hD, hu⟩ := hα
      obtain ⟨E, hE, hEu⟩ := hstep D hu ℓ hℓ
      refine ⟨E, ?_, hEu⟩
      simpa only [hD] using hE
  intro α hα1 hα2
  obtain ⟨D, hD, hu⟩ := hreal α hα1 hα2
  simpa only [hD] using D.finite_witness hu (hlower D)

end Erdos571.RealizationFramework11

