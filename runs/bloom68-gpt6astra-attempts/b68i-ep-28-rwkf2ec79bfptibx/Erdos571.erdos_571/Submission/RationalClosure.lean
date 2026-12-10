import Submission.RationalClosureArithmetic
import Submission.Graph.SeedUpper
import Submission.Graph.AlgebraicLower

/-!
# Parameterized assembly of the rational-exponent realization theorem

This module introduces no axioms. `UpperTransfer` and `LowerRealization` are
explicit propositions, supplied as arguments to the final theorem. The former
is the connected two-hub transfer; the latter is the existence of a positive
rooted power with the balanced-density lower bound. The already proved
polynomial-certificate lower theorem gives `lowerRealization_of_certificates`.

The unconditional parts are the seed upper bound, the finite constructor and
its power containment, and the ceiling continued-fraction induction. In
particular, the endpoint exponent `1` is included by the same seed and lower
contract; it needs no additional hypothesis or special endpoint theorem.
-/

noncomputable section

namespace Erdos571Proof

open SimpleGraph Filter Asymptotics

/-- An upper bound passes to every ordinarily contained forbidden graph. -/
theorem Upper.of_isContained {U V : Type*} {H : SimpleGraph U} {J : SimpleGraph V}
    {r : ℝ} (hupper : Upper J r) (hcopy : H.IsContained J) : Upper H r := by
  have hdom : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
      (fun n : ℕ => (extremalNumber n J : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    simp only [Real.norm_natCast]
    exact_mod_cast hcopy.extremalNumber_le (n := n)
  exact hdom.trans hupper

namespace RationalClosure

/-- The only upper-bound input to the rational closure. Vertex types are finite
Type-0 types, which include all the rooted powers used in this module. -/
def UpperTransfer : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V), J.Connected →
    ∀ (c : J.Coloring (Fin 2)) (k : ℕ), 1 ≤ k →
      ∀ x : ℝ, 0 ≤ x → x < 1 → Upper J (1 + x) →
        Upper (B J c k) (1 + 1 / ((k : ℝ) + 1 - x))

/-- The only lower-bound input to the final assembly. A single positive power
suffices; no uniformity in the power is required. -/
def LowerRealization : Prop :=
  ∀ F : RootedGraph, F.Balanced → 0 < F.roots → 0 < F.nonroots →
    F.nonroots ≤ F.edges → F.graph.Connected → F.BothColors →
      ∃ t : ℕ, 1 ≤ t ∧ Lower (F.power t) (2 - (F.nonroots : ℝ) / (F.edges : ℝ))

/-- The certificate-existence theorem is an ordinary parameter. All remaining
lower-bound work is supplied by `lower_power_of_polynomial_certificate`. -/
theorem lowerRealization_of_certificates
    (hcert : ∀ F : RootedGraph, F.Balanced → 0 < F.roots → 0 < F.nonroots →
      F.nonroots ≤ F.edges → F.graph.Connected → F.BothColors →
        ∃ t : ℕ, 1 ≤ t ∧ HasPolynomialCertificate (F.power t) F.nonroots F.edges) :
    LowerRealization := by
  intro F hbal hr ha hab hconn hcolors
  obtain ⟨t, ht, hc⟩ := hcert F hbal hr ha hab hconn hcolors
  exact ⟨t, ht, F.lower_power_of_polynomial_certificate hconn hcolors hr
    (by omega) hab (lt_of_lt_of_le ha hab) hc⟩

/-- All the data and invariant proofs carried through the rational induction.
The specified coloring and independence of roots are built into `RootedGraph`. -/
structure RootedRealization (x : ℚ) where
  F : RootedGraph
  connected : F.graph.Connected
  balanced : F.Balanced
  bothColors : F.BothColors
  roots_pos : 0 < F.roots
  nonroots_pos : 0 < F.nonroots
  nonroots_le_edges : F.nonroots ≤ F.edges
  ratio : x = 1 - (F.nonroots : ℚ) / (F.edges : ℚ)
  upper : ∀ t : ℕ, 1 ≤ t → Upper (F.power t) (1 + (x : ℝ))

namespace RootedRealization

variable {x : ℚ}

theorem edges_pos (D : RootedRealization x) : 0 < D.F.edges :=
  lt_of_lt_of_le D.nonroots_pos D.nonroots_le_edges

/-- The interval invariant follows from the graph counts. -/
theorem nonneg (D : RootedRealization x) : 0 ≤ x := by
  rw [D.ratio]
  apply sub_nonneg.mpr
  apply (div_le_one (by exact_mod_cast D.edges_pos : (0 : ℚ) < D.F.edges)).mpr
  exact_mod_cast D.nonroots_le_edges

theorem lt_one (D : RootedRealization x) : x < 1 := by
  rw [D.ratio]
  have h : (0 : ℚ) < (D.F.nonroots : ℚ) / (D.F.edges : ℚ) :=
    div_pos (by exact_mod_cast D.nonroots_pos) (by exact_mod_cast D.edges_pos)
  linarith

/-- Compatibility between the rational target and the real balanced-density
exponent used by the lower-bound interface. -/
theorem exponent_eq (D : RootedRealization x) :
    1 + (x : ℝ) = 2 - (D.F.nonroots : ℝ) / (D.F.edges : ℝ) := by
  have h : (x : ℝ) = 1 - (D.F.nonroots : ℝ) / (D.F.edges : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun q : ℚ => (q : ℝ)) D.ratio
  linarith

/-- The endpoint-rooted length-two path realizes the induction seed `x = 0`. -/
def seed : RootedRealization 0 where
  F := RootedGraph.seed
  connected := RootedGraph.seed_connected
  balanced := RootedGraph.seed_balanced
  bothColors := RootedGraph.seed_bothColors
  roots_pos := by decide
  nonroots_pos := by decide
  nonroots_le_edges := by simp
  ratio := by simp
  upper := by
    intro t _
    simpa using RootedGraph.seed_power_upper t

/-- Exact density change, using the proved integer counts of `A_k`. -/
theorem transform_ratio (D : RootedRealization x) {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℚ) + 1 - x) =
      1 - ((D.F.A k).nonroots : ℚ) / ((D.F.A k).edges : ℚ) := by
  have hb : (D.F.edges : ℚ) ≠ 0 := by exact_mod_cast D.edges_pos.ne'
  have hkQ : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hbQ : (0 : ℚ) < D.F.edges := by exact_mod_cast D.edges_pos
  have haQ : (0 : ℚ) < D.F.nonroots := by exact_mod_cast D.nonroots_pos
  have hnew : (D.F.nonroots : ℚ) + (k : ℚ) * D.F.edges ≠ 0 := by positivity
  have hden : (k : ℚ) + 1 - (1 - (D.F.nonroots : ℚ) / D.F.edges) =
      ((D.F.nonroots : ℚ) + (k : ℚ) * D.F.edges) / D.F.edges := by
    field_simp
    ring
  conv_lhs => rw [D.ratio, hden]
  rw [D.F.A_nonroots, D.F.A_edges hk]
  push_cast
  rw [Nat.cast_sub hk]
  field_simp [hb, hnew]
  ring

/-- The finite constructor preserves all invariant data; its upper bound uses
only the designated transfer and the already proved ordinary power containment. -/
def transform (D : RootedRealization x) (htransfer : UpperTransfer)
    (k : ℕ) (hk : 1 ≤ k) : RootedRealization (1 / ((k : ℚ) + 1 - x)) where
  F := D.F.A k
  connected := D.F.A_connected k D.connected D.bothColors
  balanced := D.F.A_balanced k D.balanced
  bothColors := D.F.A_bothColors k D.connected D.bothColors
  roots_pos := by rw [RootedGraph.A_roots]; omega
  nonroots_pos := D.F.A_nonroots_pos k D.bothColors
  nonroots_le_edges := D.F.A_nonroots_le_edges hk
  ratio := D.transform_ratio hk
  upper := by
    intro t ht
    have hu := htransfer (D.F.PowerVertex t) (D.F.power t)
      (D.F.power_connected D.connected D.roots_pos (by omega))
      (D.F.powerColoring t) k hk (x : ℝ)
      (by exact_mod_cast D.nonneg) (by exact_mod_cast D.lt_one) (D.upper t ht)
    have hA := hu.of_isContained (D.F.A_power_isContained_B k t)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast]
      using hA

/-- Choose one positive power with both estimates, and relabel it to `Fin q`.
The output is one graph, not a forbidden family. -/
theorem exists_fin_graph (D : RootedRealization x) (hlower : LowerRealization) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ))) := by
  obtain ⟨t, ht, hl⟩ := hlower D.F D.balanced D.roots_pos D.nonroots_pos
    D.nonroots_le_edges D.connected D.bothColors
  rw [← D.exponent_eq] at hl
  let e := (D.F.power t).overFinIso (D.F.card_powerVertex t)
  refine ⟨D.F.roots + t * D.F.nonroots,
    (D.F.power t).overFin (D.F.card_powerVertex t), ?_, ?_, ?_⟩
  · exact ⟨(D.F.powerColoring t).comp e.symm.toHom⟩
  · exact (D.upper t ht).congr_left (fun n => by
      exact_mod_cast extremalNumber_congr_right (n := n) e)
  · exact hl.congr_right (fun n => by
      exact_mod_cast extremalNumber_congr_right (n := n) e)

end RootedRealization

/-- Every rational target in `[0,1)` has valid rooted realization data, provided
only that the two-hub upper transfer holds. -/
theorem exists_rooted_realization (htransfer : UpperTransfer)
    (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) : Nonempty (RootedRealization x) := by
  apply rational_ceiling_induction (fun y => Nonempty (RootedRealization y))
    ⟨RootedRealization.seed⟩ ?_ x hx0 hx1
  intro y _ _ k hk ⟨D⟩
  exact ⟨D.transform htransfer k hk⟩

/-- Exact specification-shaped conclusion, with just the designated upper and
lower inputs as explicit theorem parameters. No reference to the conjecture or
to `Submission.Spec` is used. -/
theorem erdos_571_of_transfer_and_lower
    (htransfer : UpperTransfer) (hlower : LowerRealization) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα0 hα1
  obtain ⟨D⟩ := exists_rooted_realization htransfer (α - 1) (by linarith) (by linarith)
  have he : 1 + ((α - 1 : ℚ) : ℝ) = (α : ℝ) := by push_cast; ring
  simpa only [he] using D.exists_fin_graph hlower

end RationalClosure
end Erdos571Proof
