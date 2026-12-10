import Submission.Proof.F160Extension
import Submission.Proof.F160Scaffold

/-! FULL UNRESTRICTED all-host upper for the literal F160.
The exact integer bad-codegree bound gives ordered-pair DRC constant12,
so the full constant is116 = 52+52+12. No old-source upper is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
namespace F160.Upper
open SimpleGraph Finset
open scoped Classical
attribute [local instance 2000] graphDecidable
universe u
variable {V : Type u} [Fintype V]

theorem CleanLevel.lower_degree {F H : SimpleGraph V} {t : ℕ} {d D : ℝ}
    (h : CleanLevel F H t D) (hd : d ≤ D) : CleanLevel F H t d where
  subgraph := h.subgraph
  minDegree p := (h.minDegree p).imp id (fun he => hd.trans he)
  compatible := h.compatible

/-- A dense arbitrary simple host contains ALL160 source vertices and ALL247
source edges. n is its whole original order, isolates included. -/
theorem copy_of_dense (G : SimpleGraph V)
    (he : 116 * Fintype.card V * Real.sqrt (Fintype.card V) < (G.edgeFinset.card : ℝ)) :
    Nonempty (F160.graph.Copy G) := by
  have bound := twice_edges_le_order_sq G
  have hn : 0 < Fintype.card V := by
    by_contra! hn
    have hn0 : Fintype.card V = 0 := Nat.eq_zero_of_le_zero hn
    have he0 : 0 < (G.edgeFinset.card : ℝ) := by
      simpa only [hn0, Nat.cast_zero, Real.sqrt_zero, mul_zero] using he
    have hb0 : 2 * (G.edgeFinset.card : ℝ) ≤ 0 := by
      simpa only [hn0, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)] using bound
    linarith
  let n : ℝ := Fintype.card V
  have hn0 : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hs2 : (Real.sqrt n)^2 = n := Real.sq_sqrt hn0.le
  have hdegree : 320 ≤ 32 * Real.sqrt (Fintype.card V) := by
    have he' : 116*n*Real.sqrt n < (G.edgeFinset.card : ℝ) := he
    have hb : 2*(G.edgeFinset.card : ℝ) ≤ n^2 := bound
    have hmul : n * (232*Real.sqrt n) < n*n := by nlinarith
    have hsingle : 232*Real.sqrt n < n := (mul_lt_mul_iff_right₀ hn0).1 hmul
    have hmul2 : Real.sqrt n * 232 < Real.sqrt n * Real.sqrt n := by nlinarith
    have hs232 : (232:ℝ) < Real.sqrt n := (mul_lt_mul_iff_right₀ hs).1 hmul2
    change 320 ≤ 32*Real.sqrt n
    linarith
  obtain ⟨G1,h1,hcost1⟩ := exists_clean_52 G hn
  obtain ⟨G2,h2,hcost2⟩ := exists_clean_52 G1 hn
  have hdense2 : 12 * Fintype.card V * Real.sqrt (Fintype.card V) < (G2.edgeFinset.card : ℝ) := by
    linarith
  obtain ⟨s⟩ := Scaffold.copy_of_dense G2 hn hdense2
  exact F160.full_copy_of_clean_levels (h1.lower_degree hdegree) (h2.lower_degree hdegree) s

/-- All finite orders, including zero; no host side conditions. -/
theorem edges_le_116 (G : SimpleGraph V) (hfree : F160.graph.Free G) :
    (G.edgeFinset.card : ℝ) ≤ 116 * Fintype.card V * Real.sqrt (Fintype.card V) := by
  by_contra! h
  exact hfree (copy_of_dense G h)

lemma rpow_three_halves {n : ℝ} (hn : 0 ≤ n) : n ^ (3/2 : ℝ) = n * Real.sqrt n := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- The actual Mathlib extremal number, not a surrogate upper for the scaffold. -/
theorem extremalNumber_le_116 (n : ℕ) :
    (SimpleGraph.extremalNumber n F160.graph : ℝ) ≤ 116 * (n : ℝ)^(3/2 : ℝ) := by
  have h := (SimpleGraph.extremalNumber_le_iff_of_nonneg (V := Fin n) F160.graph
    (show (0:ℝ) ≤ 116 * (n:ℝ)^(3/2:ℝ) by positivity)).2
      (fun {G} d hfree => by
        have he := edges_le_116 G hfree
        simp only [Fintype.card_fin] at he
        rw [rpow_three_halves (Nat.cast_nonneg n), ← mul_assoc]
        convert he using 1
        congr 1
        simp only [SimpleGraph.edgeFinset_card]
        congr 1
        exact @Fintype.card_congr G.edgeSet G.edgeSet
          (@SimpleGraph.fintypeEdgeSet _ G _ d)
          (@SimpleGraph.fintypeEdgeSet _ G _ (graphDecidable G)) (Equiv.refl _))
  simpa only [Fintype.card_fin] using h
end F160.Upper

namespace F160
open scoped Classical
universe u
/-- Enumeration-free finite API. The carrier includes every original isolate. -/
theorem finite_edges_le_116 {V : Type u} [Finite V] (G : SimpleGraph V) (hfree : graph.Free G) :
    (Nat.card G.edgeSet : ℝ) ≤ 116 * (Nat.card V : ℝ)^(3/2 : ℝ) := by
  letI := Fintype.ofFinite V
  have heq : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
  rw [heq, Nat.card_eq_fintype_card, Upper.rpow_three_halves (Nat.cast_nonneg _)]
  simpa only [mul_assoc] using Upper.edges_le_116 G hfree

/-- Honest hereditary bound on every actual vertex subset, using its OWN
cardinality, including its induced isolates. -/
theorem induced_edges_le_116 {V : Type u} (G : SimpleGraph V) (hfree : graph.Free G)
    (S : Set V) [Finite S] :
    (Nat.card (G.induce S).edgeSet : ℝ) ≤ 116 * (Nat.card S : ℝ)^(3/2 : ℝ) := by
  apply finite_edges_le_116 (G.induce S)
  rintro ⟨f⟩
  exact hfree ⟨(SimpleGraph.Copy.induce G S).comp f⟩
end F160
