import Submission.ConflictTreeUpper
import Submission.DiameterTwoConflictExtremal
import Submission.Linear

/-!
# Linear joint- and edge-robust extremal bounds for every finite tree

Unlike the diameter-two transfer, the tree result does not assume a prior
edge-conflict-robust estimate.  Both conflict relations are only locally
bounded, and the maxima quantify over every admissible relation.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ConflictTree

open E571EdgeConflict E571VertexEdgeConflict E571DiameterTwoConflict

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (T : SimpleGraph W)

/-- Actual joint-robust extremal maximum for any finite tree is linear. -/
theorem jointExtremal_le_linear (htree : T.IsTree) (qV qE n : ℕ) :
    jointExtremal T qV qE n ≤ (Fintype.card W * (1+qV+qE)) * n := by
  classical
  change (jointAdmissible T qV qE n).sup (fun G => G.edgeFinset.card) ≤ _
  apply Finset.sup_le
  intro G hG
  obtain ⟨RV, RE, hsymV, hsymE, hV, hE, hfree⟩ := (Finset.mem_filter.mp hG).2
  have h := edges_le_of_joint_tree_free G RV RE qV qE hsymV hsymE hV hE W T htree hfree
  simpa only [Fintype.card_fin] using h

/-- Edge-only robust tree avoidance is a special case of joint avoidance. -/
theorem edgeExtremal_le_linear (htree : T.IsTree) (qE n : ℕ) :
    edgeExtremal T qE n ≤ (Fintype.card W * (1+qE)) * n := by
  have h := (edgeExtremal_le_jointExtremal T 0 qE n).trans
    (jointExtremal_le_linear T htree 0 qE n)
  simpa only [add_zero] using h

/-- The simultaneous robust extremal number of every fixed finite tree is
`O(n)`. -/
theorem jointExtremal_isBigO_linear (htree : T.IsTree) (qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal T qV qE n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound ((Fintype.card W * (1+qV+qE) : ℕ) : ℝ)
  filter_upwards [] with n
  have h₁ : (0 : ℝ) ≤ (jointExtremal T qV qE n : ℝ) := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hbound : (jointExtremal T qV qE n : ℝ) ≤
      ((Fintype.card W * (1+qV+qE) : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast jointExtremal_le_linear T htree qV qE n
  simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂] using hbound

/-- The edge-only robust extremal number of every fixed finite tree is
`O(n)`. -/
theorem edgeExtremal_isBigO_linear (htree : T.IsTree) (qE : ℕ) :
    (fun n : ℕ => (edgeExtremal T qE n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound ((Fintype.card W * (1+qE) : ℕ) : ℝ)
  filter_upwards [] with n
  have h₁ : (0 : ℝ) ≤ (edgeExtremal T qE n : ℝ) := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hbound : (edgeExtremal T qE n : ℝ) ≤
      ((Fintype.card W * (1+qE) : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast edgeExtremal_le_linear T htree qE n
  simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂] using hbound

/-- Every real power with exponent at least one dominates the linear
function at all natural orders. -/
theorem linear_isBigO_rpow (a : ℝ) (ha : 1 ≤ a) :
    (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^a) := by
  apply Asymptotics.isBigO_of_le
  intro n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ (n : ℝ)^a := Real.rpow_nonneg hn0 _
  have hle : (n : ℝ) ≤ (n : ℝ)^a := by
    by_cases hn : n = 0
    · have hane : a ≠ 0 := by linarith
      simp [hn, Real.zero_rpow hane]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 ha
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn0, abs_of_nonneg hp0] using hle

/-- The linear tree bound implies every larger real-power bound. -/
theorem jointExtremal_isBigO_rpow (htree : T.IsTree) (qV qE : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    (fun n : ℕ => (jointExtremal T qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^a) :=
  (jointExtremal_isBigO_linear T htree qV qE).trans (linear_isBigO_rpow a ha)

/-- Any pattern containing the three-vertex path has at least `floor(n/2)`
edge-robust extremal edges, by the ordinary matching construction. -/
theorem div_two_le_edgeExtremal (hH : LinearWitness.H.IsContained T) (qE n : ℕ) :
    n/2 ≤ edgeExtremal T qE n := by
  calc
    n/2 = SimpleGraph.extremalNumber n LinearWitness.H := (LinearWitness.exact_ex n).symm
    _ ≤ SimpleGraph.extremalNumber n T := hH.extremalNumber_le
    _ ≤ edgeExtremal T qE n := ordinaryExtremal_le_edgeExtremal T qE n

/-- The same lower bound holds when both kinds of conflict are allowed. -/
theorem div_two_le_jointExtremal (hH : LinearWitness.H.IsContained T) (qV qE n : ℕ) :
    n/2 ≤ jointExtremal T qV qE n :=
  (div_two_le_edgeExtremal T hH qE n).trans (edgeExtremal_le_jointExtremal T qV qE n)

/-- Every finite tree containing a three-vertex path has sharp linear
edge-conflict-robust extremal growth. -/
theorem edgeExtremal_isTheta_linear (htree : T.IsTree) (hH : LinearWitness.H.IsContained T)
    (qE : ℕ) :
    (fun n : ℕ => (edgeExtremal T qE n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  constructor
  · exact edgeExtremal_isBigO_linear T htree qE
  · have hmono : (fun n : ℕ => (SimpleGraph.extremalNumber n LinearWitness.H : ℝ)) =O[atTop]
        (fun n : ℕ => (edgeExtremal T qE n : ℝ)) := by
      apply Asymptotics.isBigO_of_le
      intro n
      have hnat : SimpleGraph.extremalNumber n LinearWitness.H ≤ edgeExtremal T qE n :=
        hH.extremalNumber_le.trans (ordinaryExtremal_le_edgeExtremal T qE n)
      have hreal : (SimpleGraph.extremalNumber n LinearWitness.H : ℝ) ≤
          (edgeExtremal T qE n : ℝ) := by exact_mod_cast hnat
      simpa [Real.norm_eq_abs] using hreal
    exact LinearWitness.linear_theta.2.trans hmono

/-- The same sharp linear order holds with simultaneous vertex and edge
conflicts. -/
theorem jointExtremal_isTheta_linear (htree : T.IsTree) (hH : LinearWitness.H.IsContained T)
    (qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal T qV qE n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  constructor
  · exact jointExtremal_isBigO_linear T htree qV qE
  · have hmono : (fun n : ℕ => (edgeExtremal T qE n : ℝ)) =O[atTop]
        (fun n : ℕ => (jointExtremal T qV qE n : ℝ)) := by
      apply Asymptotics.isBigO_of_le
      intro n
      have hreal : (edgeExtremal T qE n : ℝ) ≤ (jointExtremal T qV qE n : ℝ) := by
        exact_mod_cast edgeExtremal_le_jointExtremal T qV qE n
      simpa [Real.norm_eq_abs] using hreal
    exact (edgeExtremal_isTheta_linear T htree hH qE).2.trans hmono

/-- A finite tree on at least three vertices contains the three-vertex
path: if all degrees were at most one, the handshaking and tree edge
identities would contradict its order. -/
theorem threePath_contained_of_tree_card_ge_three (htree : T.IsTree)
    (hcard : 3 ≤ Fintype.card W) : LinearWitness.H.IsContained T := by
  classical
  by_contra hfree
  have hdeg : ∀ v, T.degree v ≤ 1 :=
    (LinearWitness.H_free_iff_degree_le_one T).mp hfree
  have hsum : (∑ v : W, T.degree v) ≤ Fintype.card W := by
    calc
      _ ≤ ∑ _v : W, (1 : ℕ) := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = _ := by simp
  rw [T.sum_degrees_eq_twice_card_edges] at hsum
  have hedge : T.edgeFinset.card + 1 = Fintype.card W := htree.card_edgeFinset
  omega

/-- Every finite tree with at least three vertices has sharp linear
edge-conflict-robust extremal growth. -/
theorem edgeExtremal_isTheta_linear_of_card_ge_three (htree : T.IsTree)
    (hcard : 3 ≤ Fintype.card W) (qE : ℕ) :
    (fun n : ℕ => (edgeExtremal T qE n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  edgeExtremal_isTheta_linear T htree (threePath_contained_of_tree_card_ge_three T htree hcard) qE

/-- Every finite tree with at least three vertices has sharp linear
simultaneous vertex/edge-conflict-robust extremal growth. -/
theorem jointExtremal_isTheta_linear_of_card_ge_three (htree : T.IsTree)
    (hcard : 3 ≤ Fintype.card W) (qV qE : ℕ) :
    (fun n : ℕ => (jointExtremal T qV qE n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  jointExtremal_isTheta_linear T htree (threePath_contained_of_tree_card_ge_three T htree hcard)
    qV qE

end E571ConflictTree
