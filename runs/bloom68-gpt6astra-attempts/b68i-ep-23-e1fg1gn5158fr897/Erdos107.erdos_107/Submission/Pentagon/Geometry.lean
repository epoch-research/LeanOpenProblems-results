import Submission.UpperBound.Geometry

/-! # The geometric five-vertex bridge

A three-point cup and a four-point cap with common endpoints form an actual
convex pentagon. The conclusion uses convex-hull independence, not an abstract
orientation predicate. No combinatorial or sharp-threshold theorem is used here.
-/

open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower ErdosSzekeresUpper ErdosSzekeresExistence

namespace ErdosSzekeresPentagon
noncomputable section

private lemma distinct_of_turn_pos {a b c : ℝ²} (h : 0 < turn a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [turn, mul_comm] at h

/-- Five points in a strictly positive cyclic order are five distinct vertices
of their convex hull. -/
theorem five_ccw {a b c d e : ℝ²}
    (h₁ : 0 < turn a b c) (h₂ : 0 < turn a b d) (h₃ : 0 < turn a b e)
    (h₄ : 0 < turn a c d) (h₅ : 0 < turn a c e) (h₆ : 0 < turn a d e)
    (h₇ : 0 < turn b c d) (h₈ : 0 < turn b c e) (h₉ : 0 < turn b d e)
    (h₁₀ : 0 < turn c d e) :
    ({a, b, c, d, e} : Finset ℝ²).card = 5 ∧
      ConvexIndep (↑({a, b, c, d, e} : Finset ℝ²) : Set ℝ²) := by
  classical
  obtain ⟨hab, hac, hbc⟩ := distinct_of_turn_pos h₁
  obtain ⟨_, had, hbd⟩ := distinct_of_turn_pos h₂
  obtain ⟨_, hae, hbe⟩ := distinct_of_turn_pos h₃
  obtain ⟨_, _, hcd⟩ := distinct_of_turn_pos h₄
  obtain ⟨_, _, hce⟩ := distinct_of_turn_pos h₅
  obtain ⟨_, _, hde⟩ := distinct_of_turn_pos h₆
  refine ⟨by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde], ?_⟩
  intro p hp
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · apply notMem_convexHull_of_supporting_edge hab
    intro q hq hqa hqb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | contradiction | assumption
  · apply notMem_convexHull_of_supporting_edge hbc
    intro q hq hqb hqc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | contradiction | assumption | (rw [turn_cycle]; assumption)
  · apply notMem_convexHull_of_supporting_edge hcd
    intro q hq hqc hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | contradiction | assumption | (rw [turn_cycle]; assumption)
  · apply notMem_convexHull_of_supporting_edge hde
    intro q hq hqd hqe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | contradiction | (rw [turn_cycle]; assumption)
  · apply notMem_convexHull_of_supporting_edge hae.symm
    intro q hq hqe hqa
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals first | contradiction | (rw [turn_cycle, turn_cycle]; assumption)

/-- Two vertices on opposite sides of the common chord give supporting edges
from each endpoint, regardless of the relative horizontal order of the vertices. -/
lemma opposite_chord_turns {a b c e : ℝ²}
    (hab : a 0 < b 0) (hbe : b 0 < e 0)
    (hac : a 0 < c 0) (hce : c 0 < e 0)
    (hb : 0 < turn a b e) (hc : turn a c e < 0) :
    0 < turn a b c ∧ 0 < turn b e c := by
  have he : 0 < e 0 - a 0 := sub_pos.mpr (hab.trans hbe)
  have hi₁ : (e 0 - a 0) * turn a b c =
      (c 0 - a 0) * turn a b e - (b 0 - a 0) * turn a c e := by
    unfold turn
    ring
  have hi₂ : (e 0 - a 0) * turn b e c =
      (e 0 - c 0) * turn a b e - (e 0 - b 0) * turn a c e := by
    unfold turn
    ring
  constructor
  · apply (mul_pos_iff_of_pos_left he).mp
    rw [hi₁]
    exact sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg (sub_pos.mpr hab) hc)
      (mul_pos (sub_pos.mpr hac) hb))
  · apply (mul_pos_iff_of_pos_left he).mp
    rw [hi₂]
    exact sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg (sub_pos.mpr hbe) hc)
      (mul_pos (sub_pos.mpr hce) hb))

/-- A 3-cup and 4-cap with the same endpoints give a genuine five-point polygon.
Only this mixed case of the path-to-polygon bridge is needed for the pointed
nine-point theorem. -/
theorem cup3_cap4_pentagon {a b c d e : ℝ²}
    (hab : a 0 < b 0) (hbe : b 0 < e 0)
    (hac : a 0 < c 0) (hcd : c 0 < d 0) (hde : d 0 < e 0)
    (hb : 0 < turn a b e)
    (hc₁ : turn a c d < 0) (hc₂ : turn a c e < 0)
    (hc₃ : turn a d e < 0) (hc₄ : turn c d e < 0) :
    ({a, b, e, d, c} : Finset ℝ²).card = 5 ∧
      ConvexIndep (↑({a, b, e, d, c} : Finset ℝ²) : Set ℝ²) := by
  have he : 0 < e 0 - a 0 := sub_pos.mpr (hab.trans hbe)
  obtain ⟨habc, hbec⟩ := opposite_chord_turns hab hbe hac (hcd.trans hde) hb hc₂
  obtain ⟨habd, hbed⟩ := opposite_chord_turns hab hbe (hac.trans hcd) hde hb hc₃
  have hi : (e 0 - a 0) * turn c d b =
      (e 0 - b 0) * turn a c d + (b 0 - a 0) * turn c d e -
        (d 0 - c 0) * turn a b e := by
    unfold turn
    ring
  have hcdb : turn c d b < 0 := by
    apply neg_of_mul_neg_left (b := e 0 - a 0) _ he.le
    rw [mul_comm, hi]
    have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr hbe) hc₁
    have h₂ := mul_neg_of_pos_of_neg (sub_pos.mpr hab) hc₄
    have h₃ := mul_pos (sub_pos.mpr hcd) hb
    linarith
  apply five_ccw hb habd habc
  · rw [turn_swap_last]
    linarith
  · rw [turn_swap_last]
    linarith
  · rw [turn_swap_last]
    linarith
  · exact hbed
  · exact hbec
  · rw [turn_swap_last, ← turn_cycle b c d]
    linarith
  · rw [← turn_cycle e d c, turn_swap]
    linarith

end
end ErdosSzekeresPentagon
