import Submission.Existence.Geometry
import Submission.UpperBound.Paths

/-! # Real geometric bridges for the cups--caps upper bound

Consecutive orientations propagate to all ordered triples by determinant identities.
The cups and caps here are the existing all-triples predicates, and their convexity
is the existing, actual convex-hull independence predicate.
-/

open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower ErdosSzekeresExistence

namespace ErdosSzekeresUpper
noncomputable section

/-- Lexicographic coordinate order, used only to sort a finite plane configuration. -/
@[instance_reducible] def planeOrder : LinearOrder ℝ² :=
  LinearOrder.lift' (fun p : ℝ² => toLex (p 0, p 1)) (by
    intro p q h
    have h0 := congrArg (fun z : Lex (ℝ × ℝ) => (ofLex z).1) h
    have h1 := congrArg (fun z : Lex (ℝ × ℝ) => (ofLex z).2) h
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1)

lemma x_lt_of_plane_lt {S : Finset ℝ²} (hx : DistinctX S)
    {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S)
    (hab : @LT.lt ℝ² planeOrder.toLT a b) : a 0 < b 0 := by
  change toLex (a 0, a 1) < toLex (b 0, b 1) at hab
  rcases Prod.Lex.lt_iff.mp hab with hab | ⟨heq, hlt⟩
  · exact hab
  · have he := hx a ha b hb heq
    subst b
    exact (lt_irrefl _ hlt).elim

lemma distinctX_mono {S T : Finset ℝ²} (hx : DistinctX T) (hST : S ⊆ T) :
    DistinctX S := fun a ha b hb => hx a (hST ha) b (hST hb)

lemma orderedGP_mono {S T : Finset ℝ²} (hg : OrderedGP T) (hST : S ⊆ T) :
    OrderedGP S := fun a ha b hb c hc => hg a (hST ha) b (hST hb) c (hST hc)

/-- Actual non-collinearity implies the ordered determinant general-position condition. -/
lemma orderedGP_of_nonTrilinear {S : Finset ℝ²} (hg : NonTrilinear (S : Set ℝ²)) :
    OrderedGP S := by
  intro a ha b hb c hc hab hbc hz
  have hab' : a ≠ b := fun h => hab.ne (congrArg (fun p : ℝ² => p 0) h)
  have hbc' : b ≠ c := fun h => hbc.ne (congrArg (fun p : ℝ² => p 0) h)
  have hac' : a ≠ c := fun h => (hab.trans hbc).ne (congrArg (fun p : ℝ² => p 0) h)
  exact hg ha hb hc hab' hbc' hac' (collinear_of_turn_eq_zero hab' hz)

lemma turn_fourpoint_left (a b c d : ℝ²) :
    (c 0 - b 0) * turn a b d =
      (d 0 - b 0) * turn a b c + (b 0 - a 0) * turn b c d := by
  unfold turn
  ring

lemma turn_fourpoint_right (a b c d : ℝ²) :
    (c 0 - b 0) * turn a c d =
      (d 0 - c 0) * turn a b c + (c 0 - a 0) * turn b c d := by
  unfold turn
  ring

/-- Four-point transitivity of positive orientation in horizontal order. -/
lemma turn_pos_trans (a b c d : ℝ²)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h₁ : 0 < turn a b c) (h₂ : 0 < turn b c d) :
    0 < turn a b d ∧ 0 < turn a c d := by
  constructor
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [turn_fourpoint_left]
    exact add_pos (mul_pos (sub_pos.mpr (hbc.trans hcd)) h₁)
      (mul_pos (sub_pos.mpr hab) h₂)
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [turn_fourpoint_right]
    exact add_pos (mul_pos (sub_pos.mpr hcd) h₁)
      (mul_pos (sub_pos.mpr (hab.trans hbc)) h₂)

/-- The weak opposite orientation also has four-point transitivity. -/
lemma turn_nonpos_trans (a b c d : ℝ²)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h₁ : turn a b c ≤ 0) (h₂ : turn b c d ≤ 0) :
    turn a b d ≤ 0 ∧ turn a c d ≤ 0 := by
  constructor
  · apply nonpos_of_mul_nonpos_right (a := c 0 - b 0) ?_ (sub_pos.mpr hbc)
    rw [turn_fourpoint_left]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hbc.trans hcd)).le h₁)
      (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hab).le h₂)
  · apply nonpos_of_mul_nonpos_right (a := c 0 - b 0) ?_ (sub_pos.mpr hbc)
    rw [turn_fourpoint_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hcd).le h₁)
      (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hab.trans hbc)).le h₂)

lemma cup_of_consecutive {l : List ℝ²}
    (hs : l.Pairwise (fun a b => a 0 < b 0))
    (h : Paths.Consecutive (fun a b c => 0 < turn a b c) l) : Cup l.toFinset := by
  intro a ha b hb c hc hab hbc
  exact Paths.all_triples_of_consecutive (fun p : ℝ² => p 0) turn_pos_trans hs h
    a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) hab hbc

lemma cap_of_consecutive {l : List ℝ²}
    (hs : l.Pairwise (fun a b => a 0 < b 0))
    (hg : OrderedGP l.toFinset)
    (h : Paths.Consecutive (fun a b c => ¬ 0 < turn a b c) l) : Cap l.toFinset := by
  intro a ha b hb c hc hab hbc
  have ht : ∀ a b c d : ℝ², a 0 < b 0 → b 0 < c 0 → c 0 < d 0 →
      (¬ 0 < turn a b c) → (¬ 0 < turn b c d) →
        (¬ 0 < turn a b d) ∧ (¬ 0 < turn a c d) := by
    intro a b c d hab hbc hcd h₁ h₂
    obtain ⟨h₃, h₄⟩ := turn_nonpos_trans a b c d hab hbc hcd
      (le_of_not_gt h₁) (le_of_not_gt h₂)
    exact ⟨not_lt_of_ge h₃, not_lt_of_ge h₄⟩
  have hn := Paths.all_triples_of_consecutive (fun p : ℝ² => p 0) ht hs h
    a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) hab hbc
  exact lt_of_le_of_ne (le_of_not_gt hn) (hg a ha b hb c hc hab hbc)

/-- A cup with distinct horizontal coordinates is genuinely convex independent. -/
theorem convexIndep_of_cup {S : Finset ℝ²} (hx : DistinctX S) (h : Cup S) :
    ConvexIndep (S : Set ℝ²) := by
  let : LinearOrder ℝ² := planeOrder
  apply convexIndep_of_ordered_turns
  intro a ha b hb c hc hab hbc
  exact h a ha b hb c hc (x_lt_of_plane_lt hx ha hb hab) (x_lt_of_plane_lt hx hb hc hbc)

/-- A cap with distinct horizontal coordinates is genuinely convex independent. -/
theorem convexIndep_of_cap {S : Finset ℝ²} (hx : DistinctX S) (h : Cap S) :
    ConvexIndep (S : Set ℝ²) := by
  let : LinearOrder ℝ² := planeOrder
  apply convexIndep_of_ordered_turns_neg
  intro a ha b hb c hc hab hbc
  exact h a ha b hb c hc (x_lt_of_plane_lt hx ha hb hab) (x_lt_of_plane_lt hx hb hc hbc)

end
end ErdosSzekeresUpper
