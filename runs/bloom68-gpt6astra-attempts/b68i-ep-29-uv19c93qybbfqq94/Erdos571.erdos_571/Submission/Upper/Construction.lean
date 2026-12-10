import Submission.Upper.InteropRooted
import Submission.Upper.Global

/-!
# Unconditional upper bounds for every generated rooted graph power

`ofWord_upper` is the final upper API: every positive fixed power of every
finite construction word has exponent `2 - 1 / wordDensity w`. Heavy-path
negligibility, length completion, copy construction and global regularization
are all proved dependencies, not assumptions in this theorem.
-/
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper
open SimpleGraph Rooted

/-- The rooted-edge powers are stars and have a uniform linear extremal bound.
The chosen coefficient is strictly positive, also at the degenerate power zero. -/
theorem rootedEdge_power_upper (t : ℕ) :
    HasUpper (rootedEdge.power t).toSimpleGraph 1 := by
  refine ⟨(t : ℝ) + 1, by positivity, ?_⟩
  intro n
  rw [Real.rpow_one]
  have hn := (rootedEdge_power_extremalNumber_le t n).trans
    (Nat.mul_le_mul_right n ((Nat.sub_le t 1).trans (Nat.le_succ t)))
  exact_mod_cast hn

/-- The rooted library's exact rational exponent identity, transported to ℝ. -/
theorem psi_exponent_real (F : Rooted.Graph) (c : F.Bicoloring) (m : ℕ)
    (hF : F.Admissible) :
    2 - ((F.psi c m).density : ℝ)⁻¹ =
      1 + 1 / ((m : ℝ) + 2 - (1 - (F.density : ℝ)⁻¹)) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (F.psi_exponent c m hF)
  push_cast at h
  simpa only [one_div] using h

/-- Actual upper transfer for a positive fixed rooted power. The sole
inductive input is the old upper bound; all construction/negligibility
hypotheses of the global transfer are discharged here. -/
theorem psi_power_upper (F : Rooted.Graph) (c : F.Bicoloring) (m t : ℕ)
    (hF : F.Admissible) (ht : 0 < t)
    (hupper : HasUpper (F.power t).toSimpleGraph (2 - (F.density : ℝ)⁻¹)) :
    HasUpper ((F.psi c m).power t).toSimpleGraph
      (2 - ((F.psi c m).density : ℝ)⁻¹) := by
  let β : ℝ := 1 - (F.density : ℝ)⁻¹
  have hr : (1 : ℝ) ≤ F.density := by exact_mod_cast F.density_ge_one hF
  have hrpos : (0 : ℝ) < F.density := lt_of_lt_of_le (by norm_num) hr
  have hi : (F.density : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hrpos, one_mul]
    exact hr
  have hβ : 0 ≤ β := sub_nonneg.mpr hi
  have hβ1 : β < 1 := by
    have hp : (0 : ℝ) < (F.density : ℝ)⁻¹ := inv_pos.mpr hrpos
    dsimp [β]
    linarith
  have hold : HasUpper (F.power t).toSimpleGraph (1 + β) := by
    convert hupper using 1
    dsimp [β]
    ring
  have hcopy : ApexSubdivision.CopyProperty ((F.psi c m).power t).toSimpleGraph
      (F.power t).toSimpleGraph (F.powerColoring t c).side ((m + 1) - 1) := by
    simpa only [Nat.add_sub_cancel] using InteropRooted.psiPower_copyProperty F c m t
  have hnew := conditional_upper_transfer (ell := m + 1) (by omega)
    (F.power_connected t ht hF.roots_nonempty hF.connected)
    (InteropRooted.proper_side (F.power t) (F.powerColoring t c)) β hβ hβ1 hold hcopy
    (InteropRooted.psiPower_pathNegligible F c m t)
  rw [psi_exponent_real F c m hF]
  convert hnew using 1
  simp only [Nat.cast_add, Nat.cast_one, β]
  congr 3
  ring

/-- Density-form upper bound for every finite construction word and every
positive fixed power. This theorem has no assumed negligibility premise. -/
theorem ofWord_upper_density (w : List ℕ) (t : ℕ) (ht : 0 < t) :
    HasUpper ((BalancedModel.ofWord w).graph.power t).toSimpleGraph
      (2 - ((BalancedModel.ofWord w).graph.density : ℝ)⁻¹) := by
  induction w with
  | nil =>
    simpa only [BalancedModel.ofWord, BalancedModel.edge, rootedEdge_density,
      Rat.cast_one, inv_one, show (2 : ℝ) - 1 = 1 by norm_num]
      using rootedEdge_power_upper t
  | cons m w ih =>
    exact psi_power_upper (BalancedModel.ofWord w).graph (BalancedModel.ofWord w).coloring m t
      (BalancedModel.ofWord w).admissible ht ih

/-- **Final unconditional upper-bound API.** Entry `m` in the word means
subdivision length `m+1`; the exponent uses the exact rational word density. -/
theorem ofWord_upper (w : List ℕ) (t : ℕ) (ht : 0 < t) :
    HasUpper ((BalancedModel.ofWord w).graph.power t).toSimpleGraph
      (2 - (BalancedModel.wordDensity w : ℝ)⁻¹) := by
  simpa only [BalancedModel.ofWord_density] using ofWord_upper_density w t ht

/-- The same result with the literal nonroot and edge counts of the rooted
construction, for direct use in balanced-rooted lower-bound interfaces. -/
theorem ofWord_upper_counts (w : List ℕ) (t : ℕ) (ht : 0 < t) :
    HasUpper ((BalancedModel.ofWord w).graph.power t).toSimpleGraph
      (2 - ((BalancedModel.ofWord w).graph.a : ℝ) / (BalancedModel.ofWord w).graph.b) := by
  simpa only [Rooted.Graph.density, Rat.cast_div, Rat.cast_natCast, inv_div] using
    ofWord_upper_density w t ht

/-- Relabeling a forbidden graph does not change its upper bound. -/
theorem HasUpper.of_iso {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W} {r : ℝ}
    (h : HasUpper F r) (e : F ≃g H) : HasUpper H r := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n
  rw [← SimpleGraph.extremalNumber_congr_right e]
  exact hb n

/-- A Fin-labelled version of the final upper bound, with the exact number of
vertices supplied by the rooted framework's `finGraph`. -/
theorem ofWord_finGraph_upper (w : List ℕ) (t : ℕ) (ht : 0 < t) :
    HasUpper ((BalancedModel.ofWord w).graph.power t).finGraph
      (2 - (BalancedModel.wordDensity w : ℝ)⁻¹) :=
  (ofWord_upper w t ht).of_iso ((BalancedModel.ofWord w).graph.power t).finIso

end Erdos571.Upper
