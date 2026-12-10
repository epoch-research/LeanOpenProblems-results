import Submission.Construction.Arithmetic
import Submission.Construction.Seed
import Submission.Construction.Step
import Submission.Construction.Witness
import Submission.Upper.Transfer

/-! # Realising the rational exponents

Match the upper transfer and the lower bound on the same flower. A step
subdivides every template edge and adds two rooted pivots with spokes to the
old free vertices. Thus at each positive petal count the new flower is a
subgraph of the expansion of the old flower, and its ratio of free vertices
to edges is exactly the one required by the transfer.
-/

namespace TuranLift

private theorem step_ratio {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h : ℕ) :
    1 / ((h : ℚ) + 2 - (1 - a/b)) = 1 - (a + h*b)/(a + (h+1)*b) := by
  have hd : 0 < a + ((h : ℚ) + 1)*b := by positivity
  have hden : (h : ℚ) + 2 - (1 - a/b) = (a + (h+1)*b)/b := by
    field_simp
    ring
  rw [hden, one_div_div]
  field_simp
  ring

/-- The template step preserves realisability at the transferred slope. -/
theorem realises_step (β : ℚ) (h₀ : 0 ≤ β) (h₁ : β < 1) (r : Realises β) (h : ℕ) :
    Realises (1 / ((h : ℚ) + 2 - β)) := by
  obtain ⟨R, A, E, _, _, _, T, fit, hslope, upper⟩ := r
  obtain ⟨R', A', E', _, _, _, T', fit', free_count, edge_count, sub⟩ := stepTemplate T fit h
  refine ⟨R', A', E', inferInstance, inferInstance, inferInstance, T', fit', ?_, ?_⟩
  · rw [hslope, free_count, edge_count]
    push_cast
    apply step_ratio
    · exact_mod_cast Fintype.card_pos_iff.mpr fit.free
    · exact_mod_cast Fintype.card_pos_iff.mpr fit.edge
  · intro L hL
    obtain ⟨ps, pp, pr⟩ := flower_properties fit hL
    have hup := transfer (flower T L) h (β : ℝ) ps pp pr
      (by exact_mod_cast h₀) (by exact_mod_cast h₁) (upper L hL)
    push_cast
    exact upper_mono (sub L) hup

/-- Every rational exponent in `[1,2)` is the exponent of one finite
bipartite graph. The petal count chosen by `witness_of_realises` is held
fixed in both sides of the asymptotic estimate. -/
theorem rational_exponents (α : ℚ) (hl : 1 ≤ α) (hu : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) :=
  witness_of_realises α (slope_induction Realises realises_zero realises_step (α-1)
    (sub_nonneg.mpr hl) (by linarith))

end TuranLift
