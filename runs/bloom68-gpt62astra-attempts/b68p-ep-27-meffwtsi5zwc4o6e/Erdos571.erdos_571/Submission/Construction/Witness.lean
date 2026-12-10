import Submission.Construction.Flower
import Submission.Construction.Lower
import Submission.Upper.Pattern

/-! # Finite bipartite witnesses for realised slopes -/

namespace TuranLift
open Filter SimpleGraph Asymptotics

/-- A sufficiently large flower witnesses the extremal exponent of a realised slope. -/
theorem witness_of_realises (α : ℚ) (r : Realises (α - 1)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨R, A, E, _, _, _, T, fit, hslope, upper⟩ := r
  obtain ⟨L₀, lower⟩ := template_lower T fit
  let L := L₀ + 1
  let H := (flower T L).graph
  let e := Fintype.equivFin (R ⊕ (Fin L × A))
  let G := H.map e
  let i : H ≃g G := Iso.map e H
  refine ⟨_, G, Colorable.of_hom i.symm.toHom (flower_bipartite fit L), ?_⟩
  have hext (n : ℕ) : extremalNumber n G = extremalNumber n H :=
    extremalNumber_congr_right i.symm
  simp only [hext]
  constructor
  · obtain ⟨C, _, hC⟩ := (upper_graph_eq_extremal H _).mp (upper L (Nat.succ_pos L₀))
    have hexp : 1 + ((α - 1 : ℚ) : ℝ) = (α : ℝ) := by push_cast; ring
    refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun n => ?_⟩
    simpa only [hexp, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hC n
  · have hexp : 2 - (Fintype.card A : ℝ) / (Fintype.card E : ℝ) = (α : ℝ) := by
      have hs := congrArg (fun b : ℚ => (b : ℝ)) hslope
      push_cast at hs
      linarith only [hs]
    simpa only [hexp] using lower L (Nat.le_succ L₀)

end TuranLift
