import Submission.Framework
import Submission.LightPlacement

/-! # The light-path forcing bound

All segments used for multiplicity estimates have length at most `s+1`;
the full paths have length `s+3`. After pinning, only the two neighborhoods
enter the vertex count to which the diagram's upper bound is applied.
-/

namespace E571

private theorem lift_of_packed_density {H : Diagram} (simpH : H.Simple) {α U : ℝ}
    (hα : 0 ≤ α) (hU : 0 < U)
    (force : ∀ {W : Type} [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] (c : W → Bool),
      Proper J c → U * (Fintype.card W : ℝ)^(1+α) < J.edgeFinset.card → Placed H J c)
    {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s K d : ℕ}
    (P : Light.Packing G s) (hdeg : ∀ x, G.degree x ≤ K*d)
    (hmass : U * (2*(K : ℝ)+1)^(1+α) * (d : ℝ)^(1+α) < P.family.card) : Lift H s G := by
  classical
  apply P.lift_of_placed simpH (force P.graph P.color P.graph_proper _)
  have hsize : (Fintype.card P.W : ℝ) ≤ (2*(K : ℝ)+1) * d := calc
    _ ≤ 2*(K : ℝ)*d := by exact_mod_cast P.vertex_count hdeg
    _ ≤ _ := by gcongr; linarith
  calc U * (Fintype.card P.W : ℝ)^(1+α) ≤ U * ((2*(K : ℝ)+1) * d)^(1+α) :=
         mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize (by linarith)) hU.le
       _ = U * (2*(K : ℝ)+1)^(1+α) * (d : ℝ)^(1+α) := by rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
       _ < P.family.card := hmass
       _ ≤ P.graph.edgeFinset.card := by exact_mod_cast P.edge_count

/-- Many full paths whose short segments have bounded multiplicity force a two-apex lift. -/
theorem light_forces (H : Diagram) (simpH : H.Simple) (s K f : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (upper : Upper H α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), 0 < d → (∀ x, G.degree x ≤ K*d) → ∀ F : Finset (Seq V (s+3)),
      F ⊆ paths G (s+3) → SegBound F (s+1) f →
      C * (Fintype.card V : ℝ)^2 * (d : ℝ)^(1+α) < F.card → Lift H s G := by
  classical
  obtain ⟨U, hU, force⟩ := upper
  let C := U * (2*(K : ℝ)+1)^(1+α) * (Light.loss s f : ℝ)
  have hloss : 0 < (Light.loss s f : ℝ) := Nat.cast_pos.mpr (Light.loss_pos s f)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro V _ G _ d _hd hdeg F hF hb hmass
  have hpos : 0 < (F.card : ℝ) := lt_of_le_of_lt (by positivity) hmass
  obtain ⟨P, hp⟩ := Light.select_packing (Finset.card_pos.mp (Nat.cast_pos.mp hpos)) hF hb
  apply lift_of_packed_density simpH hα hU force P hdeg
  by_contra! hsmall
  apply hmass.not_ge
  calc (F.card : ℝ) ≤ (Fintype.card V : ℝ)^2 * Light.loss s f * P.family.card := by exact_mod_cast hp
       _ ≤ (Fintype.card V : ℝ)^2 * Light.loss s f *
           (U * (2*(K : ℝ)+1)^(1+α) * (d : ℝ)^(1+α)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
       _ = _ := by dsimp [C]; ring

end E571
