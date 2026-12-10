import Submission.Proof.PacketExcess
import Submission.Proof.DensityExcess

/-! Finite model interface proved from the ACTUAL R126 existence theorem and
our new packet bound. It assumes actual contexts, not their universal existence. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
open ActualContext TripleCore TripleCore.Actual
open scoped Classical
namespace ModelAudit
noncomputable section
variable {V : Type*} [Fintype V]

theorem full_repair_padded_fin_X (J B : SimpleGraph V)
    (hcl : LocallyClustered J B) {R : ℕ} (hR : 3 ≤ R) (hr : RankBound J B R)
    {μ : ℝ} (hμ : 0 < μ) (hdiv : 3 ∣ Fintype.card V) :
    ∃ (Z : SimpleGraph (Fin (Fintype.card V / 3))) (M : Finite713.SpanningThreeModel J Z),
      M.graph.edgeFinset.card = 9*Z.edgeFinset.card ∧
      (J.edgeFinset.card : ℝ)-M.graph.edgeFinset.card ≤
        repairModulus R*(degreeVariance J μ+(N3 J B : ℝ)+(P3 J B : ℝ))/μ ∧
      27*BoundaryCriterionDepFanoWeakPair.Xi Z ≤ 3*X J B+P3 J B := by
  obtain ⟨P,hd,hp,hg,M,he,hl,_old_light_bound⟩ :=
    TripleCore.Actual.full_repair_padded_fin J B hcl hR hr hμ hdiv
  exact ⟨M.base,M.model,he,hl,spanning_model_Xi_bound J B hcl M.base M.model⟩

/-- A clean clustered rank-ten graph has a full model with only the X/P budget.
The original physical carrier is unchanged; μ=√(3n) and n/3 is exact. -/
theorem critical_full_model_X (J B : SimpleGraph V)
    (hcl : LocallyClustered J B) (hr : RankBound J B 10)
    (hn : 0 < Fintype.card V) (hdiv : 3 ∣ Fintype.card V) :
    ∃ (Z : SimpleGraph (Fin (Fintype.card V / 3))) (M : Finite713.SpanningThreeModel J Z),
      M.graph.edgeFinset.card = 9*Z.edgeFinset.card ∧
      (J.edgeFinset.card : ℝ)-M.graph.edgeFinset.card ≤
        447912000*(4*criticalMu (Fintype.card V)*
          (Real.sqrt 3/2*densityScale (Fintype.card V)-(J.edgeFinset.card : ℝ))+
          3*(X J B : ℝ)+2*(P3 J B : ℝ)+6*(J.edgeFinset.card : ℝ)-3*(Fintype.card V : ℝ))/
          criticalMu (Fintype.card V) ∧
      27*BoundaryCriterionDepFanoWeakPair.Xi Z ≤ 3*X J B+P3 J B := by
  obtain ⟨Z,M,he,hl,hx⟩ := full_repair_padded_fin_X J B hcl (by decide : 3 ≤ 10)
    hr (criticalMu_pos hn) hdiv
  rw [actual_repair_constant_ten] at hl
  have hE := critical_energy_X J B hcl
  have hbound := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 447912000)) (criticalMu_pos hn).le
  exact ⟨Z,M,he,hl.trans hbound,hx⟩

end
end ModelAudit
