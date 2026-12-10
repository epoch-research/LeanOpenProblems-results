import Submission.Proof.Work.WittPacking5
import Submission.Proof.Work.WittSingularHigh5

/-! # The four genuine normalized matrix roots on every singular Witt residual -/
noncomputable section
namespace Erdos1083.WittFrame5
open PolarClaims5 PolarForest32 MatrixTransport5 WittSingularHigh5 Module QuadraticMap

variable {a b : ℕ}

/-- Reuse a full-label presentation of the singular chart, with its original `V` and
ordinary `F.X/F.Y`; the native quadratic form is pulled back along the full coordinate
equivalence, so null membership is an actual identity. -/
theorem covered_of_charts (i : BareInput a b) (D : MatrixTransport5.Charts i.A.Q a)
    (P : OnFinsets D i.X i.Y) : Covered (F := termFamily RealCanon .witt a b 0 0) i 8 4 := by
  classical
  have hQ : i.A.Q ≠ 0 := by
    intro he
    have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -i.A.Q) (V := (⊤ : Space i.A.V))
      (fun v _ ↦ by simp [he])
    rw [sigPos_neg,finrank_top] at h
    have := D.ha
    have := D.hn
    omega
  let q := i.A.Q.comp D.blueE.symm.toLinearMap
  have hq : q ≠ 0 := fun he ↦ hQ <| by
    ext v
    change i.A.Q v = 0
    have h : q (D.blueE v) = 0 := by simp [he]
    simpa only [q,QuadraticMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using h
  refine covered_of_subtypes (F := termFamily RealCanon .witt a b 0 0) i card_bits i.hdim
    P.redEmbedding P.blueEmbedding q hq P.red_normalized P.blue_normalized P.blue_null ?_ D.M D.degree
    (fun k w ↦ D.independent k w) ?_
  · intro u v
    change dotProduct (P.red u) (P.blue v) = 0 ↔ (u.val,v.val) ∈ flags Annihilates i.X i.Y
    simp only [mem_flags,u.property,v.property,true_and]
    exact (P.annihilates_iff_dot u v).symm
  · intro u v h
    change (u.val,v.val) ∈ flags Annihilates i.X i.Y at h
    exact (P.annihilates_iff_witness u v).mp (mem_flags.mp h).2.2

/-- Every singular Witt parent admits the promised fixed-width, fixed-degree matrix
cover on its good residual. Any cost for the removed part is separate. -/
theorem singular_residual (ha : 2 ≤ a) (hab : a ≤ b) (i : BareInput a b) (hr : 0 < finrank ℝ i.A.Q.radical) :
    Covered (F := termFamily RealCanon .witt a b 0 0) (residual i) 8 4 := by
  obtain ⟨_,run⟩ := uniform_residual a b 0 ha hab
  obtain ⟨D⟩ := run i hr
  exact covered_of_charts (residual i) D.charts D.labels

end Erdos1083.WittFrame5
