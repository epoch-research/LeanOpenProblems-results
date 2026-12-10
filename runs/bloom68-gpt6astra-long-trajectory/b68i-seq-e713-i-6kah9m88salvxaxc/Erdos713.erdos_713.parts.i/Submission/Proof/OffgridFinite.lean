import Submission.Proof.Q80Forest
import Submission.Proof.BoundaryCriterionDepFanoWeakPairRigidity

/-! F160's own finite base obstruction, with the actual R99/R22 Xi theorem.
No old F/OLD507 graph adapter or original pure-power theorem is imported. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
open Finset BinaryPolarity BoundaryCriterionDepFanoWeakPair
open scoped Classical
namespace ModelAudit
noncomputable section
variable {V : Type*} [Fintype V]

/-- The 321 is exactly 4*80+1. The base carrier retains every padded and
newly isolated vertex. Arbitrary H2-free hosts, NOT C4-free hosts, enter R99. -/
theorem offgrid_full_model_obstruction (Z : SimpleGraph V)
    (j : ℕ) (hn : Fintype.card V = 9*4^j) {δ ρ : ℝ} (hd : 0 ≤ δ)
    (hfree : F160.graph.Free (Finite713.blowup Z 3))
    (he : (1/2-δ)*(Fintype.card V : ℝ)^(3/2:ℝ) ≤ (Z.edgeFinset.card : ℝ))
    (hXi : (Xi Z : ℝ) ≤ ρ*(Fintype.card V : ℝ)^2) :
    offGridConstant < 4*δ+ρ+321/Real.sqrt (Fintype.card V : ℝ) := by
  obtain ⟨Z0,hle,hH2,hpay,hmono⟩ := Q80Forest.prune_H2 Z hfree
  have hnR : (0:ℝ) < Fintype.card V := by rw [hn]; positivity
  have hs : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.mpr hnR
  have hscale : (Fintype.card V : ℝ)^(3/2:ℝ) =
      (Fintype.card V : ℝ)*Real.sqrt (Fintype.card V : ℝ) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hnR,Real.rpow_one,← Real.sqrt_eq_rpow]
  have hbill : (Z.edgeFinset.card : ℝ) ≤ (Z0.edgeFinset.card : ℝ)+80*(Fintype.card V : ℝ) := by
    exact_mod_cast hpay
  have hd0 : 0 ≤ δ+80/Real.sqrt (Fintype.card V : ℝ) := by positivity
  have he0 : (1/2-(δ+80/Real.sqrt (Fintype.card V : ℝ)))*
      (Fintype.card V : ℝ)^(3/2:ℝ) ≤ (Z0.edgeFinset.card : ℝ) := by
    have hid : (1/2-(δ+80/Real.sqrt (Fintype.card V : ℝ)))*
        (Fintype.card V : ℝ)^(3/2:ℝ) =
        (1/2-δ)*(Fintype.card V : ℝ)^(3/2:ℝ)-80*(Fintype.card V : ℝ) := by
      rw [hscale]
      field_simp
      <;> ring
    rw [hid]
    linarith
  have hmonor : (Xi Z0 : ℝ) ≤ (Xi Z : ℝ) := by exact_mod_cast hmono
  have hnorm : (Xi Z0 : ℝ)/(Fintype.card V : ℝ)^2 ≤ ρ :=
    (div_le_iff₀ (pow_pos hnR 2)).mpr (hmonor.trans hXi)
  have ho := off_grid_excess Z0 j hn hd0 hH2 he0
  have hrewrite : offGridConstant-4*(δ+80/Real.sqrt (Fintype.card V : ℝ))-
      1/Real.sqrt (Fintype.card V : ℝ) =
      offGridConstant-4*δ-321/Real.sqrt (Fintype.card V : ℝ) := by ring
  rw [hrewrite] at ho
  linarith

/-- Exact stated final parameter budget. It even uses only √3≥1, not a
floating-point approximation. The strict gap follows since 41/64<1. -/
theorem final_budget {cstar c δ s : ℝ} (hstar : 0 < cstar) (hc : 1 ≤ c)
    (hd : 0 ≤ δ) (hδ : δ ≤ cstar/64) (hs : 642/cstar ≤ s) :
    (4/c)*(δ+cstar/64)+cstar/64+321/s ≤ 41*cstar/64 := by
  have hc0 : 0 < c := by linarith
  have hs0 : 0 < s := (show 0 < 642/cstar by positivity).trans_le hs
  have hcoef : 4/c ≤ (4:ℝ) := (div_le_iff₀ hc0).mpr (by linarith)
  have hsum : 0 ≤ δ+cstar/64 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hcoef hsum
  have h2 : 321/s ≤ cstar/2 := by
    apply (div_le_iff₀ hs0).mpr
    have h3 := (div_le_iff₀ hstar).mp hs
    nlinarith
  linarith

theorem final_budget_strict {cstar : ℝ} (hstar : 0 < cstar) :
    41*cstar/64 < cstar := by linarith

end
end ModelAudit
