import Submission.ChartClosureAPI29
import Submission.OrdinaryBasis17
import Submission.OrdinaryRank17
import Submission.MeasChart27

/-! # Borel full rows on the ordinary lattice law, and their sample fields
-/

namespace Erdos101.BasisFront30

open Ordinary29 ChartClosure29 MeasureTheory UniversalPivots
open scoped MatrixGroups

theorem chartable_of_zero_padding {R I : Type*} [Fintype R] [DecidableEq R]
    {S : Set I} {q : Matrix R I ℝ} {K : IntermediateField ℚ ℝ}
    (hoff : ∀ j i, i ∉ S → q j i = 0)
    (h : MeasChart.Chartable K (q.submatrix id (Subtype.val : S → I))) :
    MeasChart.Chartable K q := by
  classical
  obtain ⟨A, s, hA, hs, hmem⟩ := h
  let c (i : I) := if hi : i ∈ S then s ⟨i, hi⟩ else 1
  refine ⟨A, c, hA, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · simpa only [c, dif_pos hi] using hs ⟨i, hi⟩
    · simp [c, hi]
  · intro j i
    by_cases hi : i ∈ S
    · simpa only [c, dif_pos hi, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        using hmem j ⟨i, hi⟩
    · simp [c, hi, Matrix.mul_apply, fun k => hoff k i hi]

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel (Ω := Ω) lattice P)

theorem sample_chartable {r : ℕ} {x : Ω} {q : Matrix (Fin r) ℕ ℝ}
    (hc : Closed (O.layout.sample x)) (B : Module.Basis (Fin r) ℝ (Y (O.layout.sample x)))
    (hb : basisRows B = q.submatrix id (Subtype.val : O.layout.line x → ℕ))
    (hoff : ∀ j i, i ∉ O.layout.line x → q j i = 0) :
    ∃ K : IntermediateField ℚ ℝ, NumberField K ∧ MeasChart.Chartable K q := by
  obtain ⟨K, A, s, hK, hA, hs, hmem⟩ := sample_field (O.layout.sample x) B
    (fun e j => O.meet x e e.property j) hc
  refine ⟨K, hK, chartable_of_zero_padding hoff ?_⟩
  rw [← hb]
  exact ⟨A, s, hA, hs, hmem⟩

theorem exists_basis_front (he : ErgodicVAdd Site Ω P) (hc : AEClosed O) :
    ∃ r : ℕ, 0 < r ∧ ∃ Q : Ω → Matrix (Fin r) ℕ ℝ,
      (∀ j i, Measurable fun x => Q x j i) ∧
      (∀ᵐ x ∂P, ∃ B : Module.Basis (Fin r) ℝ (Y (O.layout.sample x)),
        basisRows B = (Q x).submatrix id (Subtype.val : O.layout.line x → ℕ)) ∧
      (∀ x j i, i ∉ O.layout.line x → Q x j i = 0) ∧
      (∀ (g : Site) x, ∃ A : GL (Fin r) ℝ,
        (Q (g +ᵥ x)).submatrix id (O.lineMove.perm g x) = A.val * Q x) ∧
      ∀ᵐ x ∂P, ∃ K : IntermediateField ℚ ℝ, NumberField K ∧ MeasChart.Chartable K (Q x) := by
  let := he
  have hfinite : ∀ᵐ x ∂P, FiniteDimensional ℝ (OrdinaryBasis.actualSpace O.layout x) := by
    filter_upwards [hc] with x hx
    obtain ⟨_, cover⟩ := hx.ruler
    exact RulerBridge.finiteDimensional_flexLift cover
  obtain ⟨r, hr, q, hq, hb, hoff, hmove⟩ := OrdinaryBasis.exists_ae_covariant_full_basis O hfinite
  refine ⟨r, by omega, fun x => Matrix.of (q x), fun j i => ?_, hb, hoff, hmove, ?_⟩
  · exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hq)
  · filter_upwards [hc, hb] with x hx ⟨B, hB⟩ using sample_chartable O hx B hB (hoff x)

end Erdos101.BasisFront30
