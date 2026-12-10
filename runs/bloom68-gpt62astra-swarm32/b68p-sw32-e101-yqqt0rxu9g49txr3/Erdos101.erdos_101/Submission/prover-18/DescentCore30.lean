import Submission.BasisFront30
import Submission.OverlayCocycle30

/-! # Match the selected full real basis, the projective replay and the arithmetic chart
-/

namespace Erdos101.Descent30
open Function Set Submodule Ordinary29 ChartClosure29 MeasureTheory UniversalPivots OverlayCocycle30
open scoped MatrixGroups

noncomputable section

def Faithful {I J : Type*} (D : Sample I J) (r : ℕ) (B : Module.Basis (Fin r) ℝ (Y D)) : Prop :=
  Injective (basisRows B).col ∧ ∀ e : Fin 5 ↪ I, ¬ Collinear ℝ (range ((basisRows B).col ∘ e))

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel (Ω := Ω) lattice P)

private theorem real_geometry {r : ℕ} (Q : Ω → Matrix (Fin r) ℕ ℝ) (x : Ω)
    (B : Module.Basis (Fin r) ℝ (Y (O.layout.sample x))) (hB : basisRows B = (Q x).submatrix id Subtype.val)
    (hoff : ∀ j i, i ∉ O.layout.line x → Q x j i = 0) (hF : Faithful _ r B) : RealGeometry O Q x := by
  let D := O.layout.sample x
  have hcol : (basisRows B).col = realCol O Q x := by rw [hB]; rfl
  refine ⟨fun i hi => funext fun j => hoff j i hi, hcol ▸ span_cols_eq_top _ (basisRows_linearIndependent B),
    ?_, hcol ▸ hF.1, hcol ▸ hF.2, ?_⟩
  · have hu : (fun _ => (1:ℝ)) ∈ Y D := fun e => ⟨1,0,fun _ _ => by simp⟩
    obtain ⟨v,hv⟩ := basisRows_exists_coeffs B hu
    refine ⟨dotProductEquiv ℝ _ v, fun i => ?_⟩
    rw [←hcol]; exact (hv i).symm
  · intro e
    choose u v h using fun j => basisRows_mem B j e
    refine ⟨u,v,fun s => Submodule.mem_span_pair.mpr ⟨1,slope D (D.edge e s),?_⟩⟩
    ext j
    rw [← hcol]; change 1 * u j + slope D (D.edge e s) * v j = (basisRows B j) (D.edge e s)
    simpa [mul_comm] using (h j (D.edge e s) ⟨s,rfl⟩).symm

theorem descent_of_faithfulness (h : ∀ᵐ x ∂P, Closed (O.layout.sample x) → ∀ (r : ℕ)
    (B : Module.Basis (Fin r) ℝ (Y (O.layout.sample x))), Faithful (O.layout.sample x) r B) :
    DescentStatement O := by
  intro he hconn hc
  obtain ⟨r,hr,Q,hQ,hB,hoff,hmove,hchart⟩ := BasisFront30.exists_basis_front O he hc
  have hm : FixedCocycle.RealChanges O Q := by
    intro g
    filter_upwards [] with x
    obtain ⟨A,hA⟩ := hmove g x
    refine ⟨A.val,fun _ => 1,A.isUnit,fun _ => one_ne_zero,?_⟩
    intro j i; rw [one_mul]; exact congrArg (fun m : Matrix (Fin r) ℕ ℝ => m j i) hA
  have geo : ∀ᵐ x ∂P, RealGeometry O Q x := by
    filter_upwards [hB, hc, h] with x ⟨B,hx⟩ hc h
    exact real_geometry O Q x B hx (hoff x) (h hc r B)
  obtain ⟨K,hK,D,J,H⟩ := fixed_field O Q (jointErgodic_of_ergodicVAdd he) hQ hchart hm geo hconn
  exact ⟨r,hr,K,hK,⟨D.point,H.hcol,J.pgl,H.hmove,H.mul,H.carries,H.nz,H.distinct,H.spans,H.pencils,H.cap⟩⟩

end
end Erdos101.Descent30
