import Submission.PhysicalChart21
import Submission.BasisGauge8
import Submission.ArithmeticGauge24

/-! From the synchronized *basis* of the actual stationary window, derive both
the Borel projective frame and an actual invertible chart-change matrix. The
matrix's class is the required conjugated original projectivity, not just an
unrelated finite-place similarity. No global GL cocycle is asserted. -/
noncomputable section
namespace E101PhysicalChart21
open Filter MeasureTheory NumberField Erdos101.Ordinary29 E101QuotChart24 E101Minimal24
open E101ChosenCut21 E101GoodReduction Erdos101.BasisGauge8
open scoped E101Minimal24 MatrixGroups
variable {K : Type*} [Field K] {d : ℕ}

/-- Old standard columns written in the new chart-coordinates. -/
def basisGL (B : Module.Basis (Fin d) K (Fin d → K)) : GL (Fin d) K := linIso.symm B.equivFun

lemma mat_eq (B D : Module.Basis (Fin d) K (Fin d → K)) (p : PGL(d,K)) :
    mat B D (linearRep p) = basisGL D * E101ArithmeticWork21.rep p * (basisGL B)⁻¹ := by
  apply linIso.injective
  rw [map_mul,map_mul,map_inv]
  apply LinearEquiv.ext
  intro v
  simp only [basisGL,MulEquiv.apply_symm_apply,LinearEquiv.mul_apply]
  change (mat B D (linearRep p)) • v = D.equivFun (linearRep p (B.equivFun.symm v))
  exact mat_apply B D (linearRep p) v

local instance : MeasurableSpace (Module.Basis (Fin d) K (Fin d → K)) := ⊤

variable [NumberField K] {Ω : Type*} [MeasurableSpace Ω] [AddAction Site Ω] {μ : Measure Ω}

/-- The exact projective and placewise parts of f23's admissible rechart
hypothesis (the latter is f598's `Away` with its definition unfolded). -/
abbrev FixedFrame (p : Site → Ω → PGL(d,K)) : Prop :=
  ∃ f : Ω → PGL(d,K), Measurable f ∧ ∃ S : Finset (FinitePlace K), ∀ g : Site, ∀ᵐ y ∂μ,
    ∃ M : GL (Fin d) K, Matrix.ProjGenLinGroup.mk M = f (g +ᵥ y) * p g y * (f y)⁻¹ ∧
      ∀ v ∉ S, ∃ c : ℝ, ∀ z : Fin d → K, E101Gauge24.placeSup v (E101Fiber24.linear M z) = c * E101Gauge24.placeSup v z

/-- No assumed frame, conjugating matrices or place exponents. Use the discrete
basis σ-algebra guaranteed by `global_atLoc` and the f960 *actual* mat and away. -/
theorem fixedFrame_of_global [Nonempty (Fin d)] {p : Site → Ω → PGL(d,K)} (G : Global (μ := μ) p) :
    FixedFrame (μ := μ) p := by
  obtain ⟨S,b,hb,cov⟩ := G
  let f (x : Ω) := Matrix.ProjGenLinGroup.mk (basisGL (b x))
  have hf : Measurable f := (Measurable.of_discrete (f := fun B => Matrix.ProjGenLinGroup.mk (basisGL B))).comp hb
  refine ⟨f,hf,S,fun g => (cov g).mono ?_⟩
  intro y hy
  refine ⟨mat (b y) (b (g +ᵥ y)) (linearRep (p g y)),?_,away S S (Finset.Subset.refl _) (b y) (b (g +ᵥ y)) _ hy⟩
  rw [mat_eq,map_mul,map_mul,map_inv,E101ArithmeticWork21.mk_rep]

end E101PhysicalChart21
