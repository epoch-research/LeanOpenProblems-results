import Submission.GaussianGerm
import Submission.PencilSnapshot
import Submission.FF.FFHeightEquiv

/-! A concrete one-variable complex motion with native geometric heights and two real snapshots. -/

open Set IntermediateField TauCeti Erdos104.Gaussian
open scoped Erdos104.Gaussian

namespace Erdos104.Pencil

variable {k U : Type*} [Field k] [Field U] [LinearOrder U] [IsStrictOrderedRing U] [Algebra k U]
  {F : IntermediateField k U} (p : CommonLine F)

namespace CommonLine

abbrev C := G p.B
abbrev K := G p.L

/-- Both observations use ordinary complexification of an actual real placement. -/
def first : p.K →ₐ[p.C] G U := complexifyAlg (p.L.val.restrictScalars p.B)
def second : p.K →ₐ[p.C] G U := complexifyAlg p.view

theorem closedConstants [IsAlgClosed (G U)] : IsAlgClosed p.C := isAlgClosed_of_relativelyClosed p.closedB

theorem functionField : IsFunctionField p.C p.K := by
  have h1 : Algebra.EssFiniteType p.B p.B⟮p.t⟯ := essFiniteType_iff.mpr (fg_adjoin_of_finite (finite_singleton p.t))
  have h2 : IsFunctionField p.B p.B⟮p.t⟯ := isFunctionField_iff_trdeg_eq_one.mpr
    (TauCeti.Algebra.trdeg_adjoin_eq_one_of_transcendental p.ht)
  have := p.finiteL
  have h3 : IsFunctionField p.B p.L := h2.finite_extension
  have h4 : IsFunctionField p.B p.K := h3.finite_extension
  have := h4.essFiniteType
  have := Algebra.EssFiniteType.of_comp p.B p.C p.K
  rw [isFunctionField_iff_trdeg_eq_one]
  let : SMul p.C p.K := (Gaussian.liftAlg p.B p.L).toSMul
  have : FaithfulSMul p.C p.K := (faithfulSMul_iff_algebraMap_injective p.C p.K).mpr (algebraMap p.C p.K).injective
  have H := lift_trdeg_add_eq p.B p.C p.K
  rw [trdeg_eq_zero_iff.mpr inferInstance,h4.trdeg_eq_one] at H
  simpa using H

/-- Include old scalar and site labels faithfully in the single real motion field. -/
def realIn : F →+* p.L := Subfield.inclusion p.containsF

def splitSite (a : F × F) : p.K := ⟨p.realIn a.1,p.realIn a.2⟩

omit [LinearOrder U] [IsStrictOrderedRing U] in
theorem splitSite_injective : Function.Injective p.splitSite := by
  intro x y h
  exact Prod.ext (p.realIn.injective (congrArg QuadraticAlgebra.re h))
    (p.realIn.injective (congrArg QuadraticAlgebra.im h))

def dsq (a b : F × F) : F := (a.1-b.1)^2+(a.2-b.2)^2

theorem splitSite_dist (a b : F × F) :
    (p.splitSite a - p.splitSite b)*(bar _ (p.splitSite a)-bar _ (p.splitSite b)) =
    algebraMap p.L p.K (p.realIn (dsq a b)) := by
  ext <;> simp [dsq,splitSite,pow_two] <;> ring

theorem unit_bars (a q : F × F) (h : dsq a q = 1) :
    (p.splitSite a - p.splitSite q)*(bar _ (p.splitSite a)-bar _ (p.splitSite q)) = 1 := by
  rw [p.splitSite_dist,h,map_one,map_one]

theorem preserved_dist (a b : F × F) (h : Transcendental k (dsq a b)) :
    Transcendental p.C ((p.splitSite a - p.splitSite b)*(bar _ (p.splitSite a)-bar _ (p.splitSite b))) := by
  rw [p.splitSite_dist]
  intro ha
  have halg := ha.restrictScalars p.B
  apply p.preserved _ h
  have hR := (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom p.B p.L p.K)
    (algebraMap p.L p.K).injective).mp halg
  exact hR.algHom (p.L.val.restrictScalars p.B)

theorem two_dist (a b : F × F) (h : Transcendental k (dsq a b)) :
    let D := (p.splitSite a-p.splitSite b)*(bar _ (p.splitSite a)-bar _ (p.splitSite b))
    p.second D ≠ p.first D := by
  dsimp only
  rw [p.splitSite_dist]
  intro hD
  exact p.mobile _ h (congrArg QuadraticAlgebra.re hD)

theorem equal_split_heights (s : p.K) : FFHeight.height p.C (bar _ s) = FFHeight.height p.C s :=
  FFHeight.height_map (bar p.B) (bar p.L) bar_algebraMap s

end CommonLine
end Erdos104.Pencil
