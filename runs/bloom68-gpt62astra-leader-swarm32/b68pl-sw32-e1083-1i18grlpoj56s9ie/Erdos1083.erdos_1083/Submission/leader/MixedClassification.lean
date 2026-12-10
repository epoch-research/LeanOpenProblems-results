import Submission.MixedBasis
import Submission.MixedWitness

/-! # The exceptional stationary case for an actual generically sheared component

All of the field mixing, the tangent basis, and the projection collision tests follow
from the single stationary kernel identity in physical `(b,a)` coordinates.  The same
Cayley chart chosen beforehand can therefore be used throughout the component tree.
-/

noncomputable section
namespace Erdos1083.MixedFrameField
open Set Matrix MvPolynomial Module TangentJacobian
open scoped Matrix

section Dimension
variable {k E L σ : Type} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]

/-- Intrinsic and mixed dimensions agree for the given descended kernel. -/
theorem trdeg_eq_of_ker_eq_map [Finite σ] (v : σ → L) (I : Ideal (MvPolynomial σ k))
    (hI : RingHom.ker (aeval (R:=E) v).toRingHom = I.map (BaseChange.newCoeffs E))
    (hgen : IntermediateField.adjoin E (range v) = ⊤) :
    Algebra.trdeg k (pointField k v) = Algebra.trdeg E L := by
  obtain ⟨j, z,hz,hm,_⟩ := exists_mixed_basis v I hI hgen
  exact hz.cardinalMk_eq_trdeg.symm.trans hm.cardinalMk_eq_trdeg

end Dimension

variable {k E L : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field E] [Algebra k E] [Field L] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    {d : ℕ}

/-- The visible difference as an expression in the ambient point-field coordinates. -/
def light (U : Matrix (Fin d) (Fin d) E) (v : Fin d ⊕ Fin d → L) : Fin d → L :=
  v ∘ Sum.inl - U.map (algebraMap E L) *ᵥ (v ∘ Sum.inr)

/-- Stationary component in the high-dimensional case.  One nonzero wall equation for
`b-Ua` forces dimension exactly `d`. It gives a constant affine maximal-null plane plus
a marked *actual* source coordinate completing `d-1` actual light coordinates to a
transcendence basis over the chart field. No intermediate-field, basis, rank, or
separability assumptions remain. -/
theorem exception_of_constant_kernel (hd : 2 ≤ d) (hbig : (d : Cardinal) ≤ Algebra.trdeg E L)
    (v : Fin d ⊕ Fin d → L) (I : Ideal (MvPolynomial (Fin d ⊕ Fin d) k))
    (hI : RingHom.ker (aeval (R:=E) v).toRingHom = I.map (BaseChange.newCoeffs E))
    (hgen : IntermediateField.adjoin E (range v) = ⊤)
    (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1)
    (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u)
    {G : MvPolynomial (Fin d) E} (hG : G ≠ 0)
    (hw : aeval (light (signedCayley t sgn u) v) G = 0) :
    Algebra.trdeg E L = d ∧
    (∃ P : WittPivot.Plane k (Fin d),
      P.Rel (pointCoord k v ∘ Sum.inr) (pointCoord k v ∘ Sum.inl) ∧
        IsTranscendenceBasis k (P.p (pointCoord k v ∘ Sum.inr) (pointCoord k v ∘ Sum.inl))) ∧
    ∃ (e : Fin (d-1) ↪ Fin d) (i : Fin d),
      AlgebraicIndependent E (light (signedCayley t sgn u) v ∘ e) ∧
      IsTranscendenceBasis E (Fin.cons (v (.inr i)) (light (signedCayley t sgn u) v ∘ e) : Fin (d-1+1) → L) := by
  let W := pointField k v
  let x : Fin d → W := pointCoord k v ∘ Sum.inr
  let y : Fin d → W := pointCoord k v ∘ Sum.inl
  let U := signedCayley t sgn u
  have hxy : range x ∪ range y = range (pointCoord k v) := by
    ext a; constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inr i,rfl⟩
      · exact ⟨.inl i,rfl⟩
    · rintro ⟨i,rfl⟩; cases i with
      | inl i => exact Or.inr ⟨i,rfl⟩
      | inr i => exact Or.inl ⟨i,rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W := hxy ▸ algebraic_pointCoord k v
  have : CharZero E := Algebra.charZero_of_charZero k E
  have : CharZero L := Algebra.charZero_of_charZero k L
  have : CharZero W := Algebra.charZero_of_charZero k W
  obtain ⟨j,z,hz,hm,_⟩ := exists_mixed_basis v I hI hgen
  have hj : Algebra.trdeg E L = (j:Cardinal) := hm.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)
  have hjd : d ≤ j := by exact_mod_cast hbig.trans_eq hj
  have htest : TangentSlices.CollisionTest W (U.map (algebraMap E L)) := by
    have hh := signedCayley_spec_of_ker_eq_map v I hI t sgn hs u hu
    exact fun _ => CayleyTangent.NoSmallCenter.eq_zero_of_collision _ hh.1 hh.2.2
  obtain ⟨he,hplane,hbasis⟩ := TangentClassification.exception_of_wall hd hjd hz hm U htest x y hG hw
  exact ⟨hj.trans (congrArg Nat.cast he), hplane,hbasis⟩

end Erdos1083.MixedFrameField
