import Submission.LightCayley
import Submission.TerminalSampling
import Submission.AffineDim

/-! # Light function-field parameters in the actual Kummer terminal chart -/
namespace Erdos1083.LightTerminal
open MvPolynomial TerminalSampling KummerPieces NormField

variable {F τ : Type*} [Field F] [Fintype τ] {d r : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Transport a scale-respecting finite projection in the actual quotient field to a
`LightChart` indexed by the prime's affine dimension (not an arbitrary parameter count). -/
theorem of_parameters (P : Ideal (MvPolynomial (Fin d ⊕ τ) F)) [P.IsPrime]
    {b : Fin r → Fin d → F}
    (hp : LightProjection.Parameters (F:=F) (fracCoord F P)
      fun j ↦ aeval (fracCoord F P) (LightProjection.light b j))
    (w : Fin d ⊕ τ → ℕ) (hl : ∀ j, w (.inl j) = 1) :
    Nonempty (LightChart P w (Affine.dim F P)) := by
  let q : Fin r → MvPolynomial (Fin d ⊕ τ) F := LightProjection.light b
  let A := MvPolynomial (Fin d ⊕ τ) F ⧸ P
  let L := funcField F P
  let φ := IsScalarTower.toAlgHom F A L
  let y := (Ideal.Quotient.mkₐ F P) ∘ q
  have he : φ ∘ y = fun j ↦ aeval (fracCoord F P) (q j) :=
    funext fun j ↦ (fracCoord_eval F P (q j)).symm
  have hb : IsTranscendenceBasis F y := IsTranscendenceBasis.of_comp φ
    (IsFractionRing.injective _ _) (he ▸ hp.basis)
  have hd : Affine.dim F P = r := by simpa using Affine.dim_of_basis F P hb
  have hg : genericEval (L:=L) P = aeval (fracCoord F P) := AlgHom.ext fun p ↦ (fracCoord_eval F P p).symm
  have hfix j : lift w (X (Sum.inl j) : MvPolynomial (Fin d ⊕ τ) F) = X (.inl j) := by
    rw [lift_X, hl, pow_one]
  rw [hd]
  refine ⟨{ base := q, light := LightProjection.totalDegree_light_lift Sum.inl (lift w) hfix b,
            independent := ?_, finite := ?_, scaled := ?_ }⟩
  · rw [hg]; exact hp.basis.1
  · unfold lightBase
    rw [hg]; exact hp.finite
  · rw [hg]; intro u i; rw [aeval_X]; exact hp.scaled u i

/-- Low-dimensional horizontal component on the generic signed Cayley frame,
presented with the original intrinsic prime and the shifted-shear containment.
Permits any powers on hidden variables, which need not be off branch for this step. -/
theorem of_shear {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero E]
    (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → E)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k)) [J.IsPrime]
    (hd : Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) < (d : Cardinal))
    (P : Ideal (MvPolynomial (Fin d ⊕ Fin d) E)) [P.IsPrime]
    (hJ : (J.map (MvPolynomial.map (algebraMap k E))).map
      (LightProjection.shear (MixedFrameField.signedCayley t sgn u) c) ≤ P)
    (w : Fin d ⊕ Fin d → ℕ) (hl : ∀ j, w (.inl j) = 1) :
    Nonempty (LightChart P w (Affine.dim E P)) := by
  obtain ⟨r, _, b, hp⟩ := LightCayley.exists_chart_parameters (Ω:=AlgebraicClosure E)
    u hu t sgn hs c J hd P hJ
  exact of_parameters P hp w hl

end Erdos1083.LightTerminal
