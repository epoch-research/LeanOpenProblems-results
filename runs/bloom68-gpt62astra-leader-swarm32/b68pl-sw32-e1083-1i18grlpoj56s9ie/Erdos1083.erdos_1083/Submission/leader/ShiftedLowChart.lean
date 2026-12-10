import Submission.LightTerminal
import Submission.ShiftedDimension
import Submission.ShiftedExceptionSamples

/-! # Light charts for low-dimensional horizontal components in shifted samples -/

namespace Erdos1083.ShiftedLowChart

open MvPolynomial MixedFrameField

variable {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}

/-- The two polynomial coordinate changes agree, including the constant hidden shift. -/
theorem shear_eq (U : Matrix (Fin d) (Fin d) E) (c : Fin d → k) :
    LightProjection.shear U (algebraMap k E ∘ c) = ShiftedSamples.shear U c := by
  apply MvPolynomial.algHom_ext
  rintro (j | i)
  · simpa [LightProjection.shear, LightProjection.intrinsic, Algebra.smul_def] using
      (ShiftedSamples.shear_visible U c j).symm
  · simpa [LightProjection.shear, LightProjection.intrinsic] using
      (ShiftedSamples.shear_hidden U c i).symm

/-- Data for the light projection on the descended ideal, obtained using only the
shifted-prime equation and low dimension of the prime upstairs. -/
theorem low_data (U : Matrix (Fin d) (Fin d) E) (c : Fin d → k)
    (P : Ideal (MvPolynomial (Fin d ⊕ Fin d) E)) [P.IsPrime] (hsmall : Affine.dim E P < d)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k))
    (hP : (J.map (MvPolynomial.map (algebraMap k E))).map (ShiftedSamples.shear U c) = P) :
    J.IsPrime ∧ Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) < (d : Cardinal) ∧
    (J.map (MvPolynomial.map (algebraMap k E))).map
      (LightProjection.shear U (algebraMap k E ∘ c)) ≤ P := by
  obtain ⟨hj,hd⟩ := ShiftedException.prime_and_trdeg_of_chart P J U _ _
    (ShiftedException.isShear_samples U c) hP
  change Algebra.trdeg k (MvPolynomial (Fin d ⊕ Fin d) k ⧸ J) = (Affine.dim E P : Cardinal) at hd
  exact ⟨hj, hd.trans_lt (by exact_mod_cast hsmall), by rw [shear_eq, hP]⟩

/-- A low-dimensional horizontal prime on the signed generic Cayley frame has a
full light chart in the actual Kummer terminal weights. No primality or dimension
hypothesis on the descended ideal `J` is needed. -/
theorem low_chart [CharZero E] (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u)
    (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1) (c : Fin d → k)
    (P : Ideal (MvPolynomial (Fin d ⊕ Fin d) E)) [P.IsPrime] (hsmall : Affine.dim E P < d)
    (J : Ideal (MvPolynomial (Fin d ⊕ Fin d) k))
    (hP : (J.map (MvPolynomial.map (algebraMap k E))).map
      (ShiftedSamples.shear (signedCayley t sgn u) c) = P) (D : ℕ) :
    Nonempty (TerminalSampling.LightChart P (Sum.elim (fun _ : Fin d => 1) (fun _ : Fin d => D))
      (Affine.dim E P)) := by
  obtain ⟨hj,hd,hjP⟩ := low_data _ c P hsmall J hP
  let _ : J.IsPrime := hj
  exact LightTerminal.of_shear u hu t sgn hs _ J hd P hjP _ (fun _ => rfl)

end Erdos1083.ShiftedLowChart
