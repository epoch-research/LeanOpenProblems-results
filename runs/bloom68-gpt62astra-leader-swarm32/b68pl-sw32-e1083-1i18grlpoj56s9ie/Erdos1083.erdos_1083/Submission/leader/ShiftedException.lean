import Submission.ChartKernel
import Submission.NormField

/-! # Exceptional stationary loci in the stored shifted `(t,y)` chart

The shift only affects the one hidden mixed parameter, which becomes `yᵢ+cᵢ`. The
visible mixed parameters are unshifted chart coordinate variables. A specialization
of an owned bag can therefore use the original point/ray map directly.
-/

noncomputable section
namespace Erdos1083.ShiftedException
open MvPolynomial Matrix Set MixedFrameField NormField
open scoped Matrix

section Coords
variable {E A : Type*} [Field E] [CommRing A] [Algebra E A] {d : ℕ}

/-- Physical `(b,a)` expressed in the stored `(t=b-Ua,y=a-c)` chart, over any algebra. -/
def physical (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (p : Fin d ⊕ Fin d → A) : Fin d ⊕ Fin d → A :=
  Sum.elim (fun i => p (.inl i) + ∑ j, algebraMap E A (U i j) * (p (.inr j) + algebraMap E A (c j)))
    (fun j => p (.inr j) + algebraMap E A (c j))

/-- The inverse on coordinates. -/
def stored (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (v : Fin d ⊕ Fin d → A) : Fin d ⊕ Fin d → A :=
  Sum.elim (fun i => v (.inl i) - ∑ j, algebraMap E A (U i j) * v (.inr j))
    (fun j => v (.inr j) - algebraMap E A (c j))

@[simp] theorem stored_physical (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (p : Fin d ⊕ Fin d → A) :
    stored U c (physical U c p) = p := by
  funext i; cases i <;> simp [physical,stored]

@[simp] theorem physical_stored (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (v : Fin d ⊕ Fin d → A) :
    physical U c (stored U c v) = v := by
  funext i; cases i <;> simp [physical,stored]

@[simp] theorem eval_physicalPol (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (p : Fin d ⊕ Fin d → A) :
    (aeval p ∘ physical U c (X (R:=E))) = physical U c p := by
  funext i; cases i <;> simp [physical]

@[simp] theorem eval_storedPol (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (v : Fin d ⊕ Fin d → A) :
    (aeval v ∘ stored U c (X (R:=E))) = stored U c v := by
  funext i; cases i <;> simp [stored]

end Coords

section Chart
variable {E : Type} [Field E] {d : ℕ}
abbrev Pol (d : ℕ) (E : Type) [Field E] := MvPolynomial (Fin d ⊕ Fin d) E

/-- Generating presentation for any implementation of the hidden-shifted shear; no choice of
sign conventions or exact definitional forms of the two known shears is required. -/
structure IsShear (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (f : Pol d E →ₐ[E] Pol d E) : Prop where
  inl (i : Fin d) : f (X (.inl i)) = X (.inl i) + ∑ j, C (U i j) * (X (.inr j) + C (c j))
  inr (i : Fin d) : f (X (.inr i)) = X (.inr i) + C (c i)

namespace IsShear
variable {U : Matrix (Fin d) (Fin d) E} {c : Fin d → E} {f : MvPolynomial (Fin d ⊕ Fin d) E →ₐ[E] MvPolynomial (Fin d ⊕ Fin d) E}

theorem eq_aeval (h : IsShear U c f) : f = aeval (physical U c X) := by
  apply MvPolynomial.algHom_ext
  intro i; cases i with
  | inl i => simpa [physical] using h.inl i
  | inr i => simpa [physical] using h.inr i

set_option maxHeartbeats 1000000 in
theorem bijective (h : IsShear U c f) : Function.Bijective f := by
  let g : Pol d E →ₐ[E] Pol d E := aeval (stored U c X)
  have hfg : f.comp g = AlgHom.id _ _ := by
    rw [h.eq_aeval]
    apply MvPolynomial.algHom_ext
    intro i
    change aeval (R:=E) (physical U c (X (R:=E))) (g (X i)) = X i
    rw [show g (X i) = stored U c X i from aeval_X _ _]
    exact (congrFun (eval_storedPol U c (physical U c X)) i).trans (congrFun (stored_physical U c X) i)
  have hgf : g.comp f = AlgHom.id _ _ := by
    rw [h.eq_aeval]
    apply MvPolynomial.algHom_ext
    intro i
    change aeval (R:=E) (stored U c (X (R:=E))) (aeval (R:=E) (physical U c (X (R:=E))) (X i)) = X i
    rw [aeval_X]
    exact (congrFun (eval_physicalPol U c (stored U c X)) i).trans (congrFun (physical_stored U c X) i)
  exact ⟨(show Function.LeftInverse g f from fun x => DFunLike.congr_fun hgf x).injective,
    (show Function.RightInverse g f from fun x => DFunLike.congr_fun hfg x).surjective⟩

theorem transported_eq {L : Type*} [Field L] [Algebra E L] (h : IsShear U c f) (p : Fin d ⊕ Fin d → L) :
    transported p f = physical U c p := by
  ext i; rw [transported,h.eq_aeval,aeval_X]
  exact congrFun (eval_physicalPol U c p) i

end IsShear
end Chart

section Generic
variable {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}

@[simp] theorem light_physical {L : Type} [Field L] [Algebra E L] (U : Matrix (Fin d) (Fin d) E)
    (c : Fin d → E) (p : Fin d ⊕ Fin d → L) : light U (physical U c p) = p ∘ Sum.inl := by
  funext i
  simp [light,physical,Matrix.mulVec,dotProduct]

/-- Actual intrinsic generic point in the function field of the stored chart prime. -/
abbrev physGen (P : Ideal (Pol d E)) [P.IsPrime] (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) :=
  physical U c (fracCoord E P)

/-- Exact generic evaluation kernel at the stored coordinate variables. -/
theorem ker_frac (P : Ideal (Pol d E)) [P.IsPrime] :
    RingHom.ker (aeval (R:=E) (fracCoord E P)).toRingHom = P := by
  ext q; exact fracCoord_eval_eq_zero E P q

/-- Reframing the intrinsic generic point gives the original presentation, also for
specialization along owned points and rays using `ChartOwnership.unframe_ownership`. -/
@[simp] theorem stored_physGen (P : Ideal (Pol d E)) [P.IsPrime] (U : Matrix (Fin d) (Fin d) E)
    (c : Fin d → E) : stored U c (physGen P U c) = fracCoord E P := stored_physical ..

theorem trdeg_funcField (P : Ideal (Pol d E)) [P.IsPrime] :
    Algebra.trdeg E (funcField E P) = Algebra.trdeg E (Pol d E ⧸ P) := by
  rw [← trdeg_add_eq E (Pol d E ⧸ P), trdeg_eq_zero_iff.mpr
    (IsLocalization.isAlgebraic (funcField E P) (nonZeroDivisors (Pol d E ⧸ P))), add_zero]

/-- The affine-coordinate-ring dimension is exactly the mixed generic dimension. -/
theorem dim_eq (P : Ideal (Pol d E)) [P.IsPrime] :
    (((Algebra.trdeg E (Pol d E ⧸ P)).toNat : ℕ) : Cardinal) = Algebra.trdeg E (funcField E P) := by
  rw [trdeg_funcField]
  obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R:=E) (S:=Pol d E ⧸ P))
  simp [hn]

/-- A high-dimensional constant component of a visible wall in the actual shifted chart
is a maximal null plane and has a one-heavy mixed basis. The frame homomorphism is specified
just by the formulas on the chart variables, so different implementations can be used. -/
theorem exception_of_shifted_chart [IsAlgClosed k] [CharZero k]
    (hd : 2 ≤ d) (P : Ideal (Pol d E)) [P.IsPrime]
    (hbig : d ≤ (Algebra.trdeg E (Pol d E ⧸ P)).toNat)
    (J : Ideal (Pol d k)) (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1)
    (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u) (c : Fin d → E)
    (f : Pol d E →ₐ[E] Pol d E) (hf : IsShear (signedCayley t sgn u) c f)
    (hP : (J.map (BaseChange.newCoeffs E)).map f.toRingHom = P)
    {G : MvPolynomial (Fin d) E} (hG : G ≠ 0) (hW : MvPolynomial.rename Sum.inl G ∈ P) :
    let v := physGen P (signedCayley t sgn u) c
    (Algebra.trdeg E (Pol d E ⧸ P)).toNat = d ∧
    (∃ H : WittPivot.Plane k (Fin d), H.Rel (pointCoord k v ∘ Sum.inr) (pointCoord k v ∘ Sum.inl) ∧
      IsTranscendenceBasis k (H.p (pointCoord k v ∘ Sum.inr) (pointCoord k v ∘ Sum.inl))) ∧
    ∃ (e : Fin (d-1) ↪ Fin d) (i : Fin d),
      AlgebraicIndependent E (fun j => fracCoord E P (.inl (e j))) ∧
      IsTranscendenceBasis E (Fin.cons (fracCoord E P (.inr i) + algebraMap E (funcField E P) (c i))
        (fun j => fracCoord E P (.inl (e j))) : Fin (d-1+1) → funcField E P) := by
  let U := signedCayley t sgn u
  let z := fracCoord E P
  let v := physGen P U c
  have htrans : transported z f = v := hf.transported_eq _
  have hI : RingHom.ker (aeval (R:=E) v).toRingHom = J.map (BaseChange.newCoeffs E) := htrans ▸
    ker_transported z f hf.bijective _ P (ker_frac P) hP
  have hgen : IntermediateField.adjoin E (range v) = ⊤ := htrans ▸
    (adjoin_transported z f hf.bijective.2).trans (fracCoord_gen E P)
  have hhigh : (d:Cardinal) ≤ Algebra.trdeg E (funcField E P) := by rw [←dim_eq]; exact_mod_cast hbig
  have hl : light U v = z ∘ Sum.inl := light_physical ..
  have hw : aeval (light U v) G = 0 := by
    rw [hl, ← MvPolynomial.aeval_rename]; exact (fracCoord_eval_eq_zero ..).mpr hW
  obtain ⟨hD,hplane,e,i,hi,hb⟩ := exception_of_constant_kernel hd hhigh v J hI hgen t sgn hs u hu hG hw
  change AlgebraicIndependent E (light U v ∘ e) at hi
  rw [hl] at hi
  change IsTranscendenceBasis E (Fin.cons (v (.inr i)) (light U v ∘ e) : Fin (d-1+1) → _) at hb
  rw [hl] at hb
  exact ⟨by exact_mod_cast (dim_eq P).trans hD, hplane,e,i,hi,hb⟩

end Generic
end Erdos1083.ShiftedException
