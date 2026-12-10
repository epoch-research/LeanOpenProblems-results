import Submission.Proof.ChordDivisorGlue
import Submission.Proof.ChordDivisorOrder
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # A Laurent chart at any pair of separate generic sheets

There is no evaluation of a mixed field at `t = s`. The residue map is used
only on the power-series ring. The mixed field maps to its *fraction field*,
with `t` sent exactly to `b(t) + X`. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField PowerSeries
open scoped LaurentSeries PowerSeries
variable {k Ω K L : Type*} [Field k] [Field Ω] [Field K] [Field L]
  [Algebra k Ω] [Algebra k K] [Algebra k L]

/-- The ordinary rational parameter embedding. -/
def ratAt {s : L} (hs : Transcendental k s) : RatFunc k →ₐ[k] L :=
  (k⟮s⟯).val.comp (RatFunc.algEquivOfTranscendental s hs).toAlgHom

@[simp] theorem ratAt_X {s : L} (hs : Transcendental k s) : ratAt hs RatFunc.X = s :=
  RatFunc.algEquivOfTranscendental_X s hs

/-- Choose the image of the parameter in the residue field. Further choices
of residue sheet can be made by precomposing with parameter-fixing automorphisms. -/
theorem exists_sheet [IsAlgClosed K] {t : L} (ht : Parameter k t) {z : K}
    (hz : Transcendental k z) : ∃ b : L →ₐ[k] K, b t = z := by
  have := ht.alg
  let e := RatFunc.algEquivOfTranscendental t ht.trans
  let g := (ratAt hz).comp e.symm.toAlgHom
  obtain ⟨b,hb⟩ := (IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L)) g
  have h := AlgHom.congr_fun hb (e RatFunc.X)
  change b (e RatFunc.X : L) = ratAt hz (e.symm (e RatFunc.X)) at h
  rw [e.symm_apply_apply, ratAt_X, show (e RatFunc.X : L) = t from ratAt_X ht.trans] at h
  exact ⟨b,h⟩

/-- Constants followed by the Laurent inclusion. We fix this scalar map
explicitly to avoid diamonds through polynomial and rational functions. -/
def asLaurent : K⟦X⟧ →ₐ[k] K⸨X⸩ := ⟨HahnSeries.ofPowerSeries ℤ K, fun _ ↦ rfl⟩

def frozen (j : L →ₐ[k] K) : L →ₐ[k] K⸨X⸩ :=
  (asLaurent (k := k)).comp ⟨C.comp j.toRingHom, fun c ↦ by simp [PowerSeries.algebraMap_apply]⟩

/-- Transcendence over the *whole* frozen field, even when `z` belongs to it. -/
theorem apart_line (j : L →ₐ[k] K) (z : K) :
    Apart (frozen j) ((C z + X : K⟦X⟧) : K⸨X⸩) := by
  let _ : Algebra L K⸨X⸩ := (frozen j).toRingHom.toAlgebra
  change Transcendental L _
  intro h
  have ha := h.ringHom_of_comp_eq j.toRingHom (RingHom.id K⸨X⸩) j.injective
    (B := K⸨X⸩) (RingHom.ext fun _ ↦ rfl)
  change IsAlgebraic K ((C z + X : K⟦X⟧) : K⸨X⸩) at ha
  let p : Polynomial K →ₐ[K] K⟦X⟧ := ⟨Polynomial.coeToPowerSeries.ringHom,
    fun x ↦ by simp⟩
  let l := (asLaurent (k := K)).comp p
  have hl : Function.Injective l := HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective K)
  apply Polynomial.transcendental_X K ((isAlgebraic_algHom_iff l hl).mp ?_)
  have he : l Polynomial.X = ((C z + X : K⟦X⟧) : K⸨X⸩) - algebraMap K K⸨X⸩ z := by
    change (HahnSeries.ofPowerSeries ℤ K) (Polynomial.X : Polynomial K) =
      (HahnSeries.ofPowerSeries ℤ K) (C z + X) - (HahnSeries.ofPowerSeries ℤ K) (C z)
    rw [map_add, add_sub_cancel_left, Polynomial.coe_X]
  rw [he]; exact ha.sub (isAlgebraic_algebraMap _)

variable (A B : IntermediateField k Ω)

/-- Compatible embeddings of the *given* scalar fields and their compositum.
The moving embedding is regular at zero on its entire domain. -/
structure Chart (a : A →ₐ[k] K) (b : B →ₐ[k] K) (t : B) where
  embed : ↥(A ⊔ B) →ₐ[k] K⸨X⸩
  germ : B →ₐ[k] K⟦X⟧
  onLeft : ∀ x, embed (left A B x) = ((C (a x) : K⟦X⟧) : K⸨X⸩)
  onRight : ∀ y, embed (right A B y) = ((germ y : K⟦X⟧) : K⸨X⸩)
  line : germ t = C (b t) + X
  residue : ∀ y, constantCoeff (germ y) = b y
  deriv : Derivation k B B
  normalized : deriv t = 1
  tangent : ∀ y, coeff 1 (germ y) = b (deriv y)

theorem chart [IsAlgClosed k] [CharZero k] {t : B} (ht : Parameter k t)
    (hind : Separate A B) (a : A →ₐ[k] K) (b : B →ₐ[k] K) :
    Nonempty (Chart A B a b t) := by
  have := Algebra.charZero_of_charZero k B
  obtain ⟨d,hd⟩ := Nonstationary.exists_derivation_one ht.trans
  obtain ⟨g,hg,hfit⟩ := SliceLine.exists_line_lift _ ht (AlgHom.id k B) b d
  have hline : g t = C (b t) + X := by simpa [SliceLine.linearSeries,hd] using hg ()
  let b' := (asLaurent (k := k)).comp g
  obtain ⟨f,hf,hf'⟩ := glue A B ht hind (frozen a) b' (by
    change Apart (frozen a) ((g t : K⟦X⟧) : K⸨X⸩); rw [hline]; apply apart_line)
  refine ⟨⟨f,g,hf,hf',hline,fun y ↦ ?_,d,hd,fun y ↦ ?_⟩⟩
  · simpa [coeff_zero_eq_constantCoeff,SliceLine.linearSeries,sub_eq_zero] using
      ((SliceLine.mem_jetIdeal_iff _).mp (hfit y)).1
  · simpa [SliceLine.linearSeries,coeff_C,sub_eq_zero] using
      ((SliceLine.mem_jetIdeal_iff _).mp (hfit y)).2

end
end Audit104.ChordDivisor
