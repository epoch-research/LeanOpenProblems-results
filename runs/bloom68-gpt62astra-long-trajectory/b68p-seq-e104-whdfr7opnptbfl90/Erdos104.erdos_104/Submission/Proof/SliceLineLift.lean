import Submission.Proof.SliceLineParameters
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Derivation.Basic

/-! # Lifting a prescribed first jet, keeping the parameter lines exact

Work modulo `T²` to begin with, not just modulo `T`. Formal smoothness over
`k[x_j]` lifts the entire first jet; the images of the parameters cannot change
during the lift because this is a lift of *algebra maps over that ring*.
-/
namespace Audit104.SliceLine
noncomputable section
open PowerSeries

private theorem complete_sq {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] :
    IsAdicComplete (I^2) R where
  haus' a ha := by
    apply IsHausdorff.haus' (I := I) a
    simp only [smul_eq_mul, Ideal.mul_top, ← pow_mul] at ha ⊢
    exact fun n ↦ (ha n).mono (Ideal.pow_le_pow_right (by omega))
  prec' f hf := by
    simp only [smul_eq_mul, Ideal.mul_top, ← pow_mul] at hf ⊢
    obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := I) f (fun {m n} h ↦ by
      simp only [smul_eq_mul, Ideal.mul_top]
      exact (hf h).mono (Ideal.pow_le_pow_right (by omega)))
    simp only [smul_eq_mul, Ideal.mul_top] at ha
    exact ⟨a, fun n ↦ (hf (show n ≤ 2*n by omega)).trans (ha (2*n))⟩

/-- The polynomial representative of a scalar and its first coefficient. -/
def linearSeries {K : Type*} [Field K] (z w : K) : K⟦X⟧ := C z + C w * X

/-- Precisely the congruence used to realize a first jet. -/
abbrev jetIdeal (K : Type*) [Field K] : Ideal K⟦X⟧ := (Ideal.span {X})^2

theorem mem_jetIdeal_iff {K : Type*} [Field K] (g : K⟦X⟧) :
    g ∈ jetIdeal K ↔ coeff 0 g = 0 ∧ coeff 1 g = 0 := by
  rw [jetIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]
  exact ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩, fun h i hi ↦ by
    interval_cases i <;> simp [h]⟩

variable {k E K L τ : Type*} [Field k] [Field E] [Field K] [Field L]
  [Algebra k E] [Algebra k L] [Algebra k K]

/-- No extension of `D` to the enlarged constant field: even the slopes in
`K` are frozen constants on the line. -/
def jetHom (j : E →ₐ[k] K) (D : Derivation k E E) : E →+* (K⟦X⟧ ⧸ jetIdeal K) where
  toFun a := Ideal.Quotient.mk _ (linearSeries (j a) (j (D a)))
  map_zero' := by simp [linearSeries]
  map_one' := by simp [linearSeries]
  map_add' a b := by simp [linearSeries]; ring
  map_mul' a b := by
    rw [← map_mul, Ideal.Quotient.eq, mem_jetIdeal_iff]
    simp [linearSeries, D.leibniz, smul_eq_mul, coeff_one_mul, coeff_zero_eq_constantCoeff,
      coeff_C]; ring

/-- Simultaneous first-jet and exact-line lifting theorem. It works over *any*
receiving field `K`. `L` can be the coordinate field even if `D` takes its
values outside `L`. -/
theorem exists_line_lift [CharZero L] (x : τ → L) (hx : IsTranscendenceBasis k x)
    (inc : L →ₐ[k] E) (j : E →ₐ[k] K) (D : Derivation k E E) :
    ∃ g : L →ₐ[k] K⟦X⟧,
      (∀ i, g (x i) = linearSeries (j (inc (x i))) (j (D (inc (x i))))) ∧
      ∀ a, g a - linearSeries (j (inc a)) (j (D (inc a))) ∈ jetIdeal K := by
  let R := MvPolynomial τ k
  let x' i := linearSeries (j (inc (x i))) (j (D (inc (x i))))
  let ev := (MvPolynomial.aeval (R := k) x).toRingHom
  let ev' := (MvPolynomial.aeval (R := k) x').toRingHom
  let : Algebra R L := ev.toAlgebra
  let : Algebra R K⟦X⟧ := ev'.toAlgebra
  have := parameters_etale hx
  have := complete_sq (I := (Ideal.span {X} : Ideal K⟦X⟧))
  let J := (jetHom j D).comp inc.toRingHom
  have comm : J.comp ev = (Ideal.Quotient.mk (jetIdeal K)).comp ev' := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev,ev',J,jetHom,linearSeries, PowerSeries.algebraMap_apply]
    · intro i; simp [J,ev,ev',jetHom,x']
  let j₂ : L →ₐ[R] (K⟦X⟧ ⧸ jetIdeal K) := ⟨J,RingHom.congr_fun comm⟩
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete j₂
  have hg' (r : R) : g (ev r) = ev' r := g.commutes r
  let g' : L →ₐ[k] K⟦X⟧ := ⟨g.toRingHom,fun a ↦ by
    change g ((algebraMap k L) a) = _
    simp⟩
  exact ⟨g',fun i ↦ by simpa [g',ev,ev'] using hg' (MvPolynomial.X i),
    fun a ↦ Ideal.Quotient.eq.mp (AlgHom.congr_fun hg a)⟩

end
end Audit104.SliceLine
