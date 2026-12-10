import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Transport of finite relations of Kähler differentials

Over a field `E`, the `E`-linear dual of `Ω[E⁄k]` separates points. Thus testing
`∑ i, s i • d(z i)` against all `E`-valued `k`-derivations suffices to show it is zero.
The resulting relation can be evaluated along any `k`-algebra map `E →ₐ[k] Ω`, even
when the target derivation does not preserve the image of `E`. No characteristic
assumption is needed.
-/

namespace Erdos104.TransportForms

open KaehlerDifferential (D)

variable {k E : Type*} [CommRing k] [Field E] [Algebra k E]
variable {ι : Type*} [Fintype ι]

/-- A finite one-form over a field vanishes if every scalar-valued derivation kills it. -/
theorem sum_smul_D_eq_zero (z s : ι → E)
    (h : ∀ δ : Derivation k E E, ∑ i, s i * δ (z i) = 0) :
    ∑ i, s i • D k E (z i) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff E _).mp
  intro ℓ
  simpa [smul_eq_mul] using h (KaehlerDifferential.linearMapEquivDerivation k E ℓ)

variable {Ω : Type*} [CommRing Ω] [Algebra k Ω]

/-- Evaluate a vanishing one-form along `h'` using a derivation of its target.
The scalar action on `Ω` is taken along `h'`, not a preassigned algebra map. -/
theorem transport_sum_of_form {A : Type*} [CommRing A] [Algebra k A] (z s : ι → A)
    (h : ∑ i, s i • D k A (z i) = 0) (h' : A →ₐ[k] Ω) (δ : Derivation k Ω Ω) :
    ∑ i, h' (s i) * δ (h' (z i)) = 0 := by
  let : Algebra A Ω := h'.toAlgebra
  have : IsScalarTower k A Ω := .of_algebraMap_eq' h'.comp_algebraMap.symm
  change ∑ i, algebraMap A Ω (s i) * δ (algebraMap A Ω (z i)) = 0
  simpa [Algebra.smul_def] using congrArg (δ.compAlgebraMap A).liftKaehlerDifferential h

/-- A finite relation tested on `E` transfers to every derivation after any `k`-algebra map. -/
theorem transport_sum (z s : ι → E)
    (h : ∀ δ : Derivation k E E, ∑ i, s i * δ (z i) = 0)
    (h' : E →ₐ[k] Ω) (δ : Derivation k Ω Ω) :
    ∑ i, h' (s i) * δ (h' (z i)) = 0 :=
  transport_sum_of_form z s (sum_smul_D_eq_zero z s h) h' δ

section Three

variable {z₁ z₂ z₃ s₁ s₂ s₃ : E}
variable (h : ∀ δ : Derivation k E E, s₁ * δ z₁ + s₂ * δ z₂ + s₃ * δ z₃ = 0)
include h

private theorem sum_fin_three (δ : Derivation k E E) :
    ∑ i : Fin 3, ![s₁, s₂, s₃] i * δ (![z₁, z₂, z₃] i) = 0 := by
  simpa only [Fin.sum_univ_three, Matrix.cons_val] using h δ

/-- Three-term form of `sum_smul_D_eq_zero`, with no finite sums in the interface. -/
theorem three_smul_D_eq_zero :
    s₁ • D k E z₁ + s₂ • D k E z₂ + s₃ • D k E z₃ = 0 := by
  simpa only [Fin.sum_univ_three, Matrix.cons_val] using
    sum_smul_D_eq_zero ![z₁, z₂, z₃] ![s₁, s₂, s₃] (sum_fin_three h)

/-- Transport a three-term relation without having to package the slots as vectors. -/
theorem transport_three (h' : E →ₐ[k] Ω) (δ : Derivation k Ω Ω) :
    h' s₁ * δ (h' z₁) + h' s₂ * δ (h' z₂) + h' s₃ * δ (h' z₃) = 0 := by
  simpa only [Fin.sum_univ_three, Matrix.cons_val] using
    transport_sum ![z₁, z₂, z₃] ![s₁, s₂, s₃] (sum_fin_three h) h' δ

end Three

end Erdos104.TransportForms
