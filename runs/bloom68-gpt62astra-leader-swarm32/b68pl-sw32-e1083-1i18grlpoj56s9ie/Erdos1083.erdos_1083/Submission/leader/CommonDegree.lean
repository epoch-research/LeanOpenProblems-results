import Submission.ProjectionUpper
import Submission.ProjectionLower
import Submission.AffineDegree

/-! # Existence of canonical degree witnesses for affine prime ideals -/

namespace Erdos1083
open MvPolynomial Module

namespace NormField

variable {K : Type*} [Field K] {d r : ℕ} {c : Fin r → Fin d → K}
variable (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]

/-- A finite projection computes the affine dimension of the original prime ideal. -/
theorem FiniteProjection.quot_dim (h : FiniteProjection c (fracCoord K I)) : Affine.dim K I = r := by
  let φ := IsScalarTower.toAlgHom K (MvPolynomial (Fin d) K ⧸ I) (funcField K I)
  let y := linParam c (quotCoord K I)
  have hφ : φ ∘ y = linParam c (fracCoord K I) := by
    ext i
    change φ (∑ j, c i j • quotCoord K I j) = ∑ j, c i j • φ (quotCoord K I j)
    simp
  have hy : IsTranscendenceBasis K y := IsTranscendenceBasis.of_comp φ
    (IsFractionRing.injective _ _) (hφ ▸ h.basis)
  simpa using Affine.dim_of_basis K I hy

/-- For an arbitrary finite projection of a prime, its field rank is a sharp upper
Hilbert coefficient and also an asymptotically sharp lower coefficient. -/
theorem FiniteProjection.hasDegree [Infinite K] (h : FiniteProjection c (fracCoord K I)) :
    Affine.HasDegree I (finrank (base K (linParam c (fracCoord K I))) (funcField K I)) := by
  have hd := h.quot_dim I
  refine ⟨fun n => ?_, ?_⟩
  · rw [hd]
    exact h.quotient_hilbert_upper I n
  · unfold Affine.Lower
    rw [hd]
    exact h.shifted_lower K I

theorem FiniteProjection.degree_eq [Infinite K] (h : FiniteProjection c (fracCoord K I)) :
    Affine.degree I = finrank (base K (linParam c (fracCoord K I))) (funcField K I) :=
  Affine.degree_eq_of_bounds (h.hasDegree I)

/-- One-prime specialization of simultaneous finite linear normalization. -/
theorem exists_projection [Infinite K] : ∃ r ≤ d, ∃ c : Fin r → Fin d → K,
    FiniteProjection c (fracCoord K I) := by
  obtain ⟨r, hr, c, hc⟩ := exists_simultaneous (K := K) (J := Unit)
    (fun _ => fracCoord K I) (fun _ => fracCoord_gen K I) (fun _ _ => rfl)
  exact ⟨r, hr, c, hc ()⟩

end NormField

namespace Affine

open BezoutCut NormField

variable {K σ τ : Type*} [Field K]

/-- A filtered algebra isomorphism of ambient polynomial rings preserves the full
quotient Hilbert function. Includes invertible affine changes of coordinates. -/
theorem hilb_eq_of_filteredEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    hilb I n = hilb (I.map e.toRingEquiv) n := by
  let J := I.map e.toRingEquiv
  let g := Ideal.quotientEquivAlg I J e rfl
  let W := slice I n
  have hm : W.map g.toLinearEquiv.toLinearMap = slice J n := by
    ext a
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨e p, (mem_restrictTotalDegree ..).mpr ((he p) ▸ (mem_restrictTotalDegree ..).mp hp),
        (Ideal.quotientEquivAlg_mk J e (I := I) rfl p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, rfl⟩ := e.surjective p
      exact ⟨Ideal.Quotient.mk I q, ⟨q, (mem_restrictTotalDegree ..).mpr
        ((he q) ▸ (mem_restrictTotalDegree ..).mp hp), rfl⟩,
        Ideal.quotientEquivAlg_mk J e (I := I) rfl q⟩
  exact (W.equivMapOfInjective g.toLinearEquiv.toLinearMap g.injective).finrank_eq.trans
    (congrArg (fun V : Submodule K _ => finrank K V) hm)

/-- The quotient dimension is independent of the affine presentation. -/
theorem dim_eq_of_equiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (I : Ideal (MvPolynomial σ K)) : dim K I = dim K (I.map e.toRingEquiv) := by
  have h := (Ideal.quotientEquivAlg I (I.map e.toRingEquiv) e rfl).lift_trdeg_eq
  simpa only [dim, Cardinal.toNat_lift] using congrArg Cardinal.toNat h

theorem hasDegree_iff_of_filteredEquiv (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K)
    (he : ∀ p, (e p).totalDegree = p.totalDegree) (I : Ideal (MvPolynomial σ K)) {q : ℕ} :
    HasDegree I q ↔ HasDegree (I.map e.toRingEquiv) q := by
  have hd := dim_eq_of_equiv e I
  have H := hilb_eq_of_filteredEquiv e he I
  constructor <;> intro h
  · exact ⟨by simpa only [Upper, ← hd, ← H] using h.upper,
      by simpa only [Lower, ← hd, ← H] using h.lower⟩
  · exact ⟨by simpa only [Upper, hd, H] using h.upper,
      by simpa only [Lower, hd, H] using h.lower⟩

/-- Every affine prime over an infinite field has a sharp degree witness, for *any*
finite variable index type (thus also for products, visible/hidden splits and slices). -/
theorem exists_hasDegree_of_prime [Infinite K] [Finite σ] (I : Ideal (MvPolynomial σ K))
    [I.IsPrime] : ∃ e, HasDegree I e := by
  classical
  let := Fintype.ofFinite σ
  let E := Fintype.equivFin σ
  let e := renameEquiv K E
  let J := I.map e.toRingEquiv
  have : J.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
  obtain ⟨r, _, c, hc⟩ := exists_projection J
  exact ⟨_, (hasDegree_iff_of_filteredEquiv e (totalDegree_renameEquiv E) I).mpr (hc.hasDegree J)⟩

/-- Canonical degree with both Hilbert inequalities; no witnesses must be supplied
by downstream cuts or base-locus arguments. -/
theorem hasDegree_of_prime [Infinite K] [Finite σ] (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    HasDegree I (degree I) := hasDegree_degree (exists_hasDegree_of_prime I)

/-- Unconditional affine hypersurface Bézout bound on the sum of degrees of any
selected set of components (the choice may omit any others). -/
theorem degree_cut_le [Infinite K] [Fintype σ] (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    (f : MvPolynomial σ K) (hf : f ∉ I) (J : Finset (Ideal (MvPolynomial σ K)))
    (hJ : ∀ p ∈ J, p ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    (∑ p ∈ J, degree p) ≤ f.totalDegree * degree I :=
  sum_degree_components I f hf J hJ (exists_hasDegree_of_prime I)
    (fun p hp => letI := (hJ p hp).isPrime; exists_hasDegree_of_prime p)

end Affine
end Erdos1083
