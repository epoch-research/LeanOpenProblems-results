import Submission.WeightedDescent
import Submission.LiftComponents
import Submission.KummerPieces

/-!
# Concrete Kummer geometry for weighted descent

The dimension is the transcendence dimension of the downstairs quotient. The
weight is the sum of the affine degrees of *all* minimal components of its
power-map inverse image (not the degree of the downstairs ideal). The only
Hilbert-theoretic input is existence of ordinary degree witnesses for primes.
-/

namespace Erdos1083.WeightedDescent

open MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ]

/-- The quotient by any polynomial ideal has dimension at most the number of variables. -/
theorem affineDim_le_card (P : Ideal (MvPolynomial σ K)) : Affine.dim K P ≤ Fintype.card σ := by
  simpa [Affine.dim] using Cardinal.toNat_le_toNat
    (trdeg_le_of_surjective (Ideal.Quotient.mkₐ K P) (Ideal.Quotient.mkₐ_surjective K P))
    (trdeg_lt_aleph0_of_finiteType (R := K) (S := MvPolynomial σ K))

/-- Constants already give a nonzero degree-zero slice in a prime quotient. -/
theorem affineDegree_pos (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (h : ∃ e, Affine.HasDegree P e) : 0 < Affine.degree P := by
  have h1 : (1 : MvPolynomial σ K ⧸ P) ∈ BezoutCut.slice P 0 :=
    ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (Ideal.Quotient.mkₐ K P)⟩
  have : Module.IsTorsionFree K (BezoutCut.slice P 0) := DivisionSemiring.to_moduleIsTorsionFree
  have hpos : 0 < BezoutCut.hilb P 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := BezoutCut.slice P 0)).2
      ⟨⟨1, h1⟩, fun hzero => one_ne_zero (congrArg Subtype.val hzero)⟩
  exact hpos.trans_le (by simpa using (Affine.hasDegree_degree h).upper 0)

/-- Descent geometry for an injective integral polynomial pullback. Only the
*upstairs* primes need degree witnesses. The section estimate itself is P1's
`Affine.lifted_degree_section`. -/
noncomputable def integralGeometry {τ : Type*} [Fintype τ]
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (hi : Function.Injective φ) (hint : φ.IsIntegral)
    (hpp : ∀ P : Ideal (MvPolynomial τ K), P.IsPrime → ∃ e, Affine.HasDegree P e) : Geometry φ where
  dim := Affine.dim K
  deg := Affine.liftWeight φ.toRingHom Affine.degree
  ambient := Fintype.card σ
  strict := by
    intro P Q hP hQ hPQ
    exact Affine.dim_strictAnti K hPQ
  dim_le := fun P _ => affineDim_le_card P
  positive := by
    intro P hP
    have hne : P.map φ.toRingHom ≠ ⊤ := (Ideal.map_eq_top_iff φ.toRingHom hi hint).not.mpr hP.ne_top
    obtain ⟨⟨Q,hQ⟩⟩ := Ideal.nonempty_minimalPrimes hne
    have := hQ.isPrime
    exact (affineDegree_pos Q (hpp Q hQ.isPrime)).trans_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Affine.mem_components.mpr hQ))
  section_dim := by
    intro P hP f hf Q hQ
    exact Affine.dim_section_add_one K P Q hf hQ
  section_deg := by
    intro P hP f hf
    exact Affine.lifted_degree_section φ hi hint P f hf _
      (fun Q hQ => (ComponentDescent.mem_parts _ Q).mp hQ) hpp

section Power
open KummerPieces

variable (w : σ → ℕ) (hw : ∀ i, 0 < w i)
include hw

/-- The positive powers act injectively on the exponent monoid, hence on polynomials. -/
theorem kummerLift_injective : Function.Injective (lift (K := K) w) := by
  apply AddMonoidAlgebra.mapDomain_injective (f := raiseExp w)
  intro a b h
  ext i
  exact Nat.mul_left_cancel (hw i) (congrArg (fun m : σ →₀ ℕ => m i) h)

/-- The residue monomials span the upstairs algebra as a module over the
power map. In particular the map is integral even over a non-closed field. -/
theorem kummerLift_finite : (lift (K := K) w).toRingHom.Finite := by
  classical
  let R := MvPolynomial σ K
  let : Algebra R R := (lift (K := K) w).toRingHom.toAlgebra
  let : Module R R := Algebra.toModule
  let m (e : Index w) : R := monomial (pad e) 1
  have htop : Submodule.span R (Set.range m) = ⊤ := by
    apply Submodule.eq_top_iff'.2
    intro f
    rw [← reconstruct w hw f]
    apply Submodule.sum_mem
    intro e _
    rw [mul_comm]
    exact (Submodule.span R (Set.range m)).smul_mem (piece w hw e f)
      (Submodule.subset_span (Set.mem_range_self e))
  exact Module.Finite.of_fg_top (htop ▸ Submodule.fg_span (Set.finite_range m))

/-- Weighted descent for the actual coordinate power map `X i ↦ X i ^ w i`.
No smoothness, unramified-locus or geometric irreducibility assumption is needed. -/
noncomputable def KummerGeometry
    (hpp : ∀ P : Ideal (MvPolynomial σ K), P.IsPrime → ∃ e, Affine.HasDegree P e) :
    Geometry (lift (K := K) w) :=
  integralGeometry (lift w) (kummerLift_injective w hw) (kummerLift_finite w hw).to_isIntegral hpp

variable (hpp : ∀ P : Ideal (MvPolynomial σ K), P.IsPrime → ∃ e, Affine.HasDegree P e)

@[simp] theorem KummerGeometry_dim : (KummerGeometry w hw hpp).dim = Affine.dim K := rfl

@[simp] theorem KummerGeometry_deg : (KummerGeometry w hw hpp).deg =
    Affine.liftWeight (lift (K := K) w).toRingHom Affine.degree := rfl

@[simp] theorem KummerGeometry_ambient : (KummerGeometry w hw hpp).ambient = Fintype.card σ := rfl

end Power
end Erdos1083.WeightedDescent
