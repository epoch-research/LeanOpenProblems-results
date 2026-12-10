import Submission.CommonDegree
import Submission.ReducedUnion
import Submission.LiftComponents
import Submission.KummerDegreeLower

/-!
# Weighted degree on a prime via the whole Kummer preimage

These bounds hold for the *sum* of the ordinary degrees of reduced upstairs
components, and do not rely on a claim equating scheme lengths to reduced degrees.
-/
namespace Erdos1083.Affine
open Module MvPolynomial KummerPieces BezoutCut

section Integral
variable {k σ τ : Type*} [Field k] [Fintype τ]
variable (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (hi : Function.Injective φ) (hint : φ.IsIntegral)
variable (I : Ideal (MvPolynomial σ k)) [I.IsPrime]

include hi hint
omit [Fintype τ] in
/-- Dimension of every minimal component over a prime, under a faithful integral
polynomial map. The underlying ring of the target may equal that of the source. -/
theorem dim_component_map {q : Ideal (MvPolynomial τ k)} (hq : q ∈ (I.map φ.toRingHom).minimalPrimes) :
    dim k q = dim k I := by
  let R := MvPolynomial σ k
  let T := MvPolynomial τ k
  let : Algebra R T := φ.toRingHom.toAlgebra
  have hint' : Algebra.IsIntegral R T := ⟨hint⟩
  have hfaith : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hi
  have hsc : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hq' : q.IsPrime := hq.isPrime
  have hu : q.under R = I := under_eq_of_mem_components hq
  exact (dim_under (R := R) k q).symm.trans (congrArg (dim k) hu)

/-- Unconditional finite-scale upper bound for the radical of the pullback. -/
theorem hilb_liftWeight_upper [Infinite k] (D : ℕ) :
    hilb (I.map φ.toRingHom).radical D ≤ liftWeight φ.toRingHom degree I *
      (D+dim k I).choose (dim k I) := by
  unfold liftWeight
  rw [Finset.sum_mul]
  refine (hilb_radical_le_sum_components _ _).trans (Finset.sum_le_sum fun Q hQ => ?_)
  have h := mem_components.mp hQ
  have : Q.IsPrime := h.isPrime
  simpa only [dim_component_map φ hi hint I h] using (hasDegree_of_prime Q).upper D

/-- Selecting any subset of the minimal components of the cut gives a sharp degree budget. -/
theorem liftWeight_cut [Infinite k] (f : MvPolynomial σ k) (hf : f ∉ I)
    (J : Finset (Ideal (MvPolynomial σ k))) (hJ : ∀ q ∈ J, q ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    (∑ q ∈ J, liftWeight φ.toRingHom degree q) ≤ (φ f).totalDegree * liftWeight φ.toRingHom degree I :=
  lifted_degree_section φ hi hint I f hf J hJ fun q _ => exists_hasDegree_of_prime q

end Integral

variable {k σ τ L : Type*} [Field k] [Fintype σ] [IsAlgClosed k]

/-- Evaluation rank on a variety equals its radical quotient Hilbert function. -/
theorem ordinaryValues_eq_hilb_radical (J : Ideal (MvPolynomial σ k)) (D : ℕ) :
    finrank k (ordinaryValues (zeroLocus k J) D) = hilb J.radical D := by
  let φ := evalSet (zeroLocus k J)
  have hk : RingHom.ker φ.toRingHom = J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) J]
    ext p
    constructor
    · intro hp y hy
      exact congrFun (show φ p = 0 from hp) ⟨y,hy⟩
    · intro hp
      change φ p = 0
      funext y
      exact hp y.val y.property
  rw [← hk]
  exact (hilb_ker_eq φ D).symm

variable (I : Ideal (MvPolynomial σ k)) [I.IsPrime] (w : σ → ℕ) (hw : ∀ i, 0 < w i)

include hw in
/-- Same estimate for actual function values, with no off-branch restriction on the prime. -/
theorem kummer_values_upper (D : ℕ) :
    finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) D) ≤
      liftWeight (lift w).toRingHom degree I * (D+dim k I).choose (dim k I) := by
  rw [ordinaryValues_eq_hilb_radical]
  obtain ⟨hi,hint⟩ := kummer_properties (lift (K:=k) w) w (fun _ => 0) hw (by simp)
  exact hilb_liftWeight_upper _ hi hint I D

variable [Fintype τ] [Field L] [Algebra k L]
variable [Algebra (MvPolynomial σ k ⧸ I) L] [IsScalarTower k (MvPolynomial σ k ⧸ I) L]
variable [IsFractionRing (MvPolynomial σ k ⧸ I) L]

omit [Fintype σ] [IsAlgClosed k] in
/-- Any finite field chart with independent coordinates reads off the true dimension. -/
theorem dim_eq_card_of_lightBase (b : τ → MvPolynomial σ k)
    (hu : AlgebraicIndependent k (fun j => genericEval (L:=L) I (b j)))
    [FiniteDimensional (lightBase (L:=L) I b) L] : dim k I = Fintype.card τ := by
  let ψ := IsScalarTower.toAlgHom k (MvPolynomial σ k ⧸ I) L
  let y (j : τ) := Ideal.Quotient.mk I (b j)
  have hfd : FiniteDimensional (NormField.base k (ψ ∘ y)) L :=
    (inferInstance : FiniteDimensional (lightBase (L:=L) I b) L)
  have ht := NormField.transcendenceBasis k (ψ ∘ y) hu
  exact dim_of_basis k I (IsTranscendenceBasis.of_comp ψ (IsFractionRing.injective _ _) ht)

include hw in
/-- The weighted degree dominates the full generic field degree in light parameters,
multiplied by the product of all Kummer weights. The premise on `X i` is needed
only for the ramified coordinates. No component degree, dimension, or finiteness
verification about the upstairs ideal is required. -/
theorem lightBase_le_liftWeight [CharZero k] (hIw : ∀ i, w i ≠ 1 → X i ∉ I)
    (b : τ → MvPolynomial σ k) (hb : ∀ j, (lift w (b j)).totalDegree ≤ 1)
    (hu : AlgebraicIndependent k (fun j => genericEval (L:=L) I (b j)))
    [FiniteDimensional (lightBase (L:=L) I b) L] :
    (∏ i, w i) * finrank (lightBase (L:=L) I b) L ≤ liftWeight (lift w).toRingHom degree I := by
  obtain ⟨s, hs⟩ := lightBase_lift_lower (L:=L) I w hw hIw b hb hu
  have hd := dim_eq_card_of_lightBase (L:=L) I b hu
  let r := Fintype.card τ
  apply leading_choose (C := s+r) (k := r)
  intro n
  calc
    _ ≤ ((∏ i, w i) * finrank (lightBase (L:=L) I b) L) * (n+r).choose r :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ ≤ _ := hs n
    _ ≤ _ := by simpa only [hd, r, Nat.add_assoc] using kummer_values_upper I w hw (n+s)

end Erdos1083.Affine

#print axioms Erdos1083.Affine.liftWeight_cut
#print axioms Erdos1083.Affine.kummer_values_upper
#print axioms Erdos1083.Affine.lightBase_le_liftWeight
