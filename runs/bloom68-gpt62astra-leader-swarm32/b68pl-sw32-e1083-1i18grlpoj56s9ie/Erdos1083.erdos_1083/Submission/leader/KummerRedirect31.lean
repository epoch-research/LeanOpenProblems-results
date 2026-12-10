import Submission.KummerAlternatives31
import Submission.KummerGeometry
import Submission.CommonDegree

/-! # Relative component-separation certificate for canonical Kummer descent

This is the `redirects` field of `WeightedDescent.Certificates` for the actual finite
power map, its full inverse-image degree and its finite-presentation filtration. The sole
Hilbert input is the ordinary isolated-component estimate `FamilyLower`, tested on the
explicit generators of the lifted system. In particular neither an optimal projection,
component/pullback compatibility, degree witness, Hilbert upper bound, bound on dimension,
nor any contribution from an inaccessible sibling is an extra hypothesis.
-/

namespace Erdos1083.KummerRedirect
open MvPolynomial KummerPieces
noncomputable section

variable {K σ : Type*} [Field K]
local notation "Pols" => MvPolynomial σ K

/-- Separate source and target presentations so the standard self-action of a ring cannot
be inferred instead of the power-map algebra. -/
private theorem homPrimes {ν : Type*} (φ : Pols →ₐ[K] MvPolynomial ν K)
    (hi : Function.Injective φ) (hint : φ.IsIntegral)
    {I p : Ideal Pols} (hp : p ∈ I.minimalPrimes) {q : Ideal (MvPolynomial ν K)}
    (hq : q ∈ (p.map φ.toRingHom).minimalPrimes) :
    q.comap φ.toRingHom = p ∧ q ∈ (I.map φ.toRingHom).minimalPrimes ∧
    Affine.dim K q = Affine.dim K p := by
  let A := MvPolynomial σ K
  let B := MvPolynomial ν K
  let : Algebra A B := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hint⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  have : IsScalarTower K A B := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have : p.IsPrime := hp.isPrime
  have : q.IsPrime := hq.isPrime
  have hu : q.under A = p := Affine.under_eq_of_mem_components hq
  exact ⟨hu, (Affine.mem_components_extended_iff I q).2 ⟨hq.isPrime, hu.symm ▸ hp⟩,
    (Affine.dim_under (R := A) K q).symm.trans (congrArg (Affine.dim K) hu)⟩

variable [Fintype σ]

/-- Minimal components of each sibling lift contract back to that sibling, are
minimal over the full system lift, and preserve the dimension. -/
theorem lift_primes (w : σ → ℕ) (hw : ∀ i, 0 < w i) (I : Ideal Pols) :
    ∀ p ∈ I.minimalPrimes, ∀ q ∈ KummerAlternatives.liftComponents w p,
      q.comap (lift w).toRingHom = p ∧ q ∈ (I.map (lift w).toRingHom).minimalPrimes ∧
      Affine.dim K q = Affine.dim K p := fun _ hp _ hq =>
  homPrimes (lift w) (WeightedDescent.kummerLift_injective w hw)
    (WeightedDescent.kummerLift_finite w hw).to_isIntegral hp (Affine.mem_components.mp hq)

/-- The ordinary isolated-family lower bound, phrased relative to an actual explicit
finite system of equations. There may be unselected and higher-dimensional components. -/
def FamilyLower (K σ : Type*) [Field K] [Fintype σ] : Prop :=
  ∀ (L : ℕ) (E : Finset (MvPolynomial σ K)), 0 < L →
    (∀ f ∈ E, f.totalDegree ≤ L) → ∀ (k n : ℕ) (U : Finset (Ideal (MvPolynomial σ K))),
      (∀ q ∈ U, q ∈ (Ideal.span (E : Set (MvPolynomial σ K))).minimalPrimes ∧ Affine.dim K q = k) →
      (∑ q ∈ U, Affine.degree q) * (n+k).choose k ≤
        BezoutCut.hilb (⨅ q : U, q.val) (Fintype.card σ * L + n)

omit [Fintype σ] in
/-- Push the given actual finite test system upstairs instead of assuming a new bounded
presentation for the lift. Also valid for maps other than the Kummer map. -/
theorem presented_upstairs {A : Type*} [CommRing A] [Algebra K A] (κ : A →ₐ[K] Pols)
    {I : Ideal A} {L : ℕ} (h : WeightedDescent.Presented κ L I) :
    ∃ E : Finset Pols, Ideal.span (E : Set Pols) = I.map κ.toRingHom ∧ ∀ f ∈ E, f.totalDegree ≤ L := by
  classical
  obtain ⟨S,rfl,hS⟩ := h
  refine ⟨S.image κ, ?_, ?_⟩
  · simp only [Finset.coe_image, Ideal.map_span]; rfl
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact hS g hg

/-- The alternate-family predicate in the recursive descent is literally the full
stratum of indistinguishable siblings in the separation argument. -/
theorem alternatives_eq (w : σ → ℕ) (dim : Ideal Pols → ℕ) (I P : Ideal Pols) (L : ℕ) :
    WeightedDescent.alternatives (lift w) dim I P L =
      KummerAlternatives.alternatives w L P (KummerAlternatives.stratum dim I (dim P)) := by
  ext q
  rw [WeightedDescent.mem_alternatives, KummerAlternatives.mem_alternatives_iff,
    KummerAlternatives.mem_stratum]
  constructor
  · rintro ⟨hI,hne,hd,h⟩
    exact ⟨⟨hI,hd⟩,hne,fun f hf hdeg => h f ((WeightedDescent.mem_window ..).mpr hdeg) hf⟩
  · rintro ⟨⟨hI,hd⟩,hne,h⟩
    exact ⟨hI,hne,hd,fun f hdeg hf => h f hf ((WeightedDescent.mem_window ..).mp hdeg)⟩

/-- The canonical power-pullback geometry, with no projection-witness arguments. -/
abbrev geometry [Infinite K] (w : σ → ℕ) (hw : ∀ i, 0 < w i) :
    WeightedDescent.Geometry (lift (K := K) w) :=
  WeightedDescent.KummerGeometry w hw (fun P _ => Affine.exists_hasDegree_of_prime P)

/-- The full relative redirect inequality on the concrete power-map geometry. All weighted
alternatives are counted even when none of the samples lies on some of them. -/
theorem redirects [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hfamily : FamilyLower K σ) (G : ℕ) (hG : 16*(Fintype.card σ+1)^2 ≤ G)
    {I P : Ideal Pols} (hP : P ∈ I.minimalPrimes) {L : ℕ} (hL : 0 < L)
    (hpres : WeightedDescent.Presented (lift w) L I) (hoff : ∀ i, w i ≠ 1 → X i ∉ P) :
    2 * (∑ Q ∈ WeightedDescent.alternatives (lift w) (geometry w hw).dim I P (G*L),
      (geometry w hw).deg Q) ≤ (geometry w hw).deg P := by
  obtain ⟨E,hE,hdeg⟩ := presented_upstairs (lift w) hpres
  rw [alternatives_eq]
  apply KummerAlternatives.alternatives_at_scale w hw I P hP hoff (Affine.dim K) Affine.degree
    L G hL (WeightedDescent.affineDim_le_card P) hG (lift_primes w hw I)
  · intro q hq n
    have := (Affine.mem_components.mp hq).isPrime
    exact (Affine.hasDegree_of_prime q).upper n
  · intro U n hU
    apply hfamily L E hL hdeg (Affine.dim K P) n U
    simpa only [hE] using hU

/-- `Certificates.redirects` on any actual sample family where the heavy coordinates are
off their branch divisors. The latter is required only for the samples, not globally. -/
theorem sample_redirects {τ : Type*} [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (s : WeightedDescent.Samples Pols τ) (hfamily : FamilyLower K σ)
    (G D : ℕ) (hG : 16*(Fintype.card σ+1)^2 ≤ G) (hD : 0 < D)
    (hoff : ∀ z i, w i ≠ 1 → X i ∉ s.ideal z) :
    ∀ {I P : Ideal Pols}, P ∈ I.minimalPrimes → ∀ {L : ℕ},
      D ≤ L → WeightedDescent.Presented (lift w) L I → (∃ z, P ≤ s.ideal z) →
        2 * (∑ Q ∈ WeightedDescent.alternatives (lift w) (geometry w hw).dim I P (G*L),
          (geometry w hw).deg Q) ≤ (geometry w hw).deg P := by
  intro I P hP L hL hpres hsample
  obtain ⟨z,hz⟩ := hsample
  exact redirects w hw hfamily G hG hP (hD.trans_le hL) hpres (fun i hi h => hoff z i hi (hz h))

end
end Erdos1083.KummerRedirect
