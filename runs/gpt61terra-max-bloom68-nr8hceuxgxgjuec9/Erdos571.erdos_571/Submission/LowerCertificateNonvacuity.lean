import Submission.LowerCertificateCanonical
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Nonvacuity over sufficiently large finite fields

The certificate condition is not merely formal: if its reduction is nonzero
and the field cardinality exceeds its total degree, Schwartz–Zippel yields a
coefficient assignment on which the certificate is nonzero.
-/

open MvPolynomial Finset
open scoped BigOperators
open E571LowerTrdeg

namespace E571LowerCertificate

open Classical in
/-- Schwartz–Zippel for an arbitrary finite index type: the fraction of
zero assignments is at most `totalDegree / |K|`. -/
theorem finiteField_zero_assignment_fraction_le
    {σ K : Type*} [Fintype σ] [Field K] [Fintype K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ((Finset.univ.filter (fun c : σ → K => MvPolynomial.eval c p = 0)).card : ℚ≥0) /
      (Fintype.card K : ℚ≥0) ^ Fintype.card σ ≤
        (p.totalDegree : ℚ≥0) / Fintype.card K := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let p' : MvPolynomial (Fin (Fintype.card σ)) K := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro hz
    apply hp
    apply MvPolynomial.rename_injective e e.injective
    simpa [p'] using hz
  let eFun : (Fin (Fintype.card σ) → K) ≃ (σ → K) := {
    toFun := fun y => y ∘ e
    invFun := fun c => c ∘ e.symm
    left_inv := by intro y; funext i; simp
    right_inv := by intro c; funext i; simp }
  let eZero : {y : Fin (Fintype.card σ) → K // MvPolynomial.eval y p' = 0} ≃
      {c : σ → K // MvPolynomial.eval c p = 0} :=
    eFun.subtypeEquiv (fun y => by simp [p', eFun, MvPolynomial.eval_rename])
  have hcard :
      (Finset.univ.filter (fun y : Fin (Fintype.card σ) → K =>
        MvPolynomial.eval y p' = 0)).card =
      (Finset.univ.filter (fun c : σ → K => MvPolynomial.eval c p = 0)).card := by
    simpa only [Fintype.card_subtype] using Fintype.card_congr eZero
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp' (Finset.univ : Finset K)
  rw [Fintype.piFinset_univ] at hsz
  simp only [Finset.card_univ] at hsz
  rw [hcard] at hsz
  calc
    _ ≤ (p'.totalDegree : ℚ≥0) / Fintype.card K := hsz
    _ ≤ (p.totalDegree : ℚ≥0) / Fintype.card K := by
      gcongr
      exact MvPolynomial.totalDegree_rename_le e p

/-- A nonzero polynomial on a finite-dimensional vector space over a finite
field has a nonzero value if its total degree is less than the field size. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_card
    {σ K : Type*} [Fintype σ] [Field K] [Fintype K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) (hdeg : p.totalDegree < Fintype.card K) :
    ∃ c : σ → K, MvPolynomial.eval c p ≠ 0 := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let p' : MvPolynomial (Fin (Fintype.card σ)) K := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro hz
    apply hp
    apply MvPolynomial.rename_injective e e.injective
    simpa [p'] using hz
  have hdeg' : p'.totalDegree < Fintype.card K :=
    (MvPolynomial.totalDegree_rename_le e p).trans_lt hdeg
  by_contra hn
  push Not at hn
  have hall : ∀ y : Fin (Fintype.card σ) → K, MvPolynomial.eval y p' = 0 := by
    intro y
    rw [show p' = MvPolynomial.rename e p from rfl, MvPolynomial.eval_rename]
    exact hn (y ∘ e)
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp' (Finset.univ : Finset K)
  have hqpos : (0 : ℚ≥0) < Fintype.card K := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hqpow : (Fintype.card K : ℚ≥0) ^ Fintype.card σ ≠ 0 := ne_of_gt (pow_pos hqpos _)
  have hsz' : (1 : ℚ≥0) ≤ (p'.totalDegree : ℚ≥0) / Fintype.card K := by
    simpa [hall, Fintype.piFinset_univ, Fintype.card_fun, hqpow] using hsz
  have hlt : (p'.totalDegree : ℚ≥0) / Fintype.card K < 1 := by
    apply (div_lt_one hqpos).mpr
    exact_mod_cast hdeg'
  exact (not_le_of_gt hlt) hsz'

/-- Reduction of coefficients cannot increase total degree. -/
theorem totalDegree_map_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  exact Finset.sup_mono (MvPolynomial.support_map_subset φ p)

open Classical in
/-- The fraction of coefficient assignments annihilating an integral
polynomial is at most its original total degree divided by the field size,
provided the reduction is nonzero. -/
theorem integer_polynomial_zero_assignment_fraction_le
    {C K : Type*} [Fintype C] [Field K] [Fintype K]
    (Δ : MvPolynomial C ℤ) (hred : MvPolynomial.map (algebraMap ℤ K) Δ ≠ 0) :
    (Nat.card {c : C → K // MvPolynomial.aeval c Δ = 0} : ℚ≥0) /
      (Fintype.card K : ℚ≥0) ^ Fintype.card C ≤
        (Δ.totalDegree : ℚ≥0) / Fintype.card K := by
  have hsz := finiteField_zero_assignment_fraction_le (MvPolynomial.map (algebraMap ℤ K) Δ) hred
  have hcard : Nat.card {c : C → K // MvPolynomial.aeval c Δ = 0} =
      (Finset.univ.filter (fun c : C → K => MvPolynomial.aeval c Δ = 0)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  calc
    _ ≤ ((MvPolynomial.map (algebraMap ℤ K) Δ).totalDegree : ℚ≥0) / Fintype.card K := by
      simpa only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] using hsz
    _ ≤ (Δ.totalDegree : ℚ≥0) / Fintype.card K := by
      gcongr
      exact totalDegree_map_le (algebraMap ℤ K) Δ

/-- Every nonzero reduction has a nonvanishing coefficient assignment over
a finite field larger than the original integral polynomial's degree. -/
theorem integer_polynomial_nonvanishing_assignment
    {C K : Type*} [Fintype C] [Field K] [Fintype K]
    (Δ : MvPolynomial C ℤ) (hred : MvPolynomial.map (algebraMap ℤ K) Δ ≠ 0)
    (hcard : Δ.totalDegree < Fintype.card K) :
    ∃ c : C → K, MvPolynomial.aeval c Δ ≠ 0 := by
  have hdeg : (MvPolynomial.map (algebraMap ℤ K) Δ).totalDegree < Fintype.card K :=
    (totalDegree_map_le (algebraMap ℤ K) Δ).trans_lt hcard
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_totalDegree_lt_card _ hred hdeg
  refine ⟨c, ?_⟩
  simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using hc

open Classical in
/-- In every sufficiently large finite field outside one finite exceptional
set of characteristics, a coefficient tuple exists which excludes all
`P`-families, even over every extension field. -/
theorem canonical_good_coefficients_in_large_finite_fields
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b) :
    let D := ((b * (rootIndices U).card + 1) * b - 1)
    ∃ (P : ℕ) (Δ : MvPolynomial (CoeffIndex U b D) ℤ) (bad : Finset ℕ),
      Δ ≠ 0 ∧ 0 ∉ bad ∧
      ∀ (K : Type*) [Field K] [Fintype K], ringChar K ∉ bad →
        Δ.totalDegree < Fintype.card K →
        ∃ c : CoeffIndex U b D → K, MvPolynomial.aeval c Δ ≠ 0 ∧
          ∀ (L : Type*) [Field L] [Algebra K L]
            (root : W → Tagged b L) (f : Fin P → (W ↪ Tagged b L)),
            Function.Injective f →
              (∀ i, f i ∈ rootedCopySet G U b D ((algebraMap K L) ∘ c) root) → False := by
  obtain ⟨P, hP, Δ, bad, hΔ, hzero, hred, hidentity, hforbid⟩ :=
    canonical_fixed_degree_integral_obstruction G U hbalanced b hb
  refine ⟨P, Δ, bad, hΔ, hzero, ?_⟩
  intro K _ _ hgood hlarge
  obtain ⟨c, hc⟩ := integer_polynomial_nonvanishing_assignment Δ (hred K hgood) hlarge
  exact ⟨c, hc, fun L _ _ root f hinj hf => hforbid K c hc L root f hinj hf⟩

open Classical in
/-- Quantitative specialization: in every good finite characteristic, at
most `deg(Δ)/|K|` of the `|K|^M` coefficient assignments fail the
certificate.  Every other assignment excludes all `P`-families, including
over arbitrary field extensions. -/
theorem canonical_finite_field_fraction_and_obstruction
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b) :
    let D := ((b * (rootIndices U).card + 1) * b - 1)
    ∃ (P : ℕ) (Δ : MvPolynomial (CoeffIndex U b D) ℤ) (bad : Finset ℕ),
      Δ ≠ 0 ∧ 0 ∉ bad ∧
      ∀ (K : Type*) [Field K] [Fintype K], ringChar K ∉ bad →
        ((Nat.card {c : CoeffIndex U b D → K //
          MvPolynomial.aeval c Δ = 0} : ℚ≥0) /
          (Fintype.card K : ℚ≥0) ^ (U.card * Nat.choose (2 * b + D) D) ≤
            (Δ.totalDegree : ℚ≥0) / Fintype.card K) ∧
        ∀ (c : CoeffIndex U b D → K), MvPolynomial.aeval c Δ ≠ 0 →
          ∀ (L : Type*) [Field L] [Algebra K L]
            (root : W → Tagged b L) (f : Fin P → (W ↪ Tagged b L)),
            Function.Injective f →
              (∀ i, f i ∈ rootedCopySet G U b D ((algebraMap K L) ∘ c) root) → False := by
  obtain ⟨P, hP, Δ, bad, hΔ, hzero, hred, hidentity, hforbid⟩ :=
    canonical_fixed_degree_integral_obstruction G U hbalanced b hb
  refine ⟨P, Δ, bad, hΔ, hzero, ?_⟩
  intro K _ _ hgood
  constructor
  · simpa only [generic_coefficient_card_finset] using
      integer_polynomial_zero_assignment_fraction_le Δ (hred K hgood)
  · intro c hc L _ _ root f hinj hf
    exact hforbid K c hc L root f hinj hf

#print axioms finiteField_zero_assignment_fraction_le
#print axioms exists_eval_ne_zero_of_totalDegree_lt_card
#print axioms totalDegree_map_le
#print axioms integer_polynomial_zero_assignment_fraction_le
#print axioms integer_polynomial_nonvanishing_assignment
#print axioms canonical_good_coefficients_in_large_finite_fields
#print axioms canonical_finite_field_fraction_and_obstruction

end E571LowerCertificate
