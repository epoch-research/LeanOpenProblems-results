import Submission.CharLift2

/-! Descent of the vanishing equations of a locally closed stratum to its ground field. -/
noncomputable section
namespace Erdos101.ZariskiScalar
open Set MvPolynomial Function
open scoped nonZeroDivisors
variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

private def project (l : K →ₗ[k] k) (p : MvPolynomial σ K) : MvPolynomial σ k :=
  AddMonoidAlgebra.map l.toAddMonoidHom p

@[simp] private theorem coeff_project (l : K →ₗ[k] k) (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (project l p) = l (coeff m p) := rfl

private theorem project_mul (l : K →ₗ[k] k) (P : MvPolynomial σ K) (q : MvPolynomial σ k) :
    project l (P * map (algebraMap k K) q) = project l P * q := by
  classical
  ext d
  simp only [coeff_project, coeff_mul, coeff_map, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_comm _ (algebraMap k K _), ← Algebra.smul_def, map_smul]
  simp [mul_comm]

private theorem project_mem (l : K →ₗ[k] k) (I : Ideal (MvPolynomial σ k)) {P : MvPolynomial σ K}
    (h : P ∈ I.map (map (algebraMap k K))) : project l P ∈ I := by
  have hh : ∀ a, project l (a * P) ∈ I := by
    induction h using Submodule.span_induction with
    | mem p hp =>
      rintro a
      obtain ⟨q, hq, rfl⟩ := hp
      exact project_mul l a q ▸ I.mul_mem_left (project l a) hq
    | zero => simp [project]
    | add x y hx hy h1 h2 =>
      intro a
      simpa only [mul_add, project, AddMonoidAlgebra.map_add] using I.add_mem (h1 a) (h2 a)
    | smul b c _ ih =>
      intro a
      simpa only [smul_eq_mul, mul_assoc] using ih (a*b)
  simpa using hh 1

private theorem eval_zero_of_all_projections {P : MvPolynomial σ K} (x : σ → K)
    (h : ∀ l : K →ₗ[k] k, aeval x (project l P) = 0) : aeval x P = 0 := by
  classical
  let b := Module.Free.chooseBasis k K
  let s := P.support.biUnion fun m ↦ (b.repr (coeff m P)).support
  have hsum : ∑ i ∈ s, C (b i) * map (algebraMap k K) (project (b.coord i) P) = P := by
    ext m
    have hs : (b.repr (coeff m P)).support ⊆ s := by
      by_cases hm : m ∈ P.support
      · exact fun i hi ↦ Finset.mem_biUnion.mpr ⟨m, hm, hi⟩
      · simp [MvPolynomial.notMem_support_iff.mp hm]
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map, coeff_project, Module.Basis.coord_apply]
    have hr := (b.repr (coeff m P)).sum_of_support_subset hs (fun i q ↦ q • b i) (by simp)
    have hrep := b.linearCombination_repr (coeff m P)
    rw [Finsupp.linearCombination_apply] at hrep
    simpa only [Algebra.smul_def, mul_comm] using hr.symm.trans hrep
  rw [← hsum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul, aeval_map_algebraMap, h, mul_zero]

/-- A locally closed stratum defined over `k` has the same zero-locus of vanishing
polynomials whether coefficients are restricted to `k` or may lie in `K`. -/
theorem scalar_vanishing [Finite σ] [IsAlgClosed K] (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k)
    (U : Set (σ → K)) (hU : ∀ x, x ∈ U ↔ (∀ q ∈ I, aeval x q = 0) ∧ aeval x f ≠ 0)
    (x : σ → K) (hx : x ∈ zeroLocus K (vanishingIdeal k U)) :
    x ∈ zeroLocus K (vanishingIdeal K U) := by
  let φ := (map (σ := σ) (algebraMap k K))
  have hφ (a : σ → K) (p : MvPolynomial σ k) : aeval a (φ p) = aeval a p :=
    MvPolynomial.aeval_map_algebraMap K a p
  intro P hP
  have hP' : φ f * P ∈ (I.map φ).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro a ha
    rw [map_mul, hφ, mul_eq_zero]
    by_cases h : aeval a f = 0
    · exact .inl h
    · exact .inr (hP a ((hU a).mpr ⟨fun q hq ↦ (hφ a q).symm.trans
          (ha (φ q) (Ideal.mem_map_of_mem _ hq)), h⟩))
  obtain ⟨s,hs⟩ := hP'
  have hvan (l : K →ₗ[k] k) : project l (P ^ s) ∈ vanishingIdeal k U := by
    have hp : P^s * φ (f^s) ∈ I.map φ := by simpa only [mul_pow, map_pow, mul_comm] using hs
    have hm := project_mem l I hp
    rw [project_mul] at hm
    intro a ha
    obtain ⟨ha, hf⟩ := (hU a).mp ha
    have he := ha _ hm
    rw [map_mul, map_pow, mul_eq_zero] at he
    exact he.resolve_right (pow_ne_zero _ hf)
  have hz : aeval x (P ^ s) = 0 := eval_zero_of_all_projections x (fun l ↦ hx _ (hvan l))
  exact eq_zero_of_pow_eq_zero (by rwa [map_pow] at hz)

open Erdos101.CharLift
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Clearing the scalar denominator: integral tests detect any rational-coefficient
polynomial vanishing throughout the same locus. -/
theorem rational_vanishing (U : Set (σ → ℂ)) (x : σ → ℂ) (h : x ∈ integralClosureOf U) :
    x ∈ zeroLocus ℂ (vanishingIdeal ℚ U) := by
  let ψ := algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
  have hψ (a : σ → ℂ) (q : MvPolynomial σ ℤ) : aeval a (ψ q) = aeval a q := by
    simp only [ψ, MvPolynomial.algebraMap_def, aeval_map_algebraMap]
  intro q hq
  obtain ⟨⟨i,d⟩,hi⟩ := IsLocalization.surj ((nonZeroDivisors ℤ).map (C (σ := σ))) q
  obtain ⟨c,hc,hd⟩ := d.prop
  change q * ψ d.val = ψ i at hi
  rw [← hd] at hi
  have H (a : σ → ℂ) : aeval a q * (c : ℂ) = aeval a i := by
    have h' := congrArg (aeval (R := ℚ) a) hi
    rw [map_mul, hψ, hψ, aeval_C] at h'
    exact h'
  have hi' : i ∈ integralVanishing U := mem_integralVanishing.mpr fun a ha ↦ by
    rw [← H a, hq a ha, zero_mul]
  exact (mul_eq_zero.mp ((H x).trans (h i hi'))).resolve_right (by simpa using mem_nonZeroDivisors_iff_ne_zero.mp hc)

/-- Actual complex Zariski closure of the integral realization stratum; this is the
coefficient-descent step prior to any topological density theorem. -/
theorem integralClosure_eq_complex [Finite σ] (I : Ideal (MvPolynomial σ ℤ)) (f : MvPolynomial σ ℤ) :
    integralClosureOf (admissible I f) = zeroLocus ℂ (vanishingIdeal ℂ (admissible I f)) := by
  let ψ := algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
  have hψ (a : σ → ℂ) (q : MvPolynomial σ ℤ) : aeval a (ψ q) = aeval a q := by
    simp only [ψ, MvPolynomial.algebraMap_def, aeval_map_algebraMap]
  have hφ (a : σ → ℂ) (q : MvPolynomial σ ℤ) : aeval a ((map (algebraMap ℤ ℂ)) q) = aeval a q :=
    aeval_map_algebraMap ℂ a q
  ext x
  constructor
  · intro hx
    apply scalar_vanishing (I.map ψ) (ψ f) _ _ _ (rational_vanishing _ _ hx)
    intro a
    rw [hψ]
    apply and_congr_left
    intro _
    constructor
    · intro h
      show (I.map ψ) ≤ RingHom.ker (aeval (R := ℚ) a).toRingHom
      exact Ideal.map_le_iff_le_comap.mpr (fun q hq ↦ (hψ a q).trans (h q hq))
    · intro h q hq
      exact (hψ a q).symm.trans (h (ψ q) (Ideal.mem_map_of_mem _ hq))
  · intro hx q hq
    exact (hφ x q).symm.trans (hx _ (fun a ha ↦ (hφ a q).trans (mem_integralVanishing.mp hq a ha)))

universe u v
/-- A model with characteristic-zero generic coefficients and either characteristic-zero
or sufficiently large-characteristic residue simultaneously realizes the residual stratum
inside the *complex* Zariski closure of the generic stratum. The single characteristic
threshold depends only on the original integral equations, not on the model. -/
theorem realize_residue [Finite σ] (I J : Ideal (MvPolynomial σ ℤ)) (f g : MvPolynomial σ ℤ) :
    ∃ N : ℕ, ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
      {E : Type v} [Field E] (π : R →+* E) (y : σ → R), ringChar E = 0 ∨ N < ringChar E →
      (∀ p ∈ I, aeval y p = 0) → aeval y f ≠ 0 →
      (∀ p ∈ J, aeval (π ∘ y) p = 0) → aeval (π ∘ y) g ≠ 0 →
        ∃ x ∈ zeroLocus ℂ (vanishingIdeal ℂ (admissible I f)),
          (∀ p ∈ J, aeval x p = 0) ∧ aeval x g ≠ 0 := by
  classical
  by_cases h : ∃ x ∈ zeroLocus ℂ (vanishingIdeal ℂ (admissible I f)),
    (∀ p ∈ J, aeval x p = 0) ∧ aeval x g ≠ 0
  · exact ⟨0, fun _ _ _ _ _ _ _ ↦ h⟩
  have h' : ∀ x ∈ integralClosureOf (admissible I f), (∀ p ∈ J, aeval x p = 0) → aeval x g = 0 :=
    fun x hx hJ ↦ by_contra (fun hng ↦ h ⟨x, integralClosure_eq_complex I f ▸ hx, hJ, hng⟩)
  obtain ⟨c, hc, hmod⟩ := exclude_residue_stratum.{u,v,_} I J f g h'
  refine ⟨c.natAbs, ?_⟩
  intro R _ _ _ E _ π y hchar hI hf hJ hg
  have heq : (c : E) = 0 := hmod π y hI hf hJ hg
  have hd : ringChar E ∣ c.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
    ((CharP.intCast_eq_zero_iff E (ringChar E) c).mp heq))
  rcases hchar with he|he
  · rw [he, Nat.zero_dvd] at hd
    exact False.elim (hc (Int.natAbs_eq_zero.mp hd))
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hd) he)

end Erdos101.ZariskiScalar
#print axioms Erdos101.ZariskiScalar.realize_residue
