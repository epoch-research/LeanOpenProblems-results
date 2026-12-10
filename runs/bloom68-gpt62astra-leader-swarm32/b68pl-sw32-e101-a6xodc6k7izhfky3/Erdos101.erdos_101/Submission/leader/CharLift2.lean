import FormalConjecturesUtil

/-! Integral Nullstellensatz certificates for residue incidence strata. -/

namespace Erdos101.CharLift
open MvPolynomial
open scoped nonZeroDivisors

attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {σ : Type*} [Finite σ]

omit [Finite σ] in
private theorem eval_promote (x : σ → ℂ) (q : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (R := ℚ) x ((algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) q) =
      MvPolynomial.aeval x q := by
  rw [MvPolynomial.algebraMap_def, MvPolynomial.aeval_eq_eval₂Hom,
    MvPolynomial.eval₂Hom_map_hom, MvPolynomial.aeval_eq_eval₂Hom]
  congr 2

/-- If a polynomial vanishes on the complex zero locus of an integral system, some
nonzero integer multiple of a power already belongs to the integral ideal. -/
theorem integer_certificate (I : Ideal (MvPolynomial σ ℤ)) (g : MvPolynomial σ ℤ)
    (h : ∀ x : σ → ℂ, (∀ p ∈ I, aeval x p = 0) → aeval x g = 0) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ k : ℕ, C c * g ^ k ∈ I := by
  let φ := algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
  have hr : φ g ∈ (I.map φ).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    rw [show aeval x (φ g) = aeval x g from eval_promote x g]
    exact h x (fun p hp ↦ (eval_promote x p).symm.trans (hx (φ p) (Ideal.mem_map_of_mem φ hp)))
  obtain ⟨k, hk⟩ := hr
  have hq : (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) (g ^ k) ∈ I.map φ := by
    simpa only [map_pow, φ] using hk
  obtain ⟨m, hm, hmem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors ℤ).map C)
      (MvPolynomial σ ℚ) I _).mp hq
  obtain ⟨c, hc, rfl⟩ := hm
  exact ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp hc, k, hmem⟩

/-- Integral ideal of the polynomials vanishing everywhere on `S`. -/
noncomputable def integralVanishing (S : Set (σ → ℂ)) : Ideal (MvPolynomial σ ℤ) :=
  ⨅ x : S, RingHom.ker (MvPolynomial.aeval (R := ℤ) x.val).toRingHom

/-- Integral Zariski closure: no complex test polynomials in this definition. -/
def integralClosureOf (S : Set (σ → ℂ)) : Set (σ → ℂ) :=
  {x | ∀ q ∈ integralVanishing S, aeval x q = 0}

/-- Closed equations plus a single compulsory nonvanishing minor (or product of minors). -/
def admissible (I : Ideal (MvPolynomial σ ℤ)) (f : MvPolynomial σ ℤ) : Set (σ → ℂ) :=
  {x | (∀ p ∈ I, aeval x p = 0) ∧ aeval x f ≠ 0}

omit [Finite σ] in
theorem mem_integralVanishing {S : Set (σ → ℂ)} {q : MvPolynomial σ ℤ} :
    q ∈ integralVanishing S ↔ ∀ x ∈ S, aeval x q = 0 := by
  simp [integralVanishing, RingHom.mem_ker]

/-- A point in a characteristic-zero integral domain satisfying a locally closed integral
system also annihilates its entire integral vanishing ideal. No embedding into `ℂ` or
cardinality assumption on the domain is necessary. -/
theorem vanish_of_admissible {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {I : Ideal (MvPolynomial σ ℤ)} {f : MvPolynomial σ ℤ} {y : σ → R}
    (hy : ∀ p ∈ I, aeval y p = 0) (hf : aeval y f ≠ 0) :
    ∀ q ∈ integralVanishing (admissible I f), aeval y q = 0 := by
  intro q hq
  obtain ⟨c, hc, k, hm⟩ := integer_certificate I (f * q) (by
    intro x hx
    rw [map_mul, mul_eq_zero]
    by_cases h : aeval x f = 0
    · exact Or.inl h
    · exact Or.inr (mem_integralVanishing.mp hq x ⟨hx, h⟩))
  have hz := hy _ hm
  rw [map_mul, aeval_C, map_pow, map_mul, mul_eq_zero] at hz
  have hcR : algebraMap ℤ R c ≠ 0 := by simpa using hc
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero ((hz.resolve_left hcR)))).resolve_left hf

omit [Finite σ] in
private theorem eval_reduce {R k : Type*} [CommRing R] [CommRing k]
    (π : R →+* k) (y : σ → R) (p : MvPolynomial σ ℤ) :
    aeval (π ∘ y) p = π (aeval y p) := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  congr 2
  exact Subsingleton.elim _ _

universe u v
/-- If a prescribed *residual* stratum is disjoint from the integral closure of a prescribed
*generic* realization stratum, residue characteristics of models witnessing both are confined
among the divisors of a single nonzero integer. Cells may be normalized independently before
entry; `y` records their integral chart coordinates, `π` reduces the normalized representatives.
This is the contrapositive form of characteristic-zero residue lifting. -/
theorem exclude_residue_stratum
    (I J : Ideal (MvPolynomial σ ℤ)) (f g : MvPolynomial σ ℤ)
    (h : ∀ x ∈ integralClosureOf (admissible I f),
        (∀ p ∈ J, aeval x p = 0) → aeval x g = 0) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
        {k : Type v} [Field k] (π : R →+* k) (y : σ → R),
        (∀ p ∈ I, aeval y p = 0) → aeval y f ≠ 0 →
        (∀ p ∈ J, aeval (π ∘ y) p = 0) → aeval (π ∘ y) g ≠ 0 → (c : k) = 0 := by
  let L := integralVanishing (admissible I f)
  obtain ⟨c, hc, t, ht⟩ := integer_certificate (L ⊔ J) g (by
    intro x hx
    exact h x (fun p hp ↦ hx p (Ideal.mem_sup_left hp)) (fun p hp ↦ hx p (Ideal.mem_sup_right hp)))
  refine ⟨c, hc, ?_⟩
  intro R _ _ _ k _ π y hy hf hj hg
  have hI : L ≤ RingHom.ker (MvPolynomial.aeval (R := ℤ) (π ∘ y)).toRingHom := by
    intro q hq
    change aeval (π ∘ y) q = 0
    rw [eval_reduce, vanish_of_admissible hy hf q hq, map_zero]
  have hJ : J ≤ RingHom.ker (MvPolynomial.aeval (R := ℤ) (π ∘ y)).toRingHom := hj
  have hcg := (sup_le hI hJ) ht
  change aeval (π ∘ y) (C c * g ^ t) = 0 at hcg
  rw [map_mul, aeval_C, map_pow, mul_eq_zero] at hcg
  exact hcg.resolve_right (pow_ne_zero _ hg)

end Erdos101.CharLift
#print axioms Erdos101.CharLift.exclude_residue_stratum
