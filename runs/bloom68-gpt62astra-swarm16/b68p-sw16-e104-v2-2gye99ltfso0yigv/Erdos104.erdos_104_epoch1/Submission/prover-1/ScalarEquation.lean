import Mathlib
set_option autoImplicit false
namespace Erdos104.ScalarEquation
open MvPolynomial Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k E ι : Type*} [Field k] [Field E] [Algebra k E]
abbrev rest (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E] (x : ι → E) (a : ι) :
    IntermediateField k E := IntermediateField.adjoin k (Set.range fun j : {j // j ≠ a} => x j)
theorem one_coordinate (x : ι → E) (a : ι)
    (hi : AlgebraicIndependent k (fun j : {j // j ≠ a} => x j))
    (H : MvPolynomial ι k) (irr : Irreducible H) (van : MvPolynomial.aeval x H = 0) :
    H.degreeOf a = (minpoly (rest k x a) (x a)).natDegree ∧
    ∀ P : MvPolynomial ι k, MvPolynomial.aeval x P = 0 ↔ H ∣ P := by
  classical
  let J := {j : ι // j ≠ a}
  let B := MvPolynomial J k
  let A := Algebra.adjoin k (Set.range fun j : J => x j)
  let F := rest k x a
  let b : B →+* F := (algebraMap A F).comp hi.aevalEquiv.toRingHom
  let : Algebra B F := b.toAlgebra
  have : IsFractionRing B F := IsFractionRing.of_ringEquiv_left hi.aevalEquiv.toRingEquiv (fun _ => rfl)
  let e := (renameEquiv k (Equiv.optionSubtypeNe a).symm).trans (optionEquivLeft k J)
  let u (p : MvPolynomial ι k) := (e p).map b
  have deg (p : MvPolynomial ι k) : (u p).natDegree = p.degreeOf a := by
    dsimp only [u]
    rw [natDegree_map_eq_of_injective (show Function.Injective b from IsFractionRing.injective B F), degreeOf_eq_natDegree]
    rfl
  have beval (v : B) : (b v : E) = MvPolynomial.aeval (fun j : J => x j) v := hi.algebraMap_aevalEquiv v
  have atX (j : ι) : Polynomial.aeval (x a) (u (MvPolynomial.X j)) = x j := by
    by_cases h : j = a
    · subst j
      simp [u, e, renameEquiv_apply, Equiv.optionSubtypeNe_symm_apply]
    · simp [u, e, renameEquiv_apply, Equiv.optionSubtypeNe_symm_apply, h, beval]
  have hev (p : MvPolynomial ι k) : Polynomial.aeval (x a) (u p) = MvPolynomial.aeval x p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [u, e, renameEquiv_apply, beval]
    | add p q hp hq => simpa only [u, map_add, Polynomial.map_add] using congrArg₂ (· + ·) hp hq
    | mul_X p j hp => simpa only [u, map_mul, Polynomial.map_mul, MvPolynomial.aeval_X]
        using congrArg₂ (· * ·) hp (atX j)
  have he : Irreducible (e H) := (MulEquiv.irreducible_iff e).2 irr
  have hvan : Polynomial.aeval (x a) (u H) = 0 := (hev H).trans van
  have hn : (e H).natDegree ≠ 0 := by
    intro h
    have h0 := eq_C_of_natDegree_eq_zero h
    have hh := hvan
    change Polynomial.aeval (x a) ((e H).map b) = 0 at hh
    rw [h0, Polynomial.map_C, Polynomial.aeval_C] at hh
    have hz : b ((e H).coeff 0) = 0 := (algebraMap F E).injective (hh.trans (map_zero _).symm)
    have hc : (e H).coeff 0 = 0 := (IsFractionRing.injective B F) (hz.trans (map_zero b).symm)
    exact he.ne_zero (h0.trans (by rw [hc, Polynomial.C_0]))
  have hp := he.isPrimitive hn
  have hir : Irreducible (u H) := (hp.irreducible_iff_irreducible_map_fraction_map (K := F)).1 he
  refine ⟨?_, fun P => ?_⟩
  · rw [← deg H, ← minpoly.eq_of_irreducible hir hvan, natDegree_mul_C
      (inv_ne_zero (leadingCoeff_ne_zero.mpr hir.ne_zero))]
  · rw [← hev P, hir.dvd_iff_aeval_eq_zero hvan]
    exact ((hp.dvd_iff_fraction_map_dvd_fraction_map F).symm).trans (map_dvd_iff e)
theorem exists_equation [Nonempty ι] (x : ι → E)
    (hi : ∀ a : ι, AlgebraicIndependent k (fun j : {j // j ≠ a} => x j))
    (hd : ¬AlgebraicIndependent k x) :
    ∃ H : MvPolynomial ι k, Irreducible H ∧ MvPolynomial.aeval x H = 0 ∧
      (∀ a, H.degreeOf a = (minpoly (rest k x a) (x a)).natDegree) ∧
      ∀ P : MvPolynomial ι k, MvPolynomial.aeval x P = 0 ↔ H ∣ P := by
  classical
  let I := RingHom.ker (MvPolynomial.aeval (R := k) x)
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have hn : I ≠ ⊥ := fun he => hd (algebraicIndependent_iff_injective_aeval.mpr
    ((RingHom.injective_iff_ker_eq_bot _).mpr he))
  obtain ⟨H, hH, hP⟩ := hI.exists_mem_prime_of_ne_bot hn
  refine ⟨H, hP.irreducible, hH, fun a => (one_coordinate x a (hi a) H hP.irreducible hH).1, ?_⟩
  let a : ι := Classical.arbitrary ι
  exact (one_coordinate x a (hi a) H hP.irreducible hH).2
end Erdos104.ScalarEquation
