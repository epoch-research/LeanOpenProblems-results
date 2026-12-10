import Submission.Proof.LocalDerivParameter

/-!
# A uniform bound before proving regularity

Bound the poles of a derivation on the normalization of the polynomial chart by
its poles on finitely many module generators. At the centre of the place every
local integer has a denominator of valuation one; differentiating the fraction
does not worsen this uniform bound.
-/

namespace Audit104.LocalDeriv
noncomputable section
open Audit104.Height Polynomial IntermediateField IsDedekindDomain
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

private theorem pole_zero_of_mem {a : F} (ha : a ∈ P.integers) : P.pole a = 0 := by
  have := P.mem_integers_iff_ord_nonneg.mp ha
  unfold Place.pole; omega

private theorem pole_mul_le_of_mem {a : F} (ha : a ∈ P.integers) (b : F) :
    P.pole (a * b) ≤ P.pole b := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · simp
  rcases eq_or_ne b 0 with rfl | hb₀
  · simp
  have := P.mem_integers_iff_ord_nonneg.mp ha
  simp only [Place.pole, P.ord_mul ha₀ hb₀]; omega

private theorem aeval_mem {x : F} (hx : x ∈ P.integers) (p : k[X]) :
    aeval x p ∈ P.integers := by
  let O : Subalgebra k F := ⟨P.integers.toSubring.toSubsemiring, P.algebraMap_mem_integers⟩
  have h : Algebra.adjoin k {x} ≤ O := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  exact h (aeval_mem_adjoin_singleton k x)

section Chart
variable [Algebra k[X] F] (S : Type*) [CommRing S] [IsDedekindDomain S]
  [Algebra k[X] S] [Algebra S F] [IsFractionRing S F] [IsScalarTower k[X] S F]
  [Module.Finite k[X] S]

omit [IsDedekindDomain S] [IsFractionRing S F] in
private theorem bounded_on_model (d : Derivation k F F)
    (hS : ∀ a : S, algebraMap S F a ∈ P.integers)
    (hR : ∀ r : k[X], algebraMap k[X] F r ∈ P.integers)
    (hdR : ∀ r : k[X], d (algebraMap k[X] F r) ∈ P.integers) :
    ∃ N : ℕ, ∀ a : S, P.pole (d (algebraMap S F a)) ≤ N := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule k[X] S).FG)
  let N := s.sup fun a ↦ P.pole (d (algebraMap S F a))
  refine ⟨N, fun a ↦ ?_⟩
  have ha : a ∈ Submodule.span k[X] (s : Set S) := by rw [hs]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact Finset.le_sup (f := fun b : S ↦ P.pole (d (algebraMap S F b))) ha
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact (P.pole_add_le_max _ _).trans (max_le ha hb)
  | smul r a _ ha =>
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, d.leibniz, smul_eq_mul,
      smul_eq_mul]
    apply (P.pole_add_le_max _ _).trans (max_le ((pole_mul_le_of_mem P (hR r) _).trans ha) ?_)
    rw [pole_zero_of_mem P (mul_mem (hS a) (hdR r))]
    exact Nat.zero_le _

include S in
private theorem bounded_on_localization {x : F} (hx : P.ord x = 1) (d : Derivation k F F)
    (hd : d x ∈ P.integers) (heval : ∀ r : k[X], algebraMap k[X] F r = aeval x r) :
    ∃ N : ℕ, ∀ f ∈ P.integers, P.pole (d f) ≤ N := by
  have hR (r : k[X]) : algebraMap k[X] F r ∈ P.integers :=
    heval r ▸ aeval_mem P (P.mem_integers_iff_ord_nonneg.mpr (by omega)) r
  have hdR (r : k[X]) : d (algebraMap k[X] F r) ∈ P.integers := by
    rw [heval, d.map_aeval, smul_eq_mul, ← heval]
    exact mul_mem (hR _) hd
  have : Algebra.IsIntegral k[X] S := Algebra.IsIntegral.of_finite _ _
  have hS (a : S) : algebraMap S F a ∈ P.integers :=
    P.mem_integers_of_isIntegral hR
      ((Algebra.IsIntegral.isIntegral (R := k[X]) a).map (IsScalarTower.toAlgHom k[X] S F))
  obtain ⟨N, hN⟩ := bounded_on_model P S d hS hR hdR
  let Q := Height.Valuation.centerIdeal S P.valuation (fun a ↦ P.mem_integers_iff.mp (hS a))
  have hQ : Q.IsPrime := Height.Valuation.isPrime_centerIdeal _
  let a : S := algebraMap k[X] S X
  have hax : algebraMap S F a = x := by
    change algebraMap S F (algebraMap k[X] S X) = x
    rw [← IsScalarTower.algebraMap_apply, heval, aeval_X]
  have hx₀ : x ≠ 0 := fun h ↦ by simp [h] at hx
  have haQ : a ∈ Q := by
    rw [Height.Valuation.mem_centerIdeal, hax, P.valuation_lt_one_iff_ord_pos hx₀, hx]; decide
  have hQ₀ : Q ≠ ⊥ := fun h ↦ hx₀ (by
    rw [← hax, show a = 0 from Ideal.mem_bot.mp (h ▸ haQ), map_zero])
  let q : HeightOneSpectrum S := ⟨Q, hQ, hQ₀⟩
  have hq : q.valuation F = P.valuation :=
    Height.Valuation.eq_valuation_of_forall_mem_asIdeal_iff P.valuation_surjective
      (fun a ↦ P.mem_integers_iff.mp (hS a)) (fun _ ↦ Height.Valuation.mem_centerIdeal (hR := fun a ↦ P.mem_integers_iff.mp (hS a)))
  refine ⟨N, fun f hf ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := q.exists_primeCompl_mul_eq_of_integer f (hq ▸ P.mem_integers_iff.mp hf)
  let B : F := algebraMap S F (b : S)
  have hvB : P.valuation B = 1 := hq ▸ q.valuation_eq_one_iff_notMem.mpr b.2
  have hB : B ≠ 0 := P.valuation.ne_zero_iff.mp (hvB ▸ one_ne_zero)
  have hiB : B⁻¹ ∈ P.integers := P.mem_integers_iff.mpr (by simp [hvB])
  have he := congrArg d hab
  change d (f * B) = _ at he
  rw [d.leibniz, smul_eq_mul, smul_eq_mul] at he
  have hdf : d f = B⁻¹ * (d (algebraMap S F a) - f * d B) := by
    rw [← he]; field_simp; ring
  rw [hdf]
  exact (pole_mul_le_of_mem P hiB _).trans ((P.pole_sub_le_max _ _).trans
    (max_le (hN a) ((pole_mul_le_of_mem P hf _).trans (hN b))))
end Chart

/-- Uniform boundedness on the *entire* valuation ring, not just on a chosen list of functions. -/
theorem exists_pole_bound [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FunctionField k F] {x : F} (hx : P.ord x = 1) (d : Derivation k F F) (hd : d x ∈ P.integers) :
    ∃ N : ℕ, ∀ f ∈ P.integers, P.pole (d f) ≤ N := by
  have ht := transcendental_of_ord_ne_zero P (by rw [hx]; decide)
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  let K := k⟮x⟯
  let : Algebra k[X] K := (aeval (AdjoinSimple.gen k x)).toRingHom.toAlgebra
  let : Algebra k[X] F := (aeval x).toRingHom.toAlgebra
  let e : RatFunc k ≃ₐ[k[X]] K :=
    AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental x ht).toRingEquiv)
      (RatFunc.algEquivOfTranscendental_algebraMap x ht)
  have : IsFractionRing k[X] K := IsFractionRing.of_algEquiv e
  have : IsScalarTower k[X] K F := .of_algebraMap_eq fun p ↦
    aeval_algebraMap_apply F (AdjoinSimple.gen k x) p
  let S := integralClosure k[X] F
  have : CharZero K := inferInstanceAs (CharZero k⟮x⟯)
  have : IsFractionRing S F := integralClosure.isFractionRing_of_finite_extension K F
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain k[X] K F S
  have : IsNoetherian k[X] S := IsIntegralClosure.isNoetherian k[X] K F S
  have : Module.Finite k[X] S := inferInstance
  exact bounded_on_localization P S hx d hd (fun _ ↦ rfl)

end
end Audit104.LocalDeriv
