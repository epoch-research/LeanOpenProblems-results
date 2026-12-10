import Submission.Proof.LocalDerivRegular
import Submission.Proof.LayerWallResidue

/-! # A horizontal derivation is small at a curve place

Unlike the clock derivative, the derivation here need not kill the coefficient
field `k`. We generalize the normalization bound of `LocalDerivBound` with a
separate base `k₀`. Integrality of derivatives of coefficients replaces their
vanishing. Killing a uniformizer makes the maximal ideal differential too.
-/

namespace Audit104.JetDeform
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.LayerWall Polynomial IntermediateField IsDedekindDomain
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
private theorem bounded_on_model {k₀ : Type*} [Field k₀] [Algebra k₀ F] (d : Derivation k₀ F F)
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
private theorem bounded_on_localization {k₀ : Type*} [Field k₀] [Algebra k₀ F]
    {x : F} (hx : P.ord x = 1) (d : Derivation k₀ F F)
    (hc : ∀ c : k, d (algebraMap k F c) ∈ P.integers)
    (hd : d x ∈ P.integers) (heval : ∀ r : k[X], algebraMap k[X] F r = aeval x r) :
    ∃ N : ℕ, ∀ f ∈ P.integers, P.pole (d f) ≤ N := by
  have hR (r : k[X]) : algebraMap k[X] F r ∈ P.integers :=
    heval r ▸ aeval_mem P (P.mem_integers_iff_ord_nonneg.mpr (by omega)) r
  have hdR (r : k[X]) : d (algebraMap k[X] F r) ∈ P.integers := by
    rw [heval]
    induction r using Polynomial.induction_on with
    | C c => simpa using hc c
    | add p q hp hq => simpa only [map_add] using add_mem hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, d.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (heval _ ▸ hR _) hd)
        (mul_mem (P.mem_integers_iff_ord_nonneg.mpr (by omega)) h)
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
theorem horizontal_pole_bound {k₀ : Type*} [Field k₀] [Algebra k₀ F] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FunctionField k F] {x : F} (hx : P.ord x = 1) (d : Derivation k₀ F F)
    (hc : ∀ c : k, d (algebraMap k F c) ∈ P.integers) (hd : d x ∈ P.integers) :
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
  exact bounded_on_localization P S hx d hc hd (fun _ ↦ rfl)

variable {k₀ : Type*} [Field k₀] [Algebra k₀ F] [IsAlgClosed k] [CharZero k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- If coefficients have regular derivatives and the uniformizer is stationary,
then *every* integral element has regular derivative. -/
theorem horizontal_regular {x : F} (hx : P.ord x = 1) (d : Derivation k₀ F F)
    (hc : ∀ c : k, d (algebraMap k F c) ∈ P.integers) (hd : d x = 0)
    {f : F} (hf : f ∈ P.integers) : d f ∈ P.integers := by
  obtain ⟨N,hN⟩ := horizontal_pole_bound P hx d hc (hd ▸ P.integers.zero_mem)
  induction N with
  | zero =>
    have := hN f hf
    apply P.mem_integers_iff_ord_nonneg.mpr
    unfold Place.pole at this; omega
  | succ n ih =>
    apply ih
    intro a ha
    obtain ⟨c,g,hg,rfl⟩ := exists_const_add_uniformizer_mul P hx ha
    rw [map_add,d.leibniz,hd,smul_zero,add_zero,smul_eq_mul]
    apply (P.pole_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [pole_zero_of_mem P (hc c)]; exact n.zero_le
    · rcases eq_or_ne (d g) 0 with he | he
      · simp [he]
      · have hx₀ : x ≠ 0 := fun h ↦ by simp [h] at hx
        have := hN g hg
        unfold Place.pole at *; rw [P.ord_mul hx₀ he,hx]; omega

/-- Residue commutes with the horizontal derivative, including at a ramified
place for the auxiliary function-field variable. -/
theorem horizontal_reads [Algebra k₀ k] {x : F} (hx : P.ord x = 1) (D : Derivation k₀ k k)
    (d : Derivation k₀ F F) (he : ∀ c : k, d (algebraMap k F c) = algebraMap k F (D c))
    (hd : d x = 0) {f : F} {a : k} (hf : Reads P f a) : Reads P (d f) (D a) := by
  obtain ⟨c,g,hg,hfg⟩ := exists_const_add_uniformizer_mul P hx (integral_of_reads P hf)
  have hx₀ : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hsmall {y : F} (hy : y ∈ P.integers) : P.valuation (x * y) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_right zero_le (P.mem_integers_iff.mp hy)).trans_lt
      ((P.valuation_lt_one_iff_ord_pos hx₀).mpr (by omega))
  have hc : Reads P f c := by simpa [Reads,hfg] using hsmall hg
  have hca : c = a := ((read_eq_iff P ⟨f,integral_of_reads P hf⟩ c).mpr hc).symm.trans
    ((read_eq_iff P _ a).mpr hf)
  rw [Reads,hfg,map_add,d.leibniz,he,hca,hd,smul_zero,add_zero,smul_eq_mul,add_sub_cancel_left]
  exact hsmall (horizontal_regular P hx d (fun b ↦ he b ▸ P.algebraMap_mem_integers _) hd hg)

end
end Audit104.JetDeform
