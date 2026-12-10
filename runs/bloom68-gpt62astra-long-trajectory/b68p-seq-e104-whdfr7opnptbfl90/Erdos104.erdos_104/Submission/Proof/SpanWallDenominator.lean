import Submission.Proof.SpanWallJet

/-!
# A global divisor for the extra first-jet loss

With a prepaid scalar digit the clock loss is the pole of `dₜ x` for a
uniformizer `x`. Bound `dₜ` on *one fixed normalization of the t-chart* by
its values on module generators; at any finite center localizing at units
preserves the bound. In contrast to a local boundedness argument one must not
change either the affine model or its generators when the place changes.
At infinity there is no positive clock loss. In particular `jetLossDiv` below
is unconditionally finitely supported; no Riemann–Hurwitz identity is imported.
-/

namespace Audit104.SpanWall
noncomputable section
open Audit104.Height LocalDeriv Module Polynomial IntermediateField IsDedekindDomain
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] {t : F}

/-- A concrete denominator bill from derivatives of a fixed generator list. -/
def modelDiv (ht : Transcendental k t) (G : Finset F) : Div k F :=
  G.sup fun g ↦ poleDiv k (paramDeriv k ht g)

theorem degree_modelDiv_le (ht : Transcendental k t) (G : Finset F) :
    (modelDiv ht G).degree ≤ ∑ g ∈ G, height k (paramDeriv k ht g) := by
  calc
    _ ≤ (∑ g ∈ G, poleDiv k (paramDeriv k ht g)).degree := Finsupp.degree_mono
      (Finset.sup_le fun g hg ↦ Finset.single_le_sum (f := fun g ↦ poleDiv k (paramDeriv k ht g))
        (fun _ _ _ ↦ Nat.zero_le _) hg)
    _ = _ := by simp

omit [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] in
private theorem integral_mul_pole_le (P : Place k F) {f : F} (hf : f ∈ P.integers) (g : F) :
    P.pole (f*g) ≤ P.pole g := by
  have ho := P.mem_integers_iff_ord_nonneg.mp hf
  have hp : P.pole f = 0 := Int.toNat_of_nonpos (neg_nonpos.mpr ho)
  simpa only [hp, zero_add] using pole_mul_le P f g

section Chart
variable [Algebra k[X] F] (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra k[X] S]
  [Algebra S F] [IsFractionRing S F] [IsScalarTower k[X] S F] [Module.Finite k[X] S]

/-- Evaluate on the finite normalization chart. The center and unit-denominator
argument is the one in `LocalDerivBound`; here the bound is the **specified
global** divisor of the chosen generators, and `t` need not be a local parameter. -/
theorem jetLoss_le_modelDiv (ht : Transcendental k t) (heval : ∀ r : k[X], algebraMap k[X] F r = aeval t r)
    (G : Finset S) (hG : Submodule.span k[X] (G : Set S) = ⊤) (P : Place k F) :
    jetLoss P t 1 1 ≤ modelDiv ht (G.image (algebraMap S F)) P := by
  obtain ⟨_ | u,hb,_⟩ := existsUnique_above P ht
  · rw [jetLoss_infinity P hb]; simp
  let d := paramDeriv k ht
  let R := modelDiv ht (G.image (algebraMap S F))
  have htint : t ∈ P.integers := by
    have hi := P.mem_integers_iff_ord_nonneg.mpr hb.le
    simpa only [baseUniformizer, sub_add_cancel] using add_mem hi (P.algebraMap_mem_integers u)
  have hR (r : k[X]) : algebraMap k[X] F r ∈ P.integers := by
    rw [heval]; let O : Subalgebra k F := ⟨P.integers.toSubring.toSubsemiring, P.algebraMap_mem_integers⟩
    have h : Algebra.adjoin k {t} ≤ O := Algebra.adjoin_le (Set.singleton_subset_iff.mpr htint)
    exact h (aeval_mem_adjoin_singleton k t)
  have hdR (r : k[X]) : d (algebraMap k[X] F r) ∈ P.integers := by
    rw [heval, d.map_aeval, smul_eq_mul, ← heval, show d t = 1 from paramDeriv_self k ht, mul_one]
    exact hR _
  have : Algebra.IsIntegral k[X] S := Algebra.IsIntegral.of_finite _ _
  have hS (a : S) : algebraMap S F a ∈ P.integers := P.mem_integers_of_isIntegral hR
    ((Algebra.IsIntegral.isIntegral (R := k[X]) a).map (IsScalarTower.toAlgHom k[X] S F))
  have hmodel (a : S) : P.pole (d (algebraMap S F a)) ≤ R P := by
    have h : a ∈ Submodule.span k[X] (G : Set S) := hG ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem a ha =>
      exact (Finset.le_sup (f := fun g : F ↦ poleDiv k (d g)) (Finset.mem_image_of_mem (algebraMap S F) ha)) P
    | zero => simp
    | add a b _ _ h₁ h₂ => rw [map_add, map_add]; exact (P.pole_add_le_max ..).trans (max_le h₁ h₂)
    | smul r a _ ha =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, d.leibniz, smul_eq_mul, smul_eq_mul]
      apply (P.pole_add_le_max ..).trans (max_le ((integral_mul_pole_le P (hR r) _).trans ha) ?_)
      have hh := P.mem_integers_iff_ord_nonneg.mp (mul_mem (hS a) (hdR r))
      unfold Place.pole; omega
  let Q := Height.Valuation.centerIdeal S P.valuation (fun a ↦ P.mem_integers_iff.mp (hS a))
  have hQ : Q.IsPrime := Height.Valuation.isPrime_centerIdeal _
  let z := algebraMap k[X] S (X - C u)
  have hz : algebraMap S F z = t - algebraMap k F u := by
    rw [← IsScalarTower.algebraMap_apply, heval]; simp
  have hz' : t - algebraMap k F u ≠ 0 := fun he ↦ by
    have h := (above_finite_iff P t u).mp hb; simp [he] at h
  have hzQ : z ∈ Q := by
    rw [Height.Valuation.mem_centerIdeal, hz, P.valuation_lt_one_iff_ord_pos hz']; exact hb
  have hQ₀ : Q ≠ ⊥ := fun he ↦ hz' (by
    rw [← hz, show z = 0 from Ideal.mem_bot.mp (he ▸ hzQ), map_zero])
  let q : HeightOneSpectrum S := ⟨Q,hQ,hQ₀⟩
  have hq : q.valuation F = P.valuation :=
    Height.Valuation.eq_valuation_of_forall_mem_asIdeal_iff P.valuation_surjective
      (fun a ↦ P.mem_integers_iff.mp (hS a)) (fun _ ↦ Height.Valuation.mem_centerIdeal (hR := fun a ↦ P.mem_integers_iff.mp (hS a)))
  have hloc (f : F) (hf : f ∈ P.integers) : P.pole (d f) ≤ R P := by
    obtain ⟨a,b,hab⟩ := q.exists_primeCompl_mul_eq_of_integer f (hq ▸ P.mem_integers_iff.mp hf)
    let B := algebraMap S F (b : S)
    have hvB : P.valuation B = 1 := hq ▸ q.valuation_eq_one_iff_notMem.mpr b.2
    have hB : B ≠ 0 := P.valuation.ne_zero_iff.mp (hvB ▸ one_ne_zero)
    have hiB : B⁻¹ ∈ P.integers := P.mem_integers_iff.mpr (by simp [hvB])
    have he := congrArg d hab
    change d (f * B) = _ at he
    rw [d.leibniz, smul_eq_mul, smul_eq_mul] at he
    rw [show d f = B⁻¹ * (d (algebraMap S F a) - f * d B) by rw [← he]; field_simp; ring]
    exact (integral_mul_pole_le P hiB _).trans ((P.pole_sub_le_max ..).trans
      (max_le (hmodel a) ((integral_mul_pole_le P hf _).trans (hmodel b))))
  have hl := hloc (uniformizer P) (P.mem_integers_iff_ord_nonneg.mpr (by simp))
  have he : d (uniformizer P) = (localDeriv k P (uniformizer P)) / localDeriv k P t :=
    (compare_paramDeriv k (uniformizer_transcendental P) ht).2 _
  simpa only [jetLoss_one_spare P ht one_ne_zero, one_mul, he, localDeriv_uniformizer, one_div, P.pole_inv] using hl
end Chart

/-- There is always such a list: take module generators of the normalization
of `k[t]`. The same list bounds all finite places, including ramified ones. -/
theorem exists_modelDiv (ht : Transcendental k t) : ∃ G : Finset F, ∀ P,
    jetLoss P t 1 1 ≤ modelDiv ht G P := by
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  let K := k⟮t⟯
  let : Algebra k[X] K := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra
  let : Algebra k[X] F := (aeval t).toRingHom.toAlgebra
  let e : RatFunc k ≃ₐ[k[X]] K :=
    AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t ht).toRingEquiv)
      (RatFunc.algEquivOfTranscendental_algebraMap t ht)
  have : IsFractionRing k[X] K := IsFractionRing.of_algEquiv e
  have : IsScalarTower k[X] K F := .of_algebraMap_eq fun r ↦ aeval_algebraMap_apply F (AdjoinSimple.gen k t) r
  let S := integralClosure k[X] F
  have : CharZero K := inferInstanceAs (CharZero k⟮t⟯)
  have : IsFractionRing S F := integralClosure.isFractionRing_of_finite_extension K F
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain k[X] K F S
  have : IsNoetherian k[X] S := IsIntegralClosure.isNoetherian k[X] K F S
  have : Module.Finite k[X] S := inferInstance
  obtain ⟨G,hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule k[X] S).FG)
  exact ⟨G.image (algebraMap S F), jetLoss_le_modelDiv S ht (fun _ ↦ rfl) G hG⟩

omit [IsAlgClosed k] in
private theorem loss_le_add (P : Place k F) (t a : F) :
    jetLoss P t a 1 ≤ jetLoss P t 1 1 + P.pole a⁻¹ := by
  simp only [jetLoss, P.ord_one, P.pole_inv, Place.zeroOrder]; omega

/-- With one spare digit this loss is a genuine finite divisor. This is *not*
asserted with no prepaid digit: then even unramified finite places can cost one. -/
theorem finite_jetLoss (ht : Transcendental k t) (a : F) : (fun P : Place k F ↦ jetLoss P t a 1).HasFiniteSupport := by
  obtain ⟨G,hG⟩ := exists_modelDiv ht
  exact (modelDiv ht G + poleDiv k a⁻¹).hasFiniteSupport.subset fun P hP hz ↦ by
    have hh : jetLoss P t a 1 ≤ (modelDiv ht G + poleDiv k a⁻¹) P :=
      (loss_le_add P t a).trans (add_le_add (hG P) le_rfl)
    exact hP (Nat.le_zero.mp (hz ▸ hh))

/-- Intrinsic effective global first-jet denominator divisor. -/
def jetLossDiv (ht : Transcendental k t) (a : F) : Div k F := Finsupp.ofSupportFinite _ (finite_jetLoss ht a)

@[simp] theorem jetLossDiv_apply (ht : Transcendental k t) (a : F) (P : Place k F) :
    jetLossDiv ht a P = jetLoss P t a 1 := rfl

theorem degree_jetLossDiv_le (ht : Transcendental k t) (a : F) :
    (jetLossDiv ht a).degree ≤ (jetLossDiv ht 1).degree + height k a := by
  calc
    _ ≤ (jetLossDiv ht 1 + poleDiv k a⁻¹).degree := Finsupp.degree_mono (loss_le_add · t a)
    _ = _ := by simp

theorem degree_pointDiv_jet (ht : Transcendental k t) {a : F} (ha : a ≠ 0) (f : F) :
    (pointDiv k f (jet ht a f)).degree ≤ 2*height k f + (jetLossDiv ht a).degree :=
  degree_pointDiv_jet_le ht ha _ (fun _ ↦ le_rfl) f

end
end Audit104.SpanWall
