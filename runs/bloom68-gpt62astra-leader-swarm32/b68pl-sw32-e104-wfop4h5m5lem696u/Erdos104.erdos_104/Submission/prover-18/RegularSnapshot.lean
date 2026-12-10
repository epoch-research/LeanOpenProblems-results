import Mathlib

/-! A specialization of an integral coordinate ring to an ordinary field point extends
to an actual subring of its fraction field containing every fraction regular at the point. -/
namespace Erdos104.RegularSnapshot
noncomputable section
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

/-- Simultaneously lift every ordinary-regular fraction through a single subring of the
generic field and evaluate there by one genuine ring homomorphism. -/
theorem regular (τ : R →+* k) :
    ∃ A : Subring (FractionRing R), ∃ f : A →+* k, ∀ p q : R, τ q ≠ 0 →
      ∃ y : A, (y : FractionRing R) = algebraMap R _ p / algebraMap R _ q ∧ f y = τ p / τ q := by
  let P := RingHom.ker τ
  haveI : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let ι : L →+* FractionRing R := algebraMap _ _
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have hUnits (u : P.primeCompl) : IsUnit (τ u.val) := isUnit_iff_ne_zero.mpr u.property
  let g : L →+* k := IsLocalization.lift hUnits
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h),ι.rangeRestrict_surjective⟩
  refine ⟨ι.range,g.comp e.symm.toRingHom,?_⟩
  intro p q hq
  let m : P.primeCompl := ⟨q,hq⟩
  let y := IsLocalization.mk' L p m
  refine ⟨e y, ?_, ?_⟩
  · change ι y = _
    have hq0 : q ≠ 0 := fun he => hq (he ▸ τ.map_zero)
    have hqf : algebraMap R (FractionRing R) q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hq0
    apply (eq_div_iff hqf).mpr
    have hh := congrArg ι (IsLocalization.mk'_spec L p m)
    simpa only [ι,y,m,map_mul,← IsScalarTower.algebraMap_apply R L (FractionRing R)] using hh
  · change g (e.symm (e y)) = _
    rw [e.symm_apply_apply]
    apply (eq_div_iff hq).mpr; have hh := congrArg g (IsLocalization.mk'_spec L p m)
    simpa only [g,y,m,map_mul,IsLocalization.lift_eq] using hh


variable {A : Type*} [CommRing A]

/-- `g` need only specialize the defining ideal; it need not factor through any
nontrivial constant field extension of the generic function field. -/
theorem quotient (I : Ideal A) [I.IsPrime] (g : A →+* k) (h : I ≤ RingHom.ker g) :
    ∃ S : Subring (FractionRing (A ⧸ I)), ∃ f : S →+* k, ∀ p q : A, g q ≠ 0 →
      ∃ y : S, (y : FractionRing (A ⧸ I)) = algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I p) /
          algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I q) ∧ f y = g p / g q := by
  let τ := Ideal.Quotient.lift I g (fun _ hf => h hf)
  obtain ⟨S,f,H⟩ := regular τ
  exact ⟨S,f,fun p q hq => H (Ideal.Quotient.mk I p) (Ideal.Quotient.mk I q) hq⟩

end
end Erdos104.RegularSnapshot
