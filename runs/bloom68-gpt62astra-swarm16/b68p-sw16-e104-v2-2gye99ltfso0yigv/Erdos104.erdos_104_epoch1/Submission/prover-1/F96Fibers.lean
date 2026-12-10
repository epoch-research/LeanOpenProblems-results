/-
Copyright (c) 2026. Released under Apache 2.0.
The finite-ramification lemma below adapts Algebra.finite_compl_unramifiedLocus
from Tau Ceti (TauCeti/RingTheory/DedekindDomain/RamificationLocus.lean).
-/
import Submission.F96PinIntegration
import Mathlib

open WithZero Polynomial Function Filter IsDedekindDomain
open scoped nonZeroDivisors

namespace Erdos104.PinFibers

private noncomputable abbrev poly {F : Type*} [Field F] := algebraMap F[X] (RatFunc F)

structure Fibers (F K : Type*) [Field F] [Field K] [Algebra (RatFunc F) K] where
  val : F → Valuation K ℤᵐ⁰
  uniform : ∀ᶠ a in cofinite,
    val a (algebraMap (RatFunc F) K (RatFunc.X-RatFunc.C a)) = WithZero.exp (-1)
  residue : ∀ a p, val a (algebraMap (RatFunc F) K (poly p)) = 1 ↔ p.eval a ≠ 0
  regular : ∀ y : K, y ≠ 0 → ∀ᶠ a in cofinite, val a y = 1

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- Adapted from Tau Ceti's RamificationLocus.lean. -/
private theorem finite_ram (A B : Type*) [CommRing A] [IsDedekindDomain A]
    [CommRing B] [Algebra A B] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    [Module.Finite A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)] :
    (Algebra.unramifiedLocus A B)ᶜ.Finite := by
  refine Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal) ?_
    fun _ _ _ _ h => PrimeSpectrum.ext h
  refine ((Ideal.finite_factors (differentIdeal_ne_bot (A := A) (B := B))).image
    HeightOneSpectrum.asIdeal).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have hdvd : p.asIdeal ∣ differentIdeal A B := dvd_differentIdeal_iff.mpr hp
  have hbot : p.asIdeal ≠ ⊥ := fun h =>
    differentIdeal_ne_bot (A := A) (B := B) (eq_bot_iff.mpr (h ▸ Ideal.le_of_dvd hdvd))
  exact ⟨HeightOneSpectrum.ofPrime (Ideal.prime_of_isPrime hbot p.isPrime), hdvd, rfl⟩

private noncomputable def primeAt {F : Type*} [Field F] (a : F) : HeightOneSpectrum F[X] :=
  ⟨Ideal.span {X - C a}, (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2
    (irreducible_X_sub_C a).prime, by simp [X_sub_C_ne_zero]⟩

private theorem mem_primeAt {F : Type*} [Field F] (a : F) (p : F[X]) :
    p ∈ (primeAt a).asIdeal ↔ p.eval a = 0 :=
  Ideal.mem_span_singleton.trans dvd_iff_isRoot

private theorem primeAt_inj {F : Type*} [Field F] : Injective (primeAt (F := F)) := by
  intro a b h
  have ha : X - C a ∈ (primeAt a).asIdeal := (mem_primeAt _ _).2 (by simp)
  rw [h, mem_primeAt] at ha
  exact (sub_eq_zero.mp (by simpa using ha : b - a = 0)).symm

private theorem choose_above (A B : Type*) [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]
    (p : HeightOneSpectrum A) : ∃ q : HeightOneSpectrum B, q.asIdeal.LiesOver p.asIdeal := by
  have :=  p.isPrime.isMaximal p.ne_bot
  obtain ⟨q,hq,h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p.asIdeal
  have hnb : q ≠ ⊥ := by
    intro h0
    have hh := h.over
    rw [h0] at hh
    exact p.ne_bot (hh.trans (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective A B)))
  exact ⟨⟨q,hq.isPrime,hnb⟩,h⟩

set_option maxHeartbeats 600000 in
theorem exists_fibers (F K : Type*) [Field F] [CharZero F] [Field K] [Algebra (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] : Nonempty (Fibers F K) := by
  classical
  let A := F[X]
  let E := RatFunc F
  let : Algebra A K := ((algebraMap E K).comp (algebraMap A E)).toAlgebra
  let : IsScalarTower A E K := IsScalarTower.of_algebraMap_eq' rfl
  let B := integralClosure A K
  let : IsFractionRing B K := IsIntegralClosure.isFractionRing_of_finite_extension A E K B
  let : IsDedekindDomain B := integralClosure.isDedekindDomain A E K
  let : Module.Finite A B := IsIntegralClosure.finite A E K B
  have : Module.IsTorsionFree A K := Module.IsTorsionFree.trans_faithfulSMul A E K
  have : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A K
  let p (a : F) := primeAt a
  choose q hq using fun a : F => choose_above A B (p a)
  have hqi : Injective q := by
    intro a b hab
    apply primeAt_inj
    apply HeightOneSpectrum.asIdeal_injective
    exact (hq a).over.trans ((congrArg (fun v : HeightOneSpectrum B => v.asIdeal.under A) hab).trans
      (hq b).over.symm)
  have hj : Injective (fun a : F => (⟨(q a).asIdeal, (q a).isPrime⟩ : PrimeSpectrum B)) := by
    intro a b hab
    exact hqi (HeightOneSpectrum.asIdeal_injective (congrArg PrimeSpectrum.asIdeal hab))
  have hnr : ∀ᶠ a : F in cofinite, Algebra.IsUnramifiedAt A (q a).asIdeal := by
    rw [eventually_cofinite]
    refine ((finite_ram A B).preimage hj.injOn).subset ?_
    intro x hx
    exact hx
  refine ⟨fun a => (q a).valuation K, ?_, ?_, ?_⟩
  · filter_upwards [hnr] with a ha
    have :=  hq a
    have :=  (q a).isPrime
    have hidx : (p a).asIdeal.ramificationIdx' (q a).asIdeal = 1 := by
      rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (p a).ne_bot]
      exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
    rw [← (p a).valuation_liesOver K (q a), hidx, pow_one]
    change (p a).valuation E (poly X - poly (C a)) = _
    rw [← map_sub, HeightOneSpectrum.valuation_of_algebraMap]
    exact (p a).intValuation_singleton (X_sub_C_ne_zero a) rfl
  · intro a r
    rw [← IsScalarTower.algebraMap_apply A E K, IsScalarTower.algebraMap_apply A B K,
      HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact not_congr <| (show algebraMap A B r ∈ (q a).asIdeal ↔ r ∈ (p a).asIdeal from by
      rw [(hq a).over]; rfl).trans (mem_primeAt a r)
  · intro y hy
    have hle (x : K) : ∀ᶠ a in cofinite, (q a).valuation K x ≤ 1 := by
      rw [eventually_cofinite]
      refine ((HeightOneSpectrum.Support.finite B x).preimage hqi.injOn).subset ?_
      exact fun a ha => lt_of_not_ge ha
    filter_upwards [hle y, hle y⁻¹] with a ha hb
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))] at hb
    exact le_antisymm ha hb

section Descent

variable {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra (RatFunc F) K]

private noncomputable abbrev up := algebraMap (RatFunc F) K
private noncomputable abbrev valD (a b : F) (y : K) : K :=
  up (RatFunc.X - RatFunc.C a) * (y - up (RatFunc.C b))

theorem notSquare_uniformizer : ¬ IsSquare (WithZero.exp (-1 : ℤ)) := by
  rintro ⟨u,hu⟩
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  have hh := congrArg WithZero.log hu
  rw [WithZero.log_exp, WithZero.log_mul hne hne] at hh
  omega

omit [CharZero F] in
private theorem val_const (G : Fibers F K) (a b : F) (hb : b ≠ 0) :
    G.val a (up (RatFunc.C b)) = 1 :=
  (G.residue a (C b)).2 (by simpa using hb)

omit [CharZero F] in
private theorem val_const_le (G : Fibers F K) (a b : F) :
    G.val a (up (RatFunc.C b)) ≤ 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [up]
  exact (val_const G a b hb).le

private theorem val_lt_of_square (G : Fibers F K) (a b : F) (y : K)
    (hu : G.val a (up (RatFunc.X-RatFunc.C a)) = WithZero.exp (-1))
    (hy : G.val a y ≤ 1) (hd : IsSquare (valD a b y * (valD a b y - 4))) :
    G.val a (y - up (RatFunc.C b)) < 1 := by
  by_contra! h
  have he := le_antisymm ((G.val a).map_sub_le hy (val_const_le G a b)) h
  have hD : G.val a (valD a b y) = WithZero.exp (-1) := by
    rw [valD, map_mul, hu, he, mul_one]
  have h4 : G.val a 4 = 1 := by
    simpa only [map_ofNat, up] using val_const G a 4 (by norm_num)
  have hlt : G.val a (valD a b y) < G.val a 4 := by
    rw [hD, h4, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hs := hd.map (G.val a)
  rw [map_mul, (G.val a).map_sub_eq_of_lt_right hlt, h4, hD, mul_one] at hs
  exact notSquare_uniformizer hs

omit [Field F] [CharZero F] in
private theorem tendsto_pins {a : ℕ → F} (ha : Injective a) : Tendsto a atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]; exact ha.tendsto_cofinite

private theorem close_pins (G : Fibers F K) (y : K) (a b : ℕ → F) (ha : Injective a)
    (hd : ∀ n, IsSquare (valD (a n) (b n) y * (valD (a n) (b n) y - 4))) :
    ∀ᶠ n in atTop, G.val (a n) (y - up (RatFunc.C (b n))) < 1 := by
  have hy : ∀ᶠ c in cofinite, G.val c y ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    exact (G.regular y hy).mono fun _ h => h.le
  filter_upwards [(tendsto_pins ha).eventually G.uniform,(tendsto_pins ha).eventually hy]
    with n hu hy'
  exact val_lt_of_square G _ _ _ hu hy' (hd n)

omit [CharZero F] in
private theorem point_unique (G : Fibers F K) (y y' : K) (a b : ℕ → F) (ha : Injective a)
    (h : ∀ᶠ n in atTop, G.val (a n) (y - up (RatFunc.C (b n))) < 1)
    (h' : ∀ᶠ n in atTop, G.val (a n) (y' - up (RatFunc.C (b n))) < 1) : y = y' := by
  by_contra hne
  obtain ⟨n,h₁,h₂,h₃⟩ := (h.and (h'.and ((tendsto_pins ha).eventually
    (G.regular (y-y') (sub_ne_zero.mpr hne))))).exists
  let A := up (K := K) (RatFunc.C (b n))
  have hmax := (max_lt h₁ h₂)
  have hn : y - y' = (y-A) - (y'-A) := by abel
  have hc := (G.val (a n)).map_sub_le (le_max_left (G.val (a n) (y-A)) (G.val (a n) (y'-A)))
    (le_max_right (G.val (a n) (y-A)) (G.val (a n) (y'-A)))
  exact ((hn ▸ h₃).not_lt) (hc.trans_lt hmax)

omit [CharZero F] in
private theorem graph_regular (G : Fibers F K) (f : RatFunc F) (a b : F)
    (hb : f.denom.eval a ≠ 0) (hc : G.val a (up f - up (RatFunc.C b)) < 1) :
    RatFunc.eval (RingHom.id F) a f = b := by
  by_contra hne
  have hnum : (f.num - C b * f.denom).eval a ≠ 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_ne_zero]
    simpa [RatFunc.eval, div_eq_iff hb] using hne
  have he : up (K := K) f - up (RatFunc.C b) =
      up (poly (f.num - C b * f.denom)) / up (poly f.denom) := by
    nth_rw 1 [← RatFunc.num_div_denom f]
    simp only [map_div₀, map_sub, map_mul, RatFunc.algebraMap_C, poly]
    rw [sub_div, mul_div_cancel_right₀]
    exact (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
  rw [he, map_div₀, (G.residue a _).2 hnum, (G.residue a _).2 hb, div_one] at hc
  exact hc.false

omit [CharZero F] in
private theorem square_map {L : Type*} [Field L] [Algebra (RatFunc F) L]
    (φ : K →ₐ[RatFunc F] L) (a b : F) (y : K)
    (h : IsSquare (valD a b y * (valD a b y - 4))) :
    IsSquare (valD a b (φ y) * (valD a b (φ y) - 4)) := by
  simpa only [valD, map_mul, map_sub, map_ofNat, up, φ.commutes] using h.map φ

theorem rational_graph [FiniteDimensional (RatFunc F) K] (y : K) (a b : ℕ → F) (ha : Injective a)
    (hd : ∀ n, let ι := algebraMap (RatFunc F) K
               let D := ι (RatFunc.X - RatFunc.C (a n)) * (y - ι (RatFunc.C (b n)))
               IsSquare (D*(D-4))) :
    ∃ f : RatFunc F, y = algebraMap (RatFunc F) K f ∧ ∀ᶠ n in atTop,
      f.denom.eval (a n) ≠ 0 ∧ RatFunc.eval (RingHom.id F) (a n) f = b n := by
  classical
  let E := RatFunc F
  let L := IntermediateField.normalClosure E K (AlgebraicClosure E)
  let φ : K →ₐ[E] L := (normalClosure.algHomEquiv E K (AlgebraicClosure E)).symm IsAlgClosed.lift
  let G := (exists_fibers F L).some
  have H (ψ : K →ₐ[E] L) : ∀ᶠ n in atTop, G.val (a n) (ψ y - up (RatFunc.C (b n))) < 1 :=
    close_pins G (ψ y) a b ha fun n => square_map ψ _ _ _ (hd n)
  have hy : φ y ∈ Set.range (algebraMap E L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).2
    intro σ
    exact point_unique G _ _ a b ha (H (σ.toAlgHom.comp φ)) (H φ)
  obtain ⟨f,hf⟩ := hy
  refine ⟨f,φ.injective ((φ.commutes f).trans hf).symm, ?_⟩
  have hreg : ∀ᶠ c in cofinite, f.denom.eval c ≠ 0 := by
    rw [eventually_cofinite]
    refine (finite_setOfPred_isRoot f.denom_ne_zero).subset ?_
    intro c hc
    exact not_not.mp hc
  filter_upwards [(tendsto_pins ha).eventually hreg,H φ] with n hn hh
  exact ⟨hn, graph_regular G f _ _ hn (hf.symm ▸ hh)⟩

theorem finiteParity [FiniteDimensional (RatFunc F) K] :
    ∃ S : Finset F, Erdos104.FinitePins.ExceptionalParity K S := by
  classical
  let G := (exists_fibers F K).some
  obtain ⟨S,hS⟩ := (eventually_cofinite.mp G.uniform).exists_finset_coe
  refine ⟨S, ?_⟩
  intro c p q hp hq hsq
  by_contra hn
  have hu : G.val c (up (RatFunc.X - RatFunc.C c)) = WithZero.exp (-1) := by
    have hh : c ∉ (S : Set F) := hn
    rw [hS] at hh
    exact not_not.mp hh
  have h := hsq.map (G.val c)
  change IsSquare (G.val c (up ((RatFunc.X - RatFunc.C c) * poly p / poly q))) at h
  rw [map_div₀, map_mul, map_div₀, map_mul, (G.residue c _).2 hp, (G.residue c _).2 hq,
    hu, mul_one, div_one] at h
  exact notSquare_uniformizer h

end Descent

theorem uniform_pin_bound : Erdos104.PinTable.UniformBound :=
  Erdos104.PinTable.pin_bound_of_fibers (fun _ _ _ _ _ _ _ => rational_graph)
    (fun _ _ _ _ _ _ _ => finiteParity)

end Erdos104.PinFibers
