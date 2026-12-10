import Mathlib
import Submission.Foundation19.FieldTheory.FunctionField.Divisor.ProductFormula
import Submission.Foundation19.FieldTheory.FunctionField.Differential.Kaehler

/-! # Boundedness and order of a derivation of an algebraic function field -/

open TauCeti
open scoped nonZeroDivisors

namespace Erdos104.FF19

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem affine_clear (B : Type*) [CommRing B] [Algebra k B] [Algebra B F]
    [IsScalarTower k B F] [IsDomain B] [IsFractionRing B F] [Algebra.FiniteType k B]
    (D : Derivation k F F) :
    ∃ u : F, u ≠ 0 ∧ ∀ b : B, u * D (algebraMap B F b) ∈ Set.range (algebraMap B F) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R := k) (A := B))
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples B⁰ s (fun b : B => D (algebraMap B F b))
  let u := algebraMap B F c.1
  refine ⟨u, mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.ne_zero c.2), ?_⟩
  intro b
  have hb : b ∈ Algebra.adjoin k (s : Set B) := hs ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem a ha => simpa [u, Algebra.smul_def, IsLocalization.IsInteger] using hc a ha
  | algebraMap a => simp [← IsScalarTower.algebraMap_apply, D.map_algebraMap]
  | add a b ha hb ha' hb' =>
    obtain ⟨A, hA⟩ := ha'; obtain ⟨B', hB'⟩ := hb'
    exact ⟨A+B', by simp [map_add, hA, hB', mul_add]⟩
  | mul a b ha hb ha' hb' =>
    obtain ⟨A, hA⟩ := ha'; obtain ⟨B', hB'⟩ := hb'
    exact ⟨a*B'+b*A, by simp [map_mul, hA, hB', D.leibniz, smul_eq_mul]; ring⟩

theorem local_clear_of_affine (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra B F]
    [IsFractionRing B F] (P : Place k F) (D : Derivation k F F) {u : F}
    (hb : ∀ b : B, algebraMap B F b ∈ P.integers)
    (hu : ∀ b : B, u * D (algebraMap B F b) ∈ P.integers) :
    ∀ x ∈ P.integers, u * D x ∈ P.integers := by
  intro x hx
  let p := P.center hb
  let S := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F p
  have hS : S = P.integers := P.valuationSubringAtPrime_eq_integers hb
  have hxS : x ∈ S := hS ▸ hx
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj p.asIdeal.primeCompl (⟨x,hxS⟩ : S)
  have hab' : x * algebraMap B F (b:B) = algebraMap B F a := by
    exact congrArg (algebraMap (↥S) F) hab |>.trans (IsScalarTower.algebraMap_apply B S F a).symm
  have hpb := (P.mem_center_asIdeal hb (r := (b:B))).not.mp b.2
  have hunit : P.valuation (algebraMap B F (b:B)) = 1 :=
    le_antisymm (P.mem_integers_iff.mp (hb _)) (le_of_not_gt hpb)
  have hbn : algebraMap B F (b:B) ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hunit; exact zero_ne_one hunit
  have hi : (algebraMap B F (b:B))⁻¹ ∈ P.integers := P.mem_integers_iff.mpr (by simp [hunit])
  have hDb := congrArg D hab'
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hDb
  have he : u * D x = (u * D (algebraMap B F a) - x * (u * D (algebraMap B F (b:B)))) *
      (algebraMap B F (b:B))⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ hbn).mpr
    linear_combination u*hDb
  rw [he]; exact mul_mem (sub_mem (hu _) (mul_mem hx (hu _))) hi

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

theorem chart_clear [CharZero k] [CharZero F] (hF : IsFunctionField k F) (D : Derivation k F F)
    {t : F} (ht : Transcendental k t) :
    ∃ u : F, u ≠ 0 ∧ ∀ P : Place k F, t ∈ P.integers →
      ∀ x ∈ P.integers, u * D x ∈ P.integers := by
  classical
  let A := Algebra.adjoin k ({t} : Set F)
  let B := integralClosure A F
  let e := Polynomial.algEquivOfTranscendental k t ht
  let : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective e e.surjective
  let : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin ht
  let : IsDedekindDomain B := integralClosure.isDedekindDomain A k⟮t⟯ F
  let : IsFractionRing B F := integralClosure.isFractionRing_of_finite_extension k⟮t⟯ F
  let : Module.Finite A B := IsIntegralClosure.finite A k⟮t⟯ F B
  let : Algebra.FiniteType k A := Algebra.FiniteType.equiv inferInstance e
  let : Algebra k B := (B.restrictScalars k).algebra
  let : IsScalarTower k B F := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k A B := .of_algebraMap_eq fun _ => rfl
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨u, hu, hd⟩ := affine_clear B D
  refine ⟨u,hu,fun P hP => ?_⟩
  have hb : ∀ b : B, algebraMap B F b ∈ P.integers :=
    fun b => P.mem_integers_of_isIntegral_adjoin hP b.2
  apply local_clear_of_affine B P D hb
  intro b; obtain ⟨b', he⟩ := hd b; exact he ▸ hb b'

def OrdGE (P : Place k F) (x : F) (s : ℤ) : Prop := x = 0 ∨ s ≤ P.ord x

namespace OrdGE
variable {P : Place k F} {x y : F} {l m s : ℤ}

theorem self (P : Place k F) (x : F) : OrdGE P x (P.ord x) := .inr le_rfl

theorem mono (h : OrdGE P x l) (hs : s ≤ l) : OrdGE P x s := h.imp_right (hs.trans ·)

theorem add (hx : OrdGE P x s) (hy : OrdGE P y s) : OrdGE P (x+y) s := by
  rcases hx with rfl|hx; · simpa using hy
  rcases hy with rfl|hy; · rw [add_zero]; exact .inr hx
  by_cases h : x+y=0; · exact .inl h
  exact .inr ((le_min hx hy).trans (P.min_ord_le_ord_add h))

theorem mul (hx : OrdGE P x l) (hy : OrdGE P y m) : OrdGE P (x*y) (l+m) := by
  by_cases ax : x=0; · exact .inl (by simp [ax])
  by_cases ay : y=0; · exact .inl (by simp [ay])
  exact .inr (P.ord_mul ax ay ▸ add_le_add (hx.resolve_left ax) (hy.resolve_left ay))

end OrdGE

theorem exists_local_bound [CharZero k] [CharZero F] (hF : IsFunctionField k F)
    (D : Derivation k F F) :
    ∃ c : Place k F → ℤ, (∀ P, 0 ≤ c P) ∧ Set.Finite (Function.support c) ∧
      ∀ P : Place k F, ∀ x ∈ P.integers, OrdGE P (D x) (-c P) := by
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  obtain ⟨a,ha,ha'⟩ := chart_clear hF D ht
  obtain ⟨b,hb,hb'⟩ := chart_clear hF D (t := t⁻¹) (fun h => ht (IsAlgebraic.inv_iff.mp h))
  let c (P : Place k F) := max 0 (max (P.ord a) (P.ord b))
  refine ⟨c, fun _ => le_max_left .., (Set.Finite.union (Place.finite_setOf_ord_ne_zero hF a)
    (Place.finite_setOf_ord_ne_zero hF b)).subset ?_, ?_⟩
  · intro P hp; change P.ord a ≠ 0 ∨ P.ord b ≠ 0
    contrapose! hp; simp [Function.support, c, hp.1, hp.2]
  intro P x hx
  by_cases hz : D x = 0; · exact .inl hz
  right
  by_cases hm : t ∈ P.integers
  · have hh := P.mem_integers_iff_ord_nonneg.mp (ha' P hm x hx)
    rw [P.ord_mul ha hz] at hh; dsimp [c]; omega
  · have hm' := P.integers.mem_or_inv_mem t
    have hh := P.mem_integers_iff_ord_nonneg.mp (hb' P (hm'.resolve_left hm) x hx)
    rw [P.ord_mul hb hz] at hh; dsimp [c]; omega

private theorem ord_intCast (P : Place k F) (n : ℤ) : P.ord (n:F) = 0 :=
  by simpa only [map_intCast] using P.ord_algebraMap (n:k)

private theorem deriv_expand (D : Derivation k F F) {π : F} (hπ : π ≠ 0)
    (n : ℤ) (v : F) : D (π^n*v) = π^(n-1) * ((n:F)*D π*v + π*D v) := by
  rw [D.leibniz, D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hp : π^(n-1)*π = π^n := by rw [← zpow_add_one₀ hπ, sub_add_cancel]
  linear_combination -(D v)*hp

theorem deriv_lower (P : Place k F) (D : Derivation k F F) {c : ℤ}
    (hc : ∀ x ∈ P.integers, OrdGE P (D x) (-c)) (f : F) :
    OrdGE P (D f) (P.ord f - 1 - c) := by
  by_cases hf : f = 0; · exact .inl (by simp [hf])
  obtain ⟨π,hπ,ho⟩ := P.exists_ne_zero_ord_eq 1
  let n := P.ord f
  let v := f/π^n
  have hov : P.ord v = 0 := by simp [v,n,P.ord_div_zpow hf hπ,ho]
  have hπm : π ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hvm : v ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (hov ▸ le_rfl)
  have he : f = π^n*v := by dsimp only [v]; field_simp
  have hD : D f = π^(n-1) * ((n:F)*D π*v + π*D v) := (congrArg D he).trans (deriv_expand D hπ n v)
  have hl := ((OrdGE.self P (n:F)).mul (hc _ hπm)).mul (OrdGE.self P v)
  rw [ord_intCast,hov,zero_add,add_zero] at hl
  have hr := (OrdGE.self P π).mul (hc _ hvm)
  rw [ho] at hr
  have hh := (OrdGE.self P (π^(n-1))).mul (hl.add (hr.mono (by omega)))
  simpa only [hD,P.ord_zpow,ho,mul_one,n,sub_eq_add_neg] using hh

theorem deriv_exact [CharZero F] (P : Place k F) (D : Derivation k F F) {π : F}
    (ho : P.ord π = 1) (hdπ : D π = 1) (hc : ∀ x ∈ P.integers, D x ∈ P.integers)
    {f : F} (hf : P.ord f ≠ 0) : D f ≠ 0 ∧ P.ord (D f) = P.ord f - 1 := by
  have hπ : π ≠ 0 := fun h => by simp [h] at ho
  have hf' : f ≠ 0 := fun h => by simp [h] at hf
  let n := P.ord f
  let v := f/π^n
  have hov : P.ord v = 0 := by simp [v,n,P.ord_div_zpow hf' hπ, ho]
  have hv : v ≠ 0 := div_ne_zero hf' (zpow_ne_zero _ hπ)
  have hvm : v ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (hov ▸ le_rfl)
  have he : f = π^n*v := by dsimp only [v]; field_simp
  have hD := (congrArg D he).trans (deriv_expand D hπ n v)
  rw [hdπ, mul_one] at hD
  have hn : (n:F) ≠ 0 := Int.cast_ne_zero.mpr hf
  have hnv := mul_ne_zero hn hv
  have h0 : P.ord ((n:F)*v) = 0 := by rw [P.ord_mul hn hv, ord_intCast, hov, add_zero]
  have hx : ((n:F)*v + π*D v) ≠ 0 ∧ P.ord ((n:F)*v + π*D v) = 0 := by
    by_cases hz : D v = 0
    · simpa [hz] using And.intro hnv h0
    have hy := P.mem_integers_iff_ord_nonneg.mp (hc _ hvm)
    have hgt : 0 < P.ord (π*D v) := by rw [P.ord_mul hπ hz, ho]; omega
    refine ⟨fun h => ?_, ?_⟩
    · have e := congrArg P.ord (eq_neg_of_add_eq_zero_left h)
      rw [P.ord_neg,h0] at e; omega
    · rw [P.ord_add_eq_min_of_ord_ne hnv (mul_ne_zero hπ hz) (by omega),h0,min_eq_left hgt.le]
  rw [hD]
  exact ⟨mul_ne_zero (zpow_ne_zero _ hπ) hx.1, by rw [P.ord_mul (zpow_ne_zero _ hπ) hx.1,
    P.ord_zpow, ho, hx.2, mul_one, add_zero]⟩

theorem exists_derivative_estimates [IsAlgClosed k] [CharZero k] [CharZero F]
    (hF : IsFunctionField k F) (D : Derivation k F F) {t : F} (ht : D t = 1) :
    ∃ (c : Place k F → ℤ) (S : Finset (Place k F)), (∀ P, 0 ≤ c P) ∧
      (∀ P ∉ S, c P = 0) ∧ (∀ P f, OrdGE P (D f) (P.ord f-1-c P)) ∧
      (∀ P : Place k F, ∀ f ∈ P.integers, OrdGE P (D f) (-c P)) ∧
      ∀ P ∉ S, ∀ f : F, P.ord f ≠ 0 → D f ≠ 0 ∧ P.ord (D f) = P.ord f-1 := by
  classical
  obtain ⟨c, hc, hfin, hbound⟩ := exists_local_bound hF D
  let S := (hfin.union (Place.finite_setOf_ord_neg hF t)).toFinset
  have ho (P : Place k F) (hP : P ∉ S) : c P = 0 ∧ 0 ≤ P.ord t := by
    simpa [S, Function.support] using hP
  refine ⟨c,S,hc,fun P hp => (ho P hp).1, fun P => deriv_lower P D (hbound P),hbound,?_⟩
  intro P hp f hf
  obtain ⟨hc0,hmt⟩ := ho P hp
  have hreg (x : F) (hx : x ∈ P.integers) : D x ∈ P.integers := by
    rcases hbound P x hx with h|h
    · simp [h]
    · exact P.mem_integers_iff_ord_nonneg.mpr (by simpa [hc0] using h)
  obtain ⟨a, ha⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)) t (P.mem_integers_iff_ord_nonneg.mpr hmt)
  let π := t - algebraMap k F a
  have hdπ : D π = 1 := by simp [π,ht]
  have hπ : π ≠ 0 := fun h => by simp [h] at hdπ
  have hh := (P.valuation_lt_one_iff_ord_pos hπ).mp ha
  have hl := deriv_lower P D (hbound P) π
  rw [hdπ] at hl
  obtain h|h := hl; · exact (one_ne_zero h).elim
  rw [P.ord_one,hc0] at h
  exact deriv_exact P D (π := π) (by omega) hdπ hreg hf

end Erdos104.FF19
