import Submission.PlaceGerms
import Submission.TC.FieldTheory.FunctionField.Place.Degree
import Submission.TC.FieldTheory.FunctionField.Place.OfValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Common meromorphic parameters above a specified place

First choose a valuation ring dominating the given one in a finite extension.
Its normalized place has order a positive integral multiple of the old order.
We identify its residue field with the complex constants and then use the
digit expansion in a genuine uniformizer. In particular this applies to the
splitting field of an exceptional polynomial, even if it ramifies at the place.
-/
noncomputable section
open Filter Polynomial TauCeti
open scoped IntermediateField Topology RatFunc
namespace Erdos104.PlaceSplit

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The factor of order zero after removal of the specified power of a uniformizer. -/
lemma unit_part (v : Place k F) {π : F} (hπ : v.ord π = 1) {x : F} (hx : x ≠ 0) :
    ∃ u : v.integersˣ, x = π ^ v.ord x * ((u : v.integers) : F) := by
  have ht : π ≠ 0 := by rintro rfl; simp at hπ
  let y := π ^ (-v.ord x) * x
  have hy : y ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht) hx
  have ho : v.ord y = 0 := by
    rw [show y = _ * x from rfl, v.ord_mul (zpow_ne_zero _ ht) hx, v.ord_zpow, hπ]; ring
  let u : v.integers := ⟨y, v.mem_integers_iff_ord_nonneg.mpr ho.ge⟩
  obtain ⟨w, hw⟩ := (v.isUnit_iff_ord_eq_zero (x:=u) hy).mpr ho
  use w; rw [hw]; change x = π ^ v.ord x * (π ^ (-v.ord x) * x)
  rw [←mul_assoc, ←zpow_add₀ ht]; simp

/-- The algebraic degree-one residue extension fixes the given constants. -/
def residueEquiv [IsAlgClosed k] (hF : IsFunctionField k F) (v : Place k F) :
    v.ResidueField ≃ₐ[k] k := by
  letI := v.finiteDimensional_residueField hF
  exact (AlgEquiv.ofBijective (Algebra.ofId k v.ResidueField)
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

private lemma dvd_pow_iff (v : Place k F) (π : v.integers) (hπ : v.ord (π:F) = 1)
    (x : v.integers) (hx : (x:F) ≠ 0) (n : ℕ) :
    π^n ∣ x ↔ (n:ℤ) ≤ v.ord (x:F) := by
  have ht : (π:F) ≠ 0 := by intro h; rw [h] at hπ; simp at hπ
  constructor
  · rintro ⟨w,hw⟩
    have he : (x:F) = (π:F)^n * (w:F) := congrArg Subtype.val hw
    have hw0 : (w:F) ≠ 0 := fun h => hx (by simpa [h] using he)
    have hn := v.mem_integers_iff_ord_nonneg.mp w.prop
    rw [he, v.ord_mul (pow_ne_zero _ ht) hw0, v.ord_pow, hπ]; omega
  · intro ho
    let w := (π:F)^(-(n:ℤ))*(x:F)
    have hw : w ∈ v.integers := by
      rw [v.mem_integers_iff_ord_nonneg]; change 0 ≤ v.ord (_ * _)
      rw [v.ord_mul (zpow_ne_zero _ ht) hx, v.ord_zpow,hπ]; omega
    refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
    change (x:F) = (π:F)^n * ((π:F)^(-(n:ℤ)) * x)
    rw [← mul_assoc, ← zpow_natCast, ←zpow_add₀ ht]; simp

/-- Concrete chart in any prescribed order-one element of a normalized place. -/
def chart [IsAlgClosed k] (hF : IsFunctionField k F) (v : Place k F)
    (π : F) (hπ : v.ord π = 1) : PlaceDigits.Chart k v.integers where
  π := ⟨π, v.mem_integers_iff_ord_nonneg.mpr (by omega)⟩
  nonzero := by intro h; have : π = 0 := congrArg Subtype.val h; simp [this] at hπ
  res := (residueEquiv hF v).toAlgHom.comp (IsScalarTower.toAlgHom k v.integers v.ResidueField)
  ker_iff a := by
    change residueEquiv hF v ((IsLocalRing.residue v.integers) a) = 0 ↔ _
    rw [map_eq_zero_iff _ (residueEquiv hF v).injective]
    by_cases ha : (a:F) = 0
    · have : a = 0 := Subtype.ext ha; simp [this]
    · rw [v.residue_eq_zero_iff_ord_pos ha]
      simpa [Int.lt_iff_add_one_le] using (dvd_pow_iff v ⟨π,v.mem_integers_iff_ord_nonneg.mpr (by omega)⟩ hπ a ha 1).symm
  separated a h := by
    by_contra h0
    have ha : (a:F) ≠ 0 := fun hh => h0 (Subtype.ext hh)
    have := (dvd_pow_iff v ⟨π,v.mem_integers_iff_ord_nonneg.mpr (by omega)⟩ hπ a ha
      ((v.ord a).toNat + 1)).mp (h _)
    omega

section Over
variable {L : Type*} [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Existence of a dominating normalized place with exact ramification on all base elements.
This does not use completeness. -/
theorem above (hL : IsFunctionField k L) (v : Place k F) :
    ∃ (w : Place k L) (e : ℤ), 0 < e ∧ ∀ x : F,
      w.ord (algebraMap F L x) = e * v.ord x := by
  obtain ⟨π,hπ0,hπ⟩ := v.exists_ne_zero_ord_eq 1
  let p : v.integers := ⟨π, v.mem_integers_iff_ord_nonneg.mpr (by omega)⟩
  let f : v.integers →+* L := (algebraMap F L).comp v.integers.subtype
  obtain ⟨A,hA,hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let j := f.codRestrict A.toSubring hA
  have hp : ¬IsUnit p := fun hh => by simpa [p,hπ] using (v.isUnit_iff_ord_eq_zero hπ0).mp hh
  have hp' : ¬IsUnit (j p) := fun hh => hp (hlocal.map_nonunit p hh)
  have hp0 : f p ≠ 0 := by simpa [f,p] using (algebraMap F L).injective.ne_iff.mpr hπ0
  have hA0 : A ≠ ⊤ := by
    intro he
    have hi : (f p)⁻¹ ∈ A := he.symm ▸ ValuationSubring.mem_top _
    exact hp' (isUnit_iff_exists_inv.mpr ⟨⟨(f p)⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ hp0)⟩)
  have hc (a:k) : algebraMap k L a ∈ A := by
    have hh := hA (algebraMap k v.integers a)
    simpa only [f,RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype,
      Place.coe_algebraMap_constants, ←IsScalarTower.algebraMap_apply, ValuationSubring.mem_toSubring] using hh
  let w := Place.ofValuationSubring hL hc hA0
  have hw : w.integers = A := Place.integers_ofValuationSubring hL hc hA0
  let φ : v.integers →+* w.integers := f.codRestrict _ (fun x => (show f x ∈ w.integers by rw [hw]; exact hA x))
  have hφ0 : ∀ x : v.integers, (φ x : L) = algebraMap F L (x : F) := fun _ => rfl
  have hpw : ¬ IsUnit (φ p) := by
    rintro ⟨u,hu⟩
    have hi : (f p)⁻¹ ∈ w.integers := by
      have hc' : ((u : w.integers) : L) = f p := congrArg Subtype.val hu
      have e' : (((u⁻¹ : w.integersˣ) : w.integers) : L) = (f p)⁻¹ := by
        rw [←hc']; exact eq_inv_of_mul_eq_one_left (congrArg Subtype.val u.inv_val)
      exact e' ▸ ((u⁻¹ : w.integersˣ) : w.integers).prop
    rw [hw] at hi
    exact hp' (isUnit_iff_exists_inv.mpr ⟨⟨(f p)⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ hp0)⟩)
  have hpos : 0 < w.ord (f p) := by
    have hnn := w.mem_integers_iff_ord_nonneg.mp (φ p).prop
    exact lt_of_le_of_ne hnn (Ne.symm (mt (w.isUnit_iff_ord_eq_zero (x:=φ p) hp0).mpr hpw))
  refine ⟨w,_,hpos,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨u,hu⟩ := unit_part v hπ hx
  have hu' := u.isUnit.map φ
  have hnu : (φ (u:v.integers) : L) ≠ 0 := by
    rw [hφ0]; have h : ((u:v.integers):F) ≠ 0 := fun e => u.ne_zero (Subtype.ext e)
    simp [h]
  have hwu := (w.isUnit_iff_ord_eq_zero hnu).mp hu'
  rw [hφ0] at hwu
  conv_lhs => rw [hu, map_mul, map_zpow₀]
  change (algebraMap F L) π ≠ 0 at hp0
  rw [hφ0] at hnu
  rw [w.ord_mul (zpow_ne_zero _ hp0) hnu, w.ord_zpow, hwu, add_zero]
  change v.ord x * w.ord (f p) = _; ring

lemma finite_extension (hF : IsFunctionField k F) [FiniteDimensional F L] :
    IsFunctionField k L := by
  classical
  obtain ⟨t,ht,htf⟩ := hF
  let : FiniteDimensional k⟮t⟯ F := htf
  let j := IsScalarTower.toAlgHom k F L
  let := FiniteDimensional.trans k⟮t⟯ F L
  have e : k⟮t⟯.map j = k⟮j t⟯ := by rw [IntermediateField.adjoin_map]; simp
  let b := Module.finBasis k⟮t⟯ L
  refine ⟨j t, (transcendental_algebraMap_iff (R:=k) (algebraMap F L).injective).mpr ht, ?_⟩
  rw [←e]
  exact (b.mapCoeffs (k⟮t⟯.equivMap j) (fun c x => show j (c:F) * x = (c:F) • x from (Algebra.smul_def (c:F) x).symm)).finiteDimensional_of_finite

end Over
section Model
open PlaceDigits PlaceShift
variable {L : Type*} [Field L] [Algebra ℂ L]

/-- Functions realizing the whole field simultaneously in a complex local parameter. -/
structure Model (w : Place ℂ L) where
  rep : L → ℂ → ℂ
  hom : L →+* Germ₀
  rel : ∀ x, hom x = Germ.ofFun (rep x)
  fixed : ∀ a : ℂ, hom (algebraMap ℂ L a) = Germ.const a
  mero : ∀ x, MeromorphicAt (rep x) 0
  ord : ∀ {x}, x ≠ 0 → meromorphicOrderAt (rep x) 0 = w.ord x

/-- Every complex place has an injective meromorphic model sending a chosen uniformizer to
`id`, with its genuine normalized order at *all* nonzero elements. -/
def realize (hL : IsFunctionField ℂ L) (w : Place ℂ L) (τ : L) (hτ : w.ord τ=1) :
    Model w := by
  let s := chart hL w τ hτ
  let hfin : FiniteDimensional ℂ⟮algebraMap w.integers L s.π⟯ L :=
    hL.finiteDimensional_adjoin (s.transcendental_pi (L:=L))
  let : Algebra.IsAlgebraic ℂ⟮algebraMap w.integers L s.π⟯ L := Algebra.IsAlgebraic.of_finite _ _
  refine ⟨s.complexRep, s.placeGerm, s.placeGerm_apply, s.placeGerm_const,
    fun x => meromorphicAt_specialize _ <| s.toLaurent_isAlgebraic x (Algebra.IsAlgebraic.isAlgebraic x), ?_⟩
  intro x hx
  obtain ⟨u, hu⟩ := unit_part w hτ hx
  exact (s.at_place x hx (Algebra.IsAlgebraic.isAlgebraic x) u (w.ord x) hu).2.1

lemma realize_param (hL : IsFunctionField ℂ L) (w : Place ℂ L) (τ : L) (hτ : w.ord τ=1) :
    (realize hL w τ hτ).hom τ = Germ.ofFun id := by
  let s := chart hL w τ hτ
  let hfin : FiniteDimensional ℂ⟮algebraMap w.integers L s.π⟯ L :=
    hL.finiteDimensional_adjoin (s.transcendental_pi (L:=L))
  let : Algebra.IsAlgebraic ℂ⟮algebraMap w.integers L s.π⟯ L := Algebra.IsAlgebraic.of_finite _ _
  exact s.placeGerm_uniformizer (L:=L)

/-- Complex ordinary limit at an unscaled residue, including exact constant elements. -/
lemma Model.limit_residue {w : Place ℂ L} (m : Model w) (x : L) (c : ℂ)
    (hx : x = algebraMap ℂ L c ∨ 0 < w.ord (x-algebraMap ℂ L c)) :
    Tendsto (m.rep x) (𝓝[≠] (0:ℂ)) (𝓝 c) := by
  rcases hx with rfl | ho
  · exact tendsto_const_nhds.congr' <| Germ.coe_eq.mp <| (m.fixed c).symm.trans (m.rel _)
  have hn : x - algebraMap ℂ L c ≠ 0 := fun h => by simp [h] at ho
  have hpos : 0 < meromorphicOrderAt (m.rep (x - algebraMap ℂ L c)) 0 := by rw [m.ord hn]; exact_mod_cast ho
  have h := tendsto_zero_of_meromorphicOrderAt_pos hpos
  have he : (Germ.ofFun (m.rep (x-algebraMap ℂ L c) + fun _ => c) : Germ₀) = Germ.ofFun (m.rep x) := by
    change Germ.ofFun (m.rep (x-algebraMap ℂ L c)) + Germ.const c = _
    rw [←m.rel, ←m.fixed, ←map_add, sub_add_cancel, m.rel]
  simpa using (h.add (tendsto_const_nhds (x:=c))).congr' (Germ.coe_eq.mp he)

end Model

/-- A simultaneous place for an entire splitting field, with exact base ramification. -/
theorem splitting_place {K : Type*} [Field K] [Algebra ℂ K] (hK : IsFunctionField ℂ K)
    (v : Place ℂ K) (P : K[X]) :
    ∃ (w : Place ℂ P.SplittingField) (e : ℤ) (τ : P.SplittingField) (m : Model w),
      0 < e ∧ (∀ x : K, w.ord (algebraMap K P.SplittingField x) = e * v.ord x) ∧
      w.ord τ = 1 ∧ m.hom τ = Germ.ofFun id := by
  let hL : IsFunctionField ℂ P.SplittingField := finite_extension hK
  obtain ⟨w,e,he,hw⟩ := above hL v
  obtain ⟨τ,_,hτ⟩ := w.exists_ne_zero_ord_eq 1
  exact ⟨w,e,τ,realize hL w τ hτ,he,hw,hτ,realize_param hL w τ hτ⟩

end Erdos104.PlaceSplit
