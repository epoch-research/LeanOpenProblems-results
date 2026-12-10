import Submission.FunctionHeight

/-!
# A geometric valuation above a function-field place

We need an algebraically closed field for the polar-circle chart but integer multiplicities
on the original curve for the global height argument. Prolonging the valuation to an
algebraic overfield preserves all comparisons among the old spokes. Its residue field is
still the algebraically closed field of constants, though its value group need not be cyclic.
-/
noncomputable section
namespace Erdos104.PlaceOver
open TauCeti IsLocalRing Polynomial
open scoped Polynomial
variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k F]

/-- A local prolongation to any field receiving the functions, without choosing a common
value group. -/
structure Lift (v : Place k F) (φ : F →+* L) where
  O : ValuationSubring L
  integral : ∀ x : v.integers, φ (x:F) ∈ O.toSubring
  localHom : IsLocalHom ((φ.comp (algebraMap v.integers F)).codRestrict O.toSubring integral)

/-- Every field over the curve admits such a prolongation (no finite extension required). -/
def extend (v : Place k F) (φ : F →+* L) : Lift v φ :=
  let h := IsLocalRing.exists_factor_valuationRing (φ.comp (algebraMap v.integers F))
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec⟩

namespace Lift
variable {v : Place k F} {φ : F →+* L} (w : Lift v φ)

/-- Inclusion on the old valuation ring. -/
abbrev hom : v.integers →+* w.O := (φ.comp (algebraMap v.integers F)).codRestrict w.O.toSubring w.integral

instance : IsLocalHom w.hom := w.localHom

@[simp] theorem coe_hom (x : v.integers) : (w.hom x : L) = φ (x:F) := rfl

/-- The prolonged valuation ring restricts exactly to the old one. -/
theorem integral_iff (x : F) : φ x ∈ w.O ↔ x ∈ v.integers := by
  constructor
  · intro hx; by_contra hn
    have hx0 : x ≠ 0 := fun h => hn (h ▸ v.integers.zero_mem)
    let z : v.integers := ⟨x⁻¹,(v.integers.mem_or_inv_mem x).resolve_left hn⟩
    have hu : IsUnit (w.hom z) := IsUnit.of_mul_eq_one (⟨φ x,hx⟩ : w.O) (by
      apply Subtype.ext; change φ (x⁻¹)*φ x = 1; simpa only [←map_mul, inv_mul_cancel₀ hx0,map_one])
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map w.hom z hu)
    have he : x⁻¹*(u:F) = 1 := congrArg Subtype.val hu
    have hxu : (u:F) = x := by simpa [←mul_assoc,hx0] using congrArg (fun t => x*t) he
    exact hn (hxu ▸ u.property)
  · exact fun hx => w.integral ⟨x,hx⟩

/-- All value comparisons, not just the unary comparison with `1`, transfer. -/
theorem comparison : v.valuation.IsEquiv (w.O.valuation.comap φ) := by
  apply Valuation.isEquiv_of_val_le_one
  intro x
  rw [Valuation.comap_apply, w.O.valuation_le_one_iff, w.integral_iff, Place.mem_integers_iff]

theorem ord_ne_iff {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.ord x ≠ v.ord y ↔ w.O.valuation (φ x) ≠ w.O.valuation (φ y) := by
  apply not_congr
  have he := w.comparison.eq_iff (r:=x) (s:=y)
  rwa [v.valuation_eq_exp_neg_ord hx,v.valuation_eq_exp_neg_ord hy, WithZero.exp_inj, neg_inj] at he

/-- Normalize an algebraic relation at the old place. One coefficient is literally `1`
(rather than just a unit), so its image will remain nonzero at the prolonged residue. -/
private lemma integral_relation (x : w.O) (p : F[X]) (hp : p ≠ 0) (hx : p.eval₂ φ (x:L)=0) :
    ∃ q : v.integers[X], (∃ n, q.coeff n=1) ∧ q.eval₂ w.hom x = 0 := by
  classical
  obtain ⟨n,hn,hmax⟩ := p.support.exists_max_image (fun i => v.valuation (p.coeff i)) (support_nonempty.mpr hp)
  let c := p.coeff n
  have hc : c ≠ 0 := mem_support_iff.mp hn
  let r := p * C (c⁻¹)
  have hr (i : ℕ) : r.coeff i ∈ v.integers := by
    change (p * C c⁻¹).coeff i ∈ _
    rw [coeff_mul_C, ←div_eq_mul_inv, Place.mem_integers_iff,v.valuation.map_div,div_le_one₀]
    · by_cases hi : i ∈ p.support
      · exact hmax _ hi
      · simp [(notMem_support_iff.mp hi)]
    · exact pos_iff_ne_zero.mpr (v.valuation.ne_zero_iff.mpr hc)
  let a := algebraMap v.integers F
  obtain ⟨q,hq⟩ := r.mem_lifts.mp ((r.lifts_iff_coeff_lifts (f:=a)).mpr (fun i => ⟨⟨_,hr i⟩,rfl⟩))
  have hq₁ : q.coeff n = 1 := by
    apply Subtype.ext
    have he := congrArg (fun p' : F[X] => p'.coeff n) hq
    simpa [a,r,c,coeff_mul_C,hc] using he
  refine ⟨q,⟨n,hq₁⟩,?_⟩
  apply Subtype.ext
  have he : (q.map a).eval₂ φ (x:L) = 0 := by rw [hq, show r=p*C c⁻¹ from rfl,eval₂_mul,hx,zero_mul]
  rw [eval₂_map] at he
  have H := q.hom_eval₂ w.hom (algebraMap w.O L) x
  exact H.trans he

/-- An algebraic field extension induces an algebraic residue field extension at any such
prolongation. This statement does not require the extended valuation to have rank one. -/
theorem residual_integral (hL : ∀ y : L, ∃ p : F[X], p ≠ 0 ∧ p.eval₂ φ y=0) :
    letI := (ResidueField.map w.hom).toAlgebra
    Algebra.IsIntegral v.ResidueField (ResidueField w.O) := by
  letI := (ResidueField.map w.hom).toAlgebra
  constructor; intro z
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨p,hp,hx⟩ := hL (x:L)
  obtain ⟨q,⟨n,hn⟩,hroot⟩ := w.integral_relation x p hp hx
  apply IsAlgebraic.isIntegral
  refine ⟨q.map (IsLocalRing.residue _),?_,?_⟩
  · intro h
    have hh := congrArg (fun p' : v.ResidueField[X] => p'.coeff n) h
    simpa only [coeff_map,hn,map_one,coeff_zero,one_ne_zero] using hh
  · rw [aeval_def, eval₂_map]
    change q.eval₂ ((ResidueField.map w.hom).comp (IsLocalRing.residue _)) ((IsLocalRing.residue w.O) x) = 0
    rw [ResidueField.map_comp_residue, ←hom_eval₂, hroot, map_zero]

/-- The extended residue field is canonically the old constant field. In particular all
normalized residue point and slope data may be treated as ordinary complex numbers at once. -/
def residueEquiv [IsAlgClosed k] (hF : IsFunctionField k F)
    (hL : ∀ y : L, ∃ p : F[X], p ≠ 0 ∧ p.eval₂ φ y=0) : k ≃+* ResidueField w.O :=
  let h₁ := v.degree_eq_one_iff_algebraMap_surjective.mp (v.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
  let e := RingEquiv.ofBijective (algebraMap k v.ResidueField) ⟨(algebraMap k v.ResidueField).injective,h₁⟩
  letI : IsAlgClosed v.ResidueField := ⟨fun p => by
    obtain ⟨q,rfl⟩ := Polynomial.map_surjective _ h₁ p
    exact (IsAlgClosed.splits q).map _⟩
  letI := (ResidueField.map w.hom).toAlgebra
  letI : Algebra.IsIntegral v.ResidueField (ResidueField w.O) := w.residual_integral hL
  e.trans (RingEquiv.ofBijective (ResidueField.map w.hom) (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=v.ResidueField) (K:=ResidueField w.O)))

end Lift
/-- The ambient valuation used for geometric sorting and polar charts at an actual place. -/
def geometric (v : Place k F) := extend v (algebraMap F (AlgebraicClosure F))

/-- Residues in the actual valuation-ring type used by Mathlib geometric charts are exactly
the constants, including after algebraic closure of the function field. -/
def geometricResidue [IsAlgClosed k] (hF : IsFunctionField k F) (v : Place k F) :
    ResidueField (geometric v).O.valuation.valuationSubring ≃+* k := by
  rw [ValuationSubring.valuationSubring_valuation]
  exact ((geometric v).residueEquiv hF fun y => Algebra.IsAlgebraic.isAlgebraic (R:=F) y).symm

end Erdos104.PlaceOver
