import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Geometry-free incidence core

A finite union of rational charts with fewer parameters than output coordinates
satisfies a nonzero polynomial relation, uniformly at all specializations
where a chart is defined. This file uses transcendence degree for that step.
-/

namespace Erdos571Rooted

open MvPolynomial Cardinal

noncomputable section

universe u v w z

variable {𝕜 : Type u} [Field 𝕜] {ι : Type v} [Fintype ι]

/-- A rational-function field in `n` indeterminates cannot contain more than `n`
algebraically independent elements over the ground field. -/
theorem exists_rational_relation {n : ℕ} (h : n < Fintype.card ι)
    (f : ι → FractionRing (MvPolynomial (Fin n) 𝕜)) :
    ∃ P : MvPolynomial ι 𝕜, P ≠ 0 ∧ aeval f P = 0 := by
  classical
  by_contra! hn
  have hAI : AlgebraicIndependent 𝕜 f :=
    algebraicIndependent_iff.2 (fun P hz ↦ not_not.mp (fun hp ↦ hn P hp hz))
  let A := MvPolynomial (Fin n) 𝕜
  let F := FractionRing A
  have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  have htr : Algebra.trdeg 𝕜 F = (n : Cardinal) := by
    have ht := trdeg_add_eq (A := F) 𝕜 A
    rw [trdeg_eq_zero (R := A) (A := F), add_zero] at ht
    rw [← ht]
    simp [A]
  have hle := hAI.lift_cardinalMk_le_trdeg
  change lift (#ι) ≤ lift (Algebra.trdeg 𝕜 F) at hle
  rw [htr, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast] at hle
  exact (not_le_of_gt h) (by exact_mod_cast hle)

/-- The relation remains an identity in the chart ring (where only the
specified denominator, not every nonzero polynomial, is inverted). -/
theorem exists_localized_relation {n : ℕ} (h : n < Fintype.card ι)
    (Q : MvPolynomial (Fin n) 𝕜) (hQ : Q ≠ 0) (x : ι → Localization.Away Q) :
    ∃ P : MvPolynomial ι 𝕜, P ≠ 0 ∧ aeval x P = 0 := by
  let A := MvPolynomial (Fin n) 𝕜
  let F := FractionRing A
  let f : A →ₐ[𝕜] F := IsScalarTower.toAlgHom 𝕜 A F
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hunit : IsUnit (f Q) := isUnit_iff_ne_zero.mpr (fun hz ↦ hQ (hf (hz.trans (map_zero f).symm)))
  let g : Localization.Away Q →ₐ[𝕜] F := IsLocalization.Away.liftAlgHom Q hunit
  have hg : Function.Injective g := by
    change Function.Injective (IsLocalization.Away.lift Q hunit : Localization.Away Q →+* F)
    unfold IsLocalization.Away.lift
    rw [IsLocalization.lift_injective_iff]
    intro a b
    constructor
    · intro eq
      simpa [g] using congrArg g eq
    · intro eq
      exact congrArg _ (hf eq)
  obtain ⟨P, hp, hz⟩ := exists_rational_relation h (g ∘ x)
  refine ⟨P, hp, hg ?_⟩
  rw [map_zero, comp_aeval_apply]
  exact hz

/-- Abstract rational chart for output coordinates indexed by `ι`. -/
structure RationalChart (𝕜 : Type u) [Field 𝕜] (ι : Type v) [Fintype ι] where
  params : ℕ
  fewer : params < Fintype.card ι
  denom : MvPolynomial (Fin params) 𝕜
  denom_ne_zero : denom ≠ 0
  coords : ι → Localization.Away denom

variable {K : Type w} [Field K] [Algebra 𝕜 K]

/-- Evaluation of chart expressions, defined when the denominator stays nonzero. -/
def RationalChart.specialize (U : RationalChart 𝕜 ι) (z : Fin U.params → K)
    (hz : aeval z U.denom ≠ 0) : Localization.Away U.denom →ₐ[𝕜] K :=
  IsLocalization.Away.liftAlgHom U.denom (f := aeval z) (isUnit_iff_ne_zero.mpr hz)

/-- A tuple is represented by a specialization of the chart. -/
def RationalChart.Realizes (U : RationalChart 𝕜 ι) (x : ι → K) : Prop :=
  ∃ z : Fin U.params → K, ∃ hz : aeval z U.denom ≠ 0,
    x = fun i ↦ U.specialize z hz (U.coords i)

/-- Relations multiply to give one equation on a finite union of charts. -/
theorem exists_union_chart_relation {κ : Type*} [Fintype κ] (U : κ → RationalChart 𝕜 ι) :
    ∃ P : MvPolynomial ι 𝕜, P ≠ 0 ∧
      ∀ (K : Type w) [Field K] [Algebra 𝕜 K] (x : ι → K),
        (∃ i, (U i).Realizes x) → aeval x P = 0 := by
  classical
  choose P hp hz using fun i ↦ exists_localized_relation (U i).fewer
    (U i).denom (U i).denom_ne_zero (U i).coords
  refine ⟨∏ i, P i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hp i), ?_⟩
  rintro K _ _ x ⟨i, z, hq, rfl⟩
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [← comp_aeval_apply, hz i, map_zero]

section Guard

/-- Regard the variables of the right summand as coefficient parameters. -/
def specializeCoeffs {j : ℕ} (c : ι → K) (P : MvPolynomial (Fin j ⊕ ι) 𝕜) :
    MvPolynomial (Fin j) K :=
  MvPolynomial.map (aeval (R := 𝕜) c).toRingHom (sumAlgEquiv 𝕜 (Fin j) ι P)

omit [Fintype ι] in
@[simp]
theorem eval_specializeCoeffs {j : ℕ} (c : ι → K) (t : Fin j → K)
    (P : MvPolynomial (Fin j ⊕ ι) 𝕜) :
    eval t (specializeCoeffs c P) = aeval (Sum.elim t c) P := by
  let e := sumAlgEquiv 𝕜 (Fin j) ι
  let f := MvPolynomial.map (σ := Fin j) (aeval (R := 𝕜) c).toRingHom
  have he : ((eval t).comp f).comp e.toRingHom = (aeval (R := 𝕜) (Sum.elim t c)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e, f, sumAlgEquiv_C_inl]
    · intro i
      cases i <;> simp [e, f, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact DFunLike.congr_fun he P

omit [Fintype ι] in
/-- One nonzero coefficient acts as a guard against specialization to the zero
polynomial; the degree bound does not depend on the extension or point. -/
theorem exists_specialization_guard {j : ℕ} {P : MvPolynomial (Fin j ⊕ ι) 𝕜} (hp : P ≠ 0) :
    ∃ H : MvPolynomial ι 𝕜, H ≠ 0 ∧ ∃ B : ℕ,
      ∀ (K : Type w) [Field K] [Algebra 𝕜 K] (c : ι → K), aeval c H ≠ 0 →
        specializeCoeffs c P ≠ 0 ∧ (specializeCoeffs c P).totalDegree ≤ B := by
  classical
  let Q := sumAlgEquiv 𝕜 (Fin j) ι P
  have hQ : Q ≠ 0 := by simpa [Q] using hp
  have hcoeff : ∃ m, coeff m Q ≠ 0 := by
    by_contra! h
    apply hQ
    ext m
    simp [h m]
  obtain ⟨m, hm⟩ := hcoeff
  refine ⟨coeff m Q, hm, Q.totalDegree, ?_⟩
  intro K _ _ c hc
  change MvPolynomial.map (aeval (R := 𝕜) c).toRingHom Q ≠ 0 ∧
    (MvPolynomial.map (aeval (R := 𝕜) c).toRingHom Q).totalDegree ≤ Q.totalDegree
  constructor
  · intro hz
    apply hc
    have hmzero := congrArg (coeff m) hz
    rw [coeff_map, coeff_zero] at hmzero
    exact hmzero
  · exact Finset.sup_le fun s hs ↦ le_totalDegree (support_map_subset _ _ hs)

/-- If a nonzero polynomial vanishes on an entire finite Cartesian grid with
one set of values in each variable, that set has size at most its total degree. -/
theorem card_le_totalDegree_of_vanishes_on_grid {j : ℕ} {P : MvPolynomial (Fin j) K}
    (hp : P ≠ 0) (S : Finset K) (hz : ∀ t : Fin j → K, (∀ i, t i ∈ S) → eval t P = 0) :
    S.card ≤ P.totalDegree := by
  classical
  by_cases hS : S.card = 0
  · simp [hS]
  have hpos : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hS
  have eq : ((Fintype.piFinset fun _ : Fin j ↦ S).filter (fun t ↦ eval t P = 0)) =
      Fintype.piFinset fun _ : Fin j ↦ S := by
    apply Finset.filter_true_of_mem
    intro t ht
    exact hz t (Fintype.mem_piFinset.1 ht)
  have hb := schwartz_zippel_totalDegree hp S
  rw [eq, Fintype.card_piFinset_const, Nat.cast_pow, div_self (pow_ne_zero _ hpos.ne')] at hb
  have hb' := (le_div_iff₀ hpos).1 hb
  simpa only [one_mul, Nat.cast_le] using hb'

/-- The chart cover gives a uniform bound on the size of a coordinate image of
any fiber for which all `j`-tuples are realized by the cover. -/
theorem exists_chart_grid_guard {j : ℕ} {κ : Type*} [Fintype κ]
    (U : κ → RationalChart 𝕜 (Fin j ⊕ ι)) :
    ∃ H : MvPolynomial ι 𝕜, H ≠ 0 ∧ ∃ B : ℕ,
      ∀ (K : Type w) [Field K] [Algebra 𝕜 K] (c : ι → K), aeval c H ≠ 0 →
        ∀ S : Finset K, (∀ t : Fin j → K, (∀ i, t i ∈ S) →
          ∃ i, (U i).Realizes (Sum.elim t c)) → S.card ≤ B := by
  obtain ⟨P, hp, hz⟩ := exists_union_chart_relation U
  obtain ⟨H, hH, B, hguard⟩ := exists_specialization_guard hp
  refine ⟨H, hH, B, ?_⟩
  intro K _ _ c hc S hS
  obtain ⟨hP, hB⟩ := hguard K c hc
  refine (card_le_totalDegree_of_vanishes_on_grid hP S ?_).trans hB
  intro t ht
  rw [eval_specializeCoeffs]
  exact hz K _ (hS t ht)

omit [Field K] [Algebra 𝕜 K] in
/-- A finite family of tuples injects into the product of its coordinate images. -/
lemma card_le_pow_of_coordinate_bounds {E η : Type*} [Fintype E] [Fintype η] [DecidableEq K]
    (v : E → η → K) (hv : Function.Injective v) {B : ℕ}
    (hB : ∀ l, (Finset.univ.image (fun e ↦ v e l)).card ≤ B) :
    Fintype.card E ≤ B ^ Fintype.card η := by
  classical
  let S (l : η) := Finset.univ.image (fun e ↦ v e l)
  let f (e : E) (l : η) : S l := ⟨v e l, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩
  have hf : Function.Injective f := fun e e' h ↦
    hv (funext (fun l ↦ congrArg Subtype.val (congrFun h l)))
  calc
    Fintype.card E ≤ Fintype.card ((l : η) → S l) := Fintype.card_le_of_injective f hf
    _ = ∏ l, (S l).card := by simp
    _ ≤ ∏ _l : η, B := Finset.prod_le_prod' (fun l _ ↦ hB l)
    _ = B ^ Fintype.card η := by simp

/-- Different chart families may be used for different tracked coordinates.
The resulting bound is independent of the roots or other fixed fiber data. -/
theorem exists_fiber_chart_guard {j : ℕ} {η : Type*} [Fintype η]
    {κ : η → Type*} [∀ l, Fintype (κ l)]
    (U : ∀ l, κ l → RationalChart 𝕜 (Fin j ⊕ ι)) :
    ∃ H : MvPolynomial ι 𝕜, H ≠ 0 ∧ ∃ B : ℕ,
      ∀ (K : Type w) [Field K] [Algebra 𝕜 K] (c : ι → K), aeval c H ≠ 0 →
        ∀ (E : Type z) [Fintype E] (v : E → η → K), Function.Injective v →
          (∀ l (f : Fin j → E), ∃ i, (U l i).Realizes (Sum.elim (fun k ↦ v (f k) l) c)) →
          Fintype.card E ≤ B ^ Fintype.card η := by
  classical
  choose H hH B hB using (fun l ↦ exists_chart_grid_guard (U l))
  refine ⟨∏ l, H l, Finset.prod_ne_zero_iff.2 (fun l _ ↦ hH l), 1 + ∑ l, B l, ?_⟩
  intro K _ _ c hc E _ v hv hcover
  apply card_le_pow_of_coordinate_bounds v hv
  intro l
  have hc' : aeval c (H l) ≠ 0 := by
    intro hz
    apply hc
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) hz
  have hle := hB l K c hc' (Finset.univ.image (fun e ↦ v e l))
  refine (hle ?_).trans ((Finset.single_le_sum (f := B) (fun i _ ↦ Nat.zero_le (B i))
    (Finset.mem_univ l)).trans (Nat.le_add_left _ _))
  intro t ht
  have hs (i : Fin j) : ∃ e, v e l = t i := by
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 (ht i)
    exact ⟨e, he⟩
  choose f hf using hs
  rw [← funext hf]
  exact hcover l f

end Guard

end

end Erdos571Rooted
