import Submission.PlaceDigits
import Submission.PlaceSpecialize

/-! # Ordinary complex specialization in an arbitrary split uniformizer -/

noncomputable section
open Polynomial HahnSeries Filter
open scoped PowerSeries LaurentSeries RatFunc IntermediateField Topology

namespace Erdos104.PlaceDigits.Chart

variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R] (s : Chart K R)
variable {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]

/-- The integral element `u` used in a uniformizer factorization has order zero and its
leading coefficient is its original residue. -/
lemma unit_digits (u : R) (hu : s.res u ≠ 0) :
    (s.toLaurent L (algebraMap R L u)).order = 0 ∧
    (s.toLaurent L (algebraMap R L u)).leadingCoeff = s.res u := by
  rw [s.toLaurent_map]
  let a := HahnSeries.ofPowerSeries ℤ K (s.toSeries u)
  have e : a.coeff 0 = s.res u := by
    change (HahnSeries.ofPowerSeries ℤ K (s.expansion u)).coeff (↑(0:ℕ)) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, s.expansion_coeff_zero]
  have hn : a.coeff 0 ≠ 0 := e ▸ hu
  have ha : a ≠ 0 := fun h => hn (by rw [h]; rfl)
  have ho : a.order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn)
    ((HahnSeries.le_order_iff_forall ha).mpr fun i hi => by simp [a, PowerSeries.coeff_coe, hi])
  exact ⟨ho, by change a.leadingCoeff = _; rw [HahnSeries.leadingCoeff_eq, ho, e]⟩

/-- Exact preservation of orders and leading residues for arbitrary Laurent factorizations. -/
theorem factor_digits (x : L) (u : Rˣ) (m : ℤ)
    (he : x = (algebraMap R L s.π)^m * algebraMap R L u) :
    (s.toLaurent L x).order = m ∧ (s.toLaurent L x).leadingCoeff = s.res u := by
  have hn : s.res (u:R) ≠ 0 := (u.isUnit.map s.res).ne_zero
  obtain ⟨hu,hv⟩ := s.unit_digits (L:=L) u hn
  have hz : s.toLaurent L (algebraMap R L u) ≠ 0 := fun h => hn <| by rw [←hv, h]; simp
  rw [he, map_mul, map_zpow₀, s.toLaurent_pi, ←RatFunc.single_zpow]
  rw [HahnSeries.order_mul (by simp) hz, HahnSeries.order_single (one_ne_zero : (1:K) ≠ 0), hu, add_zero,
    HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_of_single, one_mul, hv]; simp

variable [Algebra K L] [IsScalarTower K R L]

lemma toLaurent_eval_pi (p : K[X]) :
    s.toLaurent L ((aeval (algebraMap R L s.π)) p) = algebraMap K[X] K⸨X⸩ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [aeval_def, eval₂_monomial, map_mul, map_pow, s.toLaurent_const, s.toLaurent_pi,
      Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_monomial]
    simp [PowerSeries.monomial_eq_C_mul_X_pow, HahnSeries.ofPowerSeries_C]

/-- A uniformizer of the given split chart is transcendental over its residue coefficient field. -/
lemma transcendental_pi : Transcendental K (algebraMap R L s.π) := by
  rw [transcendental_iff]; intro p hp
  have e := s.toLaurent_eval_pi (L:=L) p
  rw [hp,map_zero] at e
  exact (map_eq_zero_iff _ (Polynomial.algebraMap_hahnSeries_injective (R:=K) ℤ)).mp e.symm

/-- A function algebraic over the field of the uniformizer maps to a Laurent series algebraic
over the ordinary rational field. -/
theorem toLaurent_isAlgebraic (x : L) (h : IsAlgebraic K⟮algebraMap R L s.π⟯ x) :
    IsAlgebraic (RatFunc K) (s.toLaurent L x) := by
  let t := algebraMap R L s.π
  let e := RatFunc.algEquivOfTranscendental t (s.transcendental_pi (L:=L))
  apply (isAlgebraic_ringHom_iff_of_comp_eq e.symm (s.toLaurent L) (s.toLaurent L).injective ?_).mpr h
  ext1 a
  obtain ⟨v,rfl⟩ := e.surjective a
  change algebraMap (RatFunc K) K⸨X⸩ (e.symm (e v)) = s.toLaurent L (e v : L)
  rw [e.symm_apply_apply, show (e v : L) = (aeval t v.num)/(aeval t v.denom) from
    RatFunc.algEquivOfTranscendental_apply .., map_div₀, s.toLaurent_eval_pi, s.toLaurent_eval_pi]
  conv_lhs => rw [←RatFunc.num_div_denom v, map_div₀]
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩,
      ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩]

/-- The place representative of a field element over a complex split DVR. -/
def complexRep {R L : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] (s : Chart ℂ R)
    [Field L] [Algebra R L] [IsFractionRing R L] (x : L) := PlaceShift.specialize (s.toLaurent L x)

/-- An algebraic function-field branch with exact prescribed integer order and residue is
meromorphic at the ordinary origin with exactly the same valuation invariants. -/
theorem at_place {R L : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] (s : Chart ℂ R)
    [Field L] [Algebra R L] [IsFractionRing R L] [Algebra ℂ L] [IsScalarTower ℂ R L]
    (x : L) (hx : x ≠ 0) (ha : IsAlgebraic ℂ⟮algebraMap R L s.π⟯ x)
    (u : Rˣ) (m : ℤ) (he : x = (algebraMap R L s.π)^m * algebraMap R L u) :
    MeromorphicAt (s.complexRep x) 0 ∧ meromorphicOrderAt (s.complexRep x) 0 = m ∧
      meromorphicTrailingCoeffAt (s.complexRep x) 0 = s.res u ∧
      Tendsto (fun z : ℂ => s.complexRep x z / z^m) (𝓝[≠] 0) (𝓝 (s.res u)) := by
  have hA := s.toLaurent_isAlgebraic x ha
  obtain ⟨hm,hb⟩ := s.factor_digits x u m he
  have hN := (s.toLaurent L).injective.ne_iff.mpr hx
  rw [map_zero] at hN
  obtain ⟨hr,hc⟩ := PlaceShift.specialize_order_coeff _ hA hN
  exact ⟨PlaceShift.meromorphicAt_specialize _ hA, by simpa [complexRep,hm] using hr,
    hc.trans hb, by simpa [complexRep,hm,hb] using PlaceShift.specialize_limit _ hA⟩

end Erdos104.PlaceDigits.Chart
