import Submission.PlaceRadius

/-! # Realizing algebraic formal Laurent series by meromorphic functions near zero -/

noncomputable section
open Polynomial Filter
open scoped LaurentSeries RatFunc PowerSeries NNReal ENNReal Topology

namespace Erdos104.PlaceShift

/-- The derivative need not be part of the hypotheses in characteristic zero: the nonzero
relation of least second degree cannot have its derivative vanish at the chosen branch. -/
theorem exists_separable_branch {K : Type*} [Field K] [CharZero K] (y : K⟦X⟧)
    (hy : IsAlgebraic K[X] y) :
    ∃ P : K[X][X], atBranch P y = 0 ∧ atBranch P.derivative y ≠ 0 := by
  classical
  obtain ⟨q,hq,hqy⟩ := hy
  have H : ∃ j : ℕ, ∃ p : K[X][X], p ≠ 0 ∧ atBranch p y = 0 ∧ p.natDegree = j :=
    ⟨q.natDegree, q, hq, hqy, rfl⟩
  obtain ⟨p,hp,hpy,hpj⟩ := Nat.find_spec H
  have hpd : p.natDegree ≠ 0 := by
    intro h; have ec := eq_C_of_natDegree_eq_zero h
    have hc : p.coeff 0 = 0 := by
      have e := ec ▸ hpy
      simpa [atBranch] using e
    exact hp (by simpa [hc] using ec)
  exact ⟨p,hpy, fun he => (natDegree_derivative_lt hpd).not_ge (hpj ▸ Nat.find_min' H
    ⟨p.derivative, derivative_eq_zero.not.mpr hpd, he, rfl⟩)⟩

lemma algebraic_analytic {y : ℂ⟦X⟧} (hy : IsAlgebraic ℂ[X] y) :
    HasFPowerSeriesAt (circleSeries y).sum (circleSeries y) 0 := by
  obtain ⟨p,hp,hs⟩ := exists_separable_branch y hy; exact separable_analytic p y hp hs

lemma algebraic_summable {y : ℂ⟦X⟧} (hy : IsAlgebraic ℂ[X] y) :
    ∃ r : ℝ≥0, 0 < r ∧ Summable (fun i => ‖PowerSeries.coeff i y‖ * (r:ℝ)^i) := by
  obtain ⟨p,hp,hs⟩ := exists_separable_branch y hy; exact separable_summable p y hp hs

lemma algebraic_part (x : ℂ⸨X⸩) (hx : IsAlgebraic (RatFunc ℂ) x) :
    IsAlgebraic ℂ[X] x.powerSeriesPart := by
  let : IsScalarTower ℂ[X] ℂ⟦X⟧ ℂ⸨X⸩ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (isAlgebraic_algebraMap_iff (R := ℂ[X]) (S := ℂ⟦X⟧) (A := ℂ⸨X⸩)
    HahnSeries.ofPowerSeries_injective).mp
  apply (IsFractionRing.isAlgebraic_iff ℂ[X] (RatFunc ℂ) ℂ⸨X⸩).mpr
  rw [LaurentSeries.coe_algebraMap, LaurentSeries.ofPowerSeries_powerSeriesPart]
  apply IsAlgebraic.mul _ hx
  rw [RatFunc.single_zpow, ← RatFunc.coe_X, ← map_zpow₀]; apply isAlgebraic_algebraMap

/-- Ordinary complex representative of an algebraic Laurent series. -/
def specialize (x : ℂ⸨X⸩) (z : ℂ) := z ^ x.order * (circleSeries x.powerSeriesPart).sum z

lemma sum_at_zero (y : ℂ⟦X⟧) : (circleSeries y).sum 0 = PowerSeries.coeff 0 y := by
  change FormalMultilinearSeries.ofScalarsSum _ _ = _; simp

/-- The normalized representative extends analytically and has the prescribed leading digit. -/
theorem specialize_normalized (x : ℂ⸨X⸩) (hx : IsAlgebraic (RatFunc ℂ) x) :
    AnalyticAt ℂ (circleSeries x.powerSeriesPart).sum 0 ∧
    (circleSeries x.powerSeriesPart).sum 0 = x.leadingCoeff :=
  ⟨(algebraic_analytic (algebraic_part x hx)).analyticAt, by
    rw [sum_at_zero, LaurentSeries.powerSeriesPart_coeff]; simp [HahnSeries.leadingCoeff_eq]⟩

lemma meromorphicAt_specialize (x : ℂ⸨X⸩) (hx : IsAlgebraic (RatFunc ℂ) x) :
    MeromorphicAt (specialize x) 0 :=
  (analyticAt_id.meromorphicAt.zpow _).mul (specialize_normalized x hx).1.meromorphicAt

/-- The valuation and the first nonzero residue of the formal branch are preserved. -/
theorem specialize_order_coeff (x : ℂ⸨X⸩) (hx : IsAlgebraic (RatFunc ℂ) x) (hn : x ≠ 0) :
    meromorphicOrderAt (specialize x) 0 = x.order ∧
      meromorphicTrailingCoeffAt (specialize x) 0 = x.leadingCoeff := by
  let g := (circleSeries x.powerSeriesPart).sum
  obtain ⟨ha,he⟩ := specialize_normalized x hx
  have hn' : g 0 ≠ 0 := by rw [show g 0=x.leadingCoeff from he]; exact HahnSeries.leadingCoeff_ne_zero.mpr hn
  have h : specialize x =ᶠ[𝓝[≠] (0:ℂ)] fun z => (z-0)^x.order • g z := by
    filter_upwards with z; simp [specialize, g]
  exact ⟨(meromorphicOrderAt_eq_int_iff (meromorphicAt_specialize x hx)).mpr ⟨g,ha,hn',h⟩,
    (ha.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hn' h).trans he⟩

lemma specialize_limit (x : ℂ⸨X⸩) (hx : IsAlgebraic (RatFunc ℂ) x) :
    Tendsto (fun z : ℂ => specialize x z / z^x.order) (𝓝[≠] 0) (𝓝 x.leadingCoeff) := by
  obtain ⟨ha,he⟩ := specialize_normalized x hx
  rw [←he]; apply (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  unfold specialize; field_simp

end Erdos104.PlaceShift
