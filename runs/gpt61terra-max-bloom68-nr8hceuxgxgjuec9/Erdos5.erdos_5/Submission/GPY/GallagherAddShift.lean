import Submission.GPY.Gallagher
import Submission.GPY.Bridge

/-!
# Averaging an additional prime shift

A `k`-subset together with a distinguished outside shift is equivalent to a
`(k+1)`-subset with one of its elements distinguished.  This exact finite
identity, combined with Gallagher's theorem, evaluates the singular-series
average required by the outside-shift term in GPY (3.6)--(3.8).
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.GallagherAddShift

open GPY.Gallagher GPY.GallagherLower GPY.SingularConvergence GPY.Bridge

/-- For a fixed added element, inserting it bijects the `k`-subsets that
omit it with the `(k+1)`-subsets that contain it. -/
theorem sum_insert_bijection {α : Type*} [DecidableEq α] (U : Finset α) (h : α)
    (hh : h ∈ U) (k : ℕ) (F : Finset α → ℝ) :
    (∑ S ∈ (U.powersetCard k).filter (fun S => h ∉ S), F (insert h S)) =
      ∑ T ∈ (U.powersetCard (k + 1)).filter (fun T => h ∈ T), F T := by
  classical
  refine Finset.sum_bij' (fun S hS => insert h S) (fun T hT => T.erase h) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hs := Finset.mem_filter.mp hS
    have hs' := Finset.mem_powersetCard.mp hs.1
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.insert_subset hh hs'.1, by rw [Finset.card_insert_of_notMem hs.2, hs'.2]⟩
    · simp
  · intro T hT
    have ht := Finset.mem_filter.mp hT
    have ht' := Finset.mem_powersetCard.mp ht.1
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      refine ⟨(Finset.erase_subset h T).trans ht'.1, ?_⟩
      rw [Finset.card_erase_of_mem ht.2, ht'.2]
      omega
    · simp
  · intro S hS
    exact Finset.erase_insert (Finset.mem_filter.mp hS).2
  · intro T hT
    exact Finset.insert_erase (Finset.mem_filter.mp hT).2
  · intro S hS
    rfl

/-- Exact distinguished-element identity for arbitrary weights on finite
subsets. -/
theorem sum_outside_insert_eq (U : Finset ℕ) (k : ℕ) (F : Finset ℕ → ℝ) :
    (∑ S ∈ U.powersetCard k, ∑ h ∈ U \ S, F (insert h S)) =
      ((k + 1 : ℕ) : ℝ) * ∑ T ∈ U.powersetCard (k + 1), F T := by
  classical
  let P := U.powersetCard k
  let Q := U.powersetCard (k + 1)
  have hswap : (∑ S ∈ P, ∑ h ∈ U \ S, F (insert h S)) =
      ∑ h ∈ U, ∑ S ∈ P.filter (fun S => h ∉ S), F (insert h S) := by
    simp_rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hinsert : (∑ h ∈ U, ∑ S ∈ P.filter (fun S => h ∉ S), F (insert h S)) =
      ∑ h ∈ U, ∑ T ∈ Q.filter (fun T => h ∈ T), F T := by
    apply Finset.sum_congr rfl
    intro h hh
    exact sum_insert_bijection U h hh k F
  have hswap' : (∑ h ∈ U, ∑ T ∈ Q.filter (fun T => h ∈ T), F T) =
      ∑ T ∈ Q, ∑ h ∈ T, F T := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T hT
    have hsub : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
    rw [← Finset.sum_filter]
    have hfilter : U.filter (fun h => h ∈ T) = T := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [hfilter]
  calc
    _ = ∑ h ∈ U, ∑ S ∈ P.filter (fun S => h ∉ S), F (insert h S) := hswap
    _ = ∑ h ∈ U, ∑ T ∈ Q.filter (fun T => h ∈ T), F T := hinsert
    _ = ∑ T ∈ Q, ∑ h ∈ T, F T := hswap'
    _ = ∑ T ∈ Q, ((k + 1 : ℕ) : ℝ) * F T := by
      apply Finset.sum_congr rfl
      intro T hT
      have hcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
      simp [hcard]
    _ = _ := by rw [Finset.mul_sum]

/-- The outside-shift singular-series sum in the exact subset convention. -/
noncomputable def outsideSingularMean (H k : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Icc 1 H).powersetCard k,
    ∑ h ∈ Finset.Icc 1 H \ S, singularSeries (insert h S)) / (H : ℝ) ^ (k + 1)

/-- The outside-shift mean is `(k+1)` times the `(k+1)`-subset mean. -/
theorem outsideSingularMean_eq (H k : ℕ) :
    outsideSingularMean H k = ((k + 1 : ℕ) : ℝ) * singularSubsetMean H (k + 1) := by
  unfold outsideSingularMean singularSubsetMean
  rw [sum_outside_insert_eq]
  ring

/-- Gallagher's theorem for one additional distinguished outside shift. -/
theorem tendsto_outsideSingularMean (k : ℕ) :
    Tendsto (fun H : ℕ => outsideSingularMean H k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have hlim := (tendsto_singularSubsetMean (k + 1)).const_mul (((k + 1 : ℕ) : ℝ))
  have hconst : (((k + 1 : ℕ) : ℝ)) * (1 / (((k + 1).factorial : ℕ) : ℝ)) =
      1 / (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  rw [hconst] at hlim
  exact hlim.congr' (Filter.Eventually.of_forall fun H => (outsideSingularMean_eq H k).symm)

/-- A positive logarithmic GPY window tends to infinity. -/
theorem tendsto_window_atTop (eta : ℝ) (heta : 0 < eta) :
    Tendsto (window eta) atTop atTop := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwin : Tendsto (fun X : ℕ => eta * Real.log (X : ℝ)) atTop atTop :=
    hlog.const_mul_atTop heta
  change Tendsto (fun X : ℕ => ⌊eta * Real.log (X : ℝ)⌋₊) atTop atTop
  exact (tendsto_nat_floor_atTop (α := ℝ)).comp hwin

/-- Gallagher's subset mean along the actual floored GPY window. -/
theorem tendsto_singularSubsetMean_window (eta : ℝ) (heta : 0 < eta) (k : ℕ) :
    Tendsto (fun X : ℕ => singularSubsetMean (window eta X) k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) :=
  (tendsto_singularSubsetMean k).comp (tendsto_window_atTop eta heta)

/-- The essential outside-shift singular-series mean along the floored GPY
window, with limit `1/k!`. -/
theorem tendsto_outsideSingularMean_window (eta : ℝ) (heta : 0 < eta) (k : ℕ) :
    Tendsto (fun X : ℕ => outsideSingularMean (window eta X) k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) :=
  (tendsto_outsideSingularMean k).comp (tendsto_window_atTop eta heta)

#print axioms sum_insert_bijection
#print axioms sum_outside_insert_eq
#print axioms tendsto_outsideSingularMean
#print axioms tendsto_window_atTop
#print axioms tendsto_outsideSingularMean_window

end GPY.GallagherAddShift
