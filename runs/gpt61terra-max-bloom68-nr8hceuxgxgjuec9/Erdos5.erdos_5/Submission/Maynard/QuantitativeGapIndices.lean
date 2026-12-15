import Submission.Maynard.ShiftedQuantitative
import Submission.Maynard.ShiftedBoundedGaps
import Submission.Maynard.PolignacMultiples
import Submission.Maynard.MovingGaps

/-!
# Quantitatively many bounded consecutive gaps in every modulus

Scaling the explicit admissible 422-tuple by `q > 0` and using the
quantitative consecutive-entry count gives, for every sufficiently large
index bound `Y`, at least `c Y / (1+log Y)^K` gap indices `m ≤ Y` such that
`q ∣ primeGap m` and `primeGap m ≤ 3176 q`.  The positive constant and the
very large exponent are independent of `q`; the threshold can depend on `q`.
This counts occurrences among indices, not distinct gap values, and does
not claim every multiple of `q` occurs as a gap.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

namespace Maynard.QuantitativeGapIndices

open Maynard.ShiftedQuantitative Maynard.ShiftedBoundedGaps
open Maynard.PolignacMultiples Maynard.MovingGaps Maynard.SampledRemainders
open Maynard.QuantitativeCount
open GPY.ScaleBounds GPY.SelbergBridge

/-- Indices up to `Y` whose consecutive prime gaps are divisible by `q` and
at most `B`. -/
noncomputable def selectedGapIndices (q B Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 Y).filter (fun m => q ∣ primeGap m ∧ primeGap m ≤ B)

/-- Each successful translation is determined by one gap index and one shift.
This elementary injection bound retains both the diameter and a common
modulus of all shifts. -/
theorem setConsecutiveBases_card_le {S : Finset ℕ} {lo hi q X : ℕ}
    (hbound : ∀ a ∈ S, lo ≤ a ∧ a ≤ hi)
    (hdiv : ∀ a ∈ S, q ∣ a) (hhi : hi ≤ X) :
    (setConsecutiveBases S X).card ≤
      (selectedGapIndices q (hi - lo) (3 * X)).card * S.card := by
  classical
  let I := selectedGapIndices q (hi - lo) (3 * X)
  let f : ℕ × ℕ → ℕ := fun ma => Nat.nth Nat.Prime ma.1 - ma.2
  have hsub : setConsecutiveBases S X ⊆ (I ×ˢ S).image f := by
    intro n hn
    have hn' : n ∈ Finset.Ioc X (2 * X) ∧
        ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
          ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime := by
      simpa only [setConsecutiveBases, Finset.mem_filter] using hn
    obtain ⟨a, ha, b, hb, hab, hp, hq, hv⟩ := hn'.2
    let p := n + a
    let m := Nat.count Nat.Prime p
    have hpq : p < n + b := by dsimp [p]; omega
    have hg : primeGap m = b - a := by
      have hh := consecutive_gap_at_count hp hq hpq hv
      change primeGap m = (n + b) - p at hh
      have he : (n + b) - p = b - a := by dsimp [p]; omega
      exact hh.trans he
    have hsize : b - a ≤ hi - lo := by
      have ha' := hbound a ha
      have hb' := hbound b hb
      omega
    have hqgap : q ∣ primeGap m := by
      rw [hg]
      exact Nat.dvd_sub (hdiv b hb) (hdiv a ha)
    have hple : p ≤ 3 * X := by
      have hnI := Finset.mem_Ioc.mp hn'.1
      have ha' := hbound a ha
      dsimp [p]
      omega
    have hmle : m ≤ 3 * X := (Nat.count_le Nat.Prime).trans hple
    have hm : m ∈ I := by
      have hgaple : primeGap m ≤ hi - lo := by rw [hg]; exact hsize
      simpa only [I, selectedGapIndices, Finset.mem_filter, Finset.mem_Icc] using
        ⟨⟨Nat.zero_le m, hmle⟩, hqgap, hgaple⟩
    apply Finset.mem_image.mpr
    refine ⟨(m, a), Finset.mem_product.mpr ⟨hm, ha⟩, ?_⟩
    change Nat.nth Nat.Prime m - a = n
    rw [show Nat.nth Nat.Prime m = p from Nat.nth_count hp]
    dsimp [p]
    omega
  calc
    _ ≤ ((I ×ˢ S).image f).card := Finset.card_le_card hsub
    _ ≤ (I ×ˢ S).card := Finset.card_image_le
    _ = _ := Finset.card_product _ _

/-- A scaled copy of the certified tuple, with its exact cardinality,
admissibility, interval, and common divisibility. -/
theorem exists_scaled_tuple (q : ℕ) (hq : 0 < q) :
    ∃ S : Finset ℕ, S.card = 422 ∧ Admissible S ∧
      (∀ a ∈ S, q * 431 ≤ a ∧ a ≤ q * 3607) ∧
      ∀ a ∈ S, q ∣ a := by
  classical
  obtain ⟨S, hcard, hadm, hbound⟩ := exists_admissible_tuple
  let f : ℕ → ℕ := fun a => q * a
  let U := S.image f
  have hinj : Function.Injective f := by
    intro a b hab
    exact Nat.mul_left_cancel hq hab
  have hUcard : U.card = 422 := by
    rw [show U = S.image f from rfl, Finset.card_image_of_injective S hinj]
    exact hcard
  have hUadm : Admissible U := admissible_scale q S hadm
  refine ⟨U, hUcard, hUadm, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨Nat.mul_le_mul_left q (hbound x hx).1,
      Nat.mul_le_mul_left q (hbound x hx).2⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact dvd_mul_right q x

/-- A first quantitative form, counting indices up to three times the
translation scale. -/
theorem eventually_scaled_count_at_three (q : ℕ) (hq : 0 < q) :
    ∀ᶠ X : ℕ in atTop,
      (countConstant / 422) * (X : ℝ) /
          logScale (3 * X) ^ countExponent 422 ≤
        ((selectedGapIndices q (3176 * q) (3 * X)).card : ℝ) := by
  obtain ⟨S, hcard, hadm, hbound, hdiv⟩ := exists_scaled_tuple q hq
  have htuples := eventually_fixed_set_count S hcard hadm
  filter_upwards [htuples, eventually_ge_atTop (q * 3607)] with X ht hX
  have hdiam : q * 3607 - q * 431 = 3176 * q := by
    rw [← Nat.mul_sub_left_distrib]
    norm_num only [show 3607 - 431 = 3176 by norm_num, Nat.mul_comm]
  have hcardle := setConsecutiveBases_card_le hbound hdiv hX
  rw [hdiam, hcard] at hcardle
  have hreal : ((setConsecutiveBases S X).card : ℝ) ≤
      ((selectedGapIndices q (3176 * q) (3 * X)).card : ℝ) * 422 := by
    exact_mod_cast hcardle
  have hbound' := ht.trans hreal
  have heq : (countConstant / 422) * (X : ℝ) /
      logScale (3 * X) ^ countExponent 422 =
        (countConstant * (X : ℝ) / logScale (3 * X) ^ countExponent 422) / 422 := by ring
  rw [heq]
  linarith

/-- The index-scale form: every positive modulus has quantitatively many
bounded divisible gaps among all consecutive-prime-gap indices. -/
theorem eventually_bounded_divisible_gap_count (q : ℕ) (hq : 0 < q) :
    ∀ᶠ Y : ℕ in atTop,
      (countConstant / (4 * 422)) * (Y : ℝ) /
          logScale Y ^ countExponent 422 ≤
        ((selectedGapIndices q (3176 * q) Y).card : ℝ) := by
  have htend : Tendsto (fun Y : ℕ => Y / 3) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (3 * N)] with Y hY
    omega
  have hscale := htend.eventually (eventually_scaled_count_at_three q hq)
  filter_upwards [hscale, eventually_ge_atTop 12] with Y hY hY12
  let X := Y / 3
  let L := logScale (3 * X)
  let M := logScale Y
  let E := countExponent 422
  let c := countConstant / 422
  have hc : 0 < c := div_pos countConstant_pos (by norm_num)
  have hXle : 3 * X ≤ Y := Nat.mul_div_le Y 3
  have hquarter : (Y : ℝ) / 4 ≤ (X : ℝ) := by
    have hn : Y ≤ 4 * X := by dsimp [X]; omega
    have hr : (Y : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast hn
    linarith
  have hL : 0 < L := by dsimp [L]; have := logScale_ge_one (3 * X); linarith
  have hLM : L ≤ M := logScale_mono_nat hXle
  have hM : 0 < M := hL.trans_le hLM
  have hpow : L ^ E ≤ M ^ E := pow_le_pow_left₀ hL.le hLM _
  have hsmall : (c * ((Y : ℝ) / 4)) / M ^ E ≤ c * (X : ℝ) / M ^ E := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hM.le _)
    exact mul_le_mul_of_nonneg_left hquarter hc.le
  have hden : c * (X : ℝ) / M ^ E ≤ c * (X : ℝ) / L ^ E :=
    div_le_div_of_nonneg_left (mul_nonneg hc.le (Nat.cast_nonneg X))
      (pow_pos hL _) hpow
  have hsub : selectedGapIndices q (3176 * q) (3 * X) ⊆
      selectedGapIndices q (3176 * q) Y := by
    intro m hm
    have hm' : m ∈ Finset.Icc 0 (3 * X) ∧
        q ∣ primeGap m ∧ primeGap m ≤ 3176 * q := by
      simpa only [selectedGapIndices, Finset.mem_filter] using hm
    have hmI : m ∈ Finset.Icc 0 Y := by
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm'.1).2.trans hXle⟩
    simpa only [selectedGapIndices, Finset.mem_filter] using ⟨hmI, hm'.2⟩
  have hcard : ((selectedGapIndices q (3176 * q) (3 * X)).card : ℝ) ≤
      ((selectedGapIndices q (3176 * q) Y).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  change c * (X : ℝ) / L ^ E ≤
    ((selectedGapIndices q (3176 * q) (3 * X)).card : ℝ) at hY
  calc
    _ = (c * ((Y : ℝ) / 4)) / M ^ E := by dsimp [c, M, E]; ring
    _ ≤ c * (X : ℝ) / M ^ E := hsmall
    _ ≤ c * (X : ℝ) / L ^ E := hden
    _ ≤ ((selectedGapIndices q (3176 * q) (3 * X)).card : ℝ) := hY
    _ ≤ _ := hcard

#print axioms setConsecutiveBases_card_le
#print axioms exists_scaled_tuple
#print axioms eventually_scaled_count_at_three
#print axioms eventually_bounded_divisible_gap_count

end Maynard.QuantitativeGapIndices
