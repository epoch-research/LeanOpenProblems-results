import Submission.TDef
import Submission.PrEst

/-!
# Mertens' estimate tested against a monotone function

On the log scale the prime measure with weights `log p / p` has bounded
cumulative discrepancy from length. We pass from this to the weighted
estimate by a finite version of partial summation: no derivative of the
test function is needed.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset

/-- The integral on a gap between consecutive atoms lies between the two
endpoint rectangles. -/
private lemma integral_rectangles {a b : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b)) (hm : MonotoneOn F (Set.Icc a b)) :
    (b - a) * F a ≤ (∫ v in a..b, F v) ∧ (∫ v in a..b, F v) ≤ (b - a) * F b := by
  have hint : IntervalIntegrable F MeasureTheory.volume a b := hc.intervalIntegrable_of_Icc hab
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := F a)) hint
        (fun v hv ↦ hm (Set.left_mem_Icc.mpr hab) hv hv.1)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (c := F b))
        (fun v hv ↦ hm hv (Set.right_mem_Icc.mpr hab) hv.2)

/-- Write `D` for the total mass minus length. We keep `D * F b` in the
error bound so the cost of increasing the endpoint from `u` to `b` is
proportional to `F b - F u`. At each atom `i`, `hpre` bounds the discrepancy
from below by `-K` *before* adding `w i`, and from above by `K` *after* it. -/
private lemma monotone_sandwich {ι : Type*} [LinearOrder ι] (s : Finset ι) (x w : ι → ℝ)
    {a b K : ℝ} {F : ℝ → ℝ} (hK : 0 ≤ K) (hFa : 0 ≤ F a) (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b)) (hm : MonotoneOn F (Set.Icc a b))
    (hx : MonotoneOn x (s : Set ι)) (hs : ∀ i ∈ s, x i ∈ Set.Icc a b)
    (hpre : ∀ i ∈ s, (∑ j ∈ s with j ≤ i, w j) - (x i - a) ∈ Set.Icc (w i - K) K)
    (hend : -K ≤ (∑ i ∈ s, w i) - (b - a)) :
    (∑ i ∈ s, w i * F (x i)) - (∫ v in a..b, F v) ∈
      Set.Icc (((∑ i ∈ s, w i) - (b - a) - K) * F b)
              (((∑ i ∈ s, w i) - (b - a) + K) * F b) := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty] at hend ⊢
    have hFb := hFa.trans (hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)
    obtain ⟨hl, hu⟩ := integral_rectangles hab hc hm
    constructor
    · linarith only [hu, mul_nonneg hK hFb]
    · have hn : 0 ≤ 0 - (b - a) + K := by linarith only [hend]
      linarith only [hl, mul_nonneg (sub_nonneg.mpr hab) hFa, mul_nonneg hn hFb]
  | insert p s hlt ih =>
    -- Remove the largest atom and use its position `x p` as the new endpoint.
    have hp : p ∈ insert p s := mem_insert_self ..
    have hnp : p ∉ s := fun h ↦ lt_irrefl p (hlt p h)
    have hsub : (s : Set ι) ⊆ (↑(insert p s) : Set ι) := fun _ hi ↦ mem_insert_of_mem hi
    have hu := hs p hp
    have hleft : Set.Icc a (x p) ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hu.2
    have hright : Set.Icc (x p) b ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 le_rfl
    have hmass := hpre p hp
    have hall : (insert p s).filter (fun i ↦ i ≤ p) = insert p s := by
      refine filter_true_of_mem fun i hi ↦ ?_
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (hlt i hi).le
    rw [hall, sum_insert hnp] at hmass
    have hprev : -K ≤ (∑ i ∈ s, w i) - (x p - a) := by linarith only [hmass.1]
    obtain ⟨hlo, hhi⟩ := ih hu.1 (hc.mono hleft) (hm.mono hleft) (hx.mono hsub)
      (fun i hi ↦ ⟨(hs i (hsub hi)).1, hx (hsub hi) hp (hlt i hi).le⟩)
      (fun i hi ↦ by
        have h := hpre i (hsub hi)
        rw [filter_insert, if_neg (not_le.mpr (hlt i hi))] at h
        exact h) hprev
    -- On the last gap, the signs used to replace `F (x p)` by `F b` come
    -- from the upper discrepancy bound at `x p` and the lower bound at `b`.
    obtain ⟨hl, hr⟩ := integral_rectangles hu.2 (hc.mono hright) (hm.mono hright)
    have hdiff := sub_nonneg.mpr (hm hu (Set.right_mem_Icc.mpr hab) hu.2)
    rw [sum_insert hnp] at hend
    rw [sum_insert hnp, sum_insert hnp, ← intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono hleft).intervalIntegrable_of_Icc hu.1)
      ((hc.mono hright).intervalIntegrable_of_Icc hu.2)]
    constructor
    · linarith only [hlo, hr, mul_nonneg (sub_nonneg.mpr hmass.2) hdiff]
    · have hn : 0 ≤ (w p + ∑ i ∈ s, w i) - (b - a) + K := by linarith only [hend]
      linarith only [hhi, hl, mul_nonneg hn hdiff]

/-- A prefix of our prime interval is again a left-open, right-closed interval. -/
private lemma pr_prefix {x y : ℝ} {p : ℕ} (hp : (p:ℝ) ≤ y) :
    (pr x y).filter (fun q ↦ q ≤ p) = pr x p := by
  ext q
  rw [mem_filter, mem_pr, mem_pr]
  constructor
  · rintro ⟨⟨hq, hxq, _⟩, hqp⟩
    exact ⟨hq, hxq, Nat.cast_le.mpr hqp⟩
  · rintro ⟨hq, hxq, hqp⟩
    exact ⟨⟨hq, hxq, hqp.trans hp⟩, Nat.cast_le.mp hqp⟩

/-- Mertens' estimate on `(a,b]` in log coordinates, with a continuous
nonnegative increasing test function. -/
theorem mono_mert : MonoMert := by
  obtain ⟨M, hM, hmert⟩ := mert
  let K := 2 * M + 1
  have hK : 0 ≤ K := by dsimp [K]; linarith
  refine ⟨2 * K, by dsimp [K]; linarith, ?_⟩
  intro a b ha hab F hc hm hFa
  -- Subtract the two estimates with fixed lower endpoint zero.
  have hD (v : ℝ) (hav : a ≤ v) :
      |(∑ p ∈ pr (exp a) (exp v), log p / (p:ℝ)) - (v - a)| ≤ 2 * M := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp (hmert a ha)
    obtain ⟨hv₁, hv₂⟩ := abs_le.mp (hmert v (ha.trans hav))
    have hsplit := PrEst.sum_pr_split (fun p ↦ log p / (p:ℝ))
      (exp_pos a).le (exp_le_exp.mpr hav)
    rw [abs_le]
    constructor <;> linarith only [ha₁, ha₂, hv₁, hv₂, hsplit]
  have hx : MonotoneOn (fun p : ℕ ↦ log p) (↑(pr (exp a) (exp b)) : Set ℕ) := by
    intro p hp q _ hpq
    exact log_le_log ((exp_pos a).trans (mem_pr.mp hp).2.1) (Nat.cast_le.mpr hpq)
  have hs : ∀ p ∈ pr (exp a) (exp b), log p ∈ Set.Icc a b := by
    intro p hp
    obtain ⟨_, hpa, hpb⟩ := mem_pr.mp hp
    have hp0 := (exp_pos a).trans hpa
    exact ⟨((lt_log_iff_exp_lt hp0).mpr hpa).le, (log_le_iff_le_exp hp0).mpr hpb⟩
  -- Passing to the discrepancy just before a prime costs at most one.
  have hpre : ∀ p ∈ pr (exp a) (exp b),
      (∑ q ∈ pr (exp a) (exp b) with q ≤ p, log q / (q:ℝ)) - (log p - a) ∈
        Set.Icc (log p / (p:ℝ) - K) K := by
    intro p hp
    have hp0 := (exp_pos a).trans (mem_pr.mp hp).2.1
    have hw : log p / (p:ℝ) ≤ 1 := by
      rw [div_le_iff₀ hp0, one_mul]
      exact log_le_self hp0.le
    have hmass := abs_le.mp (hD (log p) (hs p hp).1)
    rw [exp_log hp0] at hmass
    rw [pr_prefix (mem_pr.mp hp).2.2]
    dsimp [K]
    exact ⟨by linarith only [hmass.1, hw], by linarith only [hmass.2]⟩
  have hDb := (hD b hab).trans (show 2 * M ≤ K by dsimp [K]; linarith)
  obtain ⟨hDl, hDr⟩ := abs_le.mp hDb
  obtain ⟨hlo, hhi⟩ := monotone_sandwich (pr (exp a) (exp b)) (fun p ↦ log p)
    (fun p ↦ log p / (p:ℝ)) hK hFa hab hc hm hx hs hpre hDl
  have hFb := hFa.trans (hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)
  rw [abs_le]
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_right hDl hFb]
  · linarith only [hhi, mul_le_mul_of_nonneg_right hDr hFb]

end E970.Tree
