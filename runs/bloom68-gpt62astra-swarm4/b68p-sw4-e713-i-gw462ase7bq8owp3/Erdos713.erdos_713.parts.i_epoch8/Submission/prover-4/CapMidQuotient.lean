import Submission.CapEndpoint
import Submission.CapMoments
import Submission.CapQuotient
import Submission.OrderRigidity

/-! # Exclusion of a full near-peak quotient at the midpoints

Peeling costs only linearly many edges. The remaining graph is square-free,
so the common-neighbor bound squeezes its normalized edge count to one.
Its order is unchanged, and is therefore excluded by `order_not_midpoint`.
-/

namespace Cap713

open Filter Finset SimpleGraph Stats
open scoped Topology

/-- A square-free graph has mean off-diagonal codegree at most one. -/
private lemma ec_le_one_of_cycle4_free {n : ℕ} (hn : 0 < n) {X : Graph n}
    (hC4 : (cycleGraph 4).Free X) : Moments.Ec X ≤ 1 := by
  classical
  have hcode (p q : Fin n) : code X p q ≤ 1 := by
    by_cases hpq : p = q
    · simp [code, hpq]
    · rw [code, if_neg hpq]
      apply card_le_one_iff.mpr
      intro a b ha hb
      simp only [pool, mem_inter, mem_neighborFinset] at ha hb
      exact linear_of_cycle4_free hC4 ha.1 hb.1 ha.2 hb.2 hpq
  rw [Moments.Ec, avg2, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _p : Fin n, ∑ _q : Fin n, (1 : ℝ) :=
      sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ by exact_mod_cast hcode p q
    _ = _ := by simp [sq]

/-- Jensen's inequality then gives `ρ² ≤ 1 + ρ/√n` for `ρ = edgeRatio X`.
If `ρ ≥ 1`, the right side is at most `ρ(1 + 1/√n)`. -/
private lemma edgeRatio_le_of_cycle4_free {n : ℕ} (hn : 0 < n) {X : Graph n}
    (hC4 : (cycleGraph 4).Free X) : edgeRatio X ≤ 1 + 1 / Real.sqrt n := by
  have h := (Moments.jensen hn X).trans (ec_le_one_of_cycle4_free hn hC4)
  rw [Moments.meanCorrection_eq, div_eq_mul_inv] at h
  rw [one_div]
  rcases le_total (edgeRatio X) 1 with hx | hx
  · exact hx.trans (le_add_of_nonneg_right (by positivity))
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hx)
    nlinarith only [h, hx]

open scoped Classical in
/-- A loss of at most `C * n` edges costs at most `2C/√n` in edge ratio. -/
private lemma edgeRatio_le_of_edge_loss {n C : ℕ} (hn : 0 < n) {Y X : Graph n}
    (he : Y.edgeFinset.card ≤ X.edgeFinset.card + C * n) :
    edgeRatio Y ≤ edgeRatio X + 2 * (C : ℝ) / Real.sqrt n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he' : (Y.edgeFinset.card : ℝ) ≤ X.edgeFinset.card + (C : ℝ) * n := by
    exact_mod_cast he
  have hp : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [edgeRatio, edgeRatio, hp]
  calc
    _ ≤ 2 * ((X.edgeFinset.card : ℝ) + C * n) / ((n : ℝ) * Real.sqrt n) := by gcongr
    _ = _ := by field_simp

/-- A full `H`-free blowup whose order is asymptotic to a midpoint cannot
have quotient edge ratio asymptotically at least one. -/
theorem no_full_mid_quotient (k m : ℕ → ℕ) (Y : (i : ℕ) → Stats.Graph (m i))
    (hf : ∀ i, H.Free (blow (Y i))) (hm : Tendsto m atTop atTop)
    (hsize : Tendsto (fun i ↦ (m i : ℝ) * t / Mid (k i)) atTop (𝓝 1))
    (hpeak : ∀ c < (1 : ℝ), ∀ᶠ i in atTop, c ≤ Stats.edgeRatio (Y i)) : False := by
  classical
  choose X _hsub hC4 hN he using fun i ↦ quotient_peeling (Y i) (hf i)
  refine order_not_midpoint m (fun i ↦ k i + 1) X hm ?_ hC4 hN ?_
  · apply hsize.congr
    intro i
    simp only [Mid, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (by decide : t ≠ 0)
    field_simp [ht]
  · change Tendsto (fun i ↦ edgeRatio (X i)) atTop (𝓝 1)
    let C : ℕ := 3 * Nat.card (Row ⊕ Col) + 99
    have hs : Tendsto (fun i ↦ Real.sqrt (m i)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨b, hab, hb⟩ := exists_between ha
      filter_upwards [hm.eventually_gt_atTop 0, hpeak b hb,
        (hs.const_div_atTop (2 * (C : ℝ))).eventually_lt_const (sub_pos.mpr hab)] with i hi hY herr
      have hloss := edgeRatio_le_of_edge_loss (C := C) hi (he i)
      linarith only [hloss, hY, herr]
    · intro b hb
      filter_upwards [hm.eventually_gt_atTop 0,
        (hs.const_div_atTop 1).eventually_lt_const (sub_pos.mpr hb)] with i hi herr
      linarith only [edgeRatio_le_of_cycle4_free hi (hC4 i), herr]

end Cap713
