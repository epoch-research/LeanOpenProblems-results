import Submission.ShadowPencilSelect
import Submission.Round.PencilOrder

/-!
# A power-of-two order window for a two-sorted approximate Fano chart

* `chart_order_window` is a finite theorem, with an explicit absolute tolerance
  and no assumptions on the ambient graph. `chart_order_window_of_proper`
  accepts a count of failed **proper** ordered Fano quartets instead.
* `eventually_chart_order_window` is the little-oh version, allowing the two
  finite types and their incidence relation to vary with the index.

The lower size estimate on the line sort is unnecessary. The very small
finite tolerance is only used for room in `SwitchTable.order_window`; no
attempt is made to optimize it.
-/

namespace Shadow713.Pencil

open Finset Detour713 Filter
open scoped Topology Asymptotics Classical
noncomputable section

/-- A fixed sufficient accuracy, not an extra rate of convergence. -/
def tolerance : ℝ := 1/100000000000000

theorem tolerance_pos : 0 < tolerance := by norm_num [tolerance]

private abbrev rate : ℝ := 1/200000000

variable {P L : Type*} [Fintype P] [Fintype L] (I : P → L → Prop)

/-- All chart data apart from the quartet statistic. There is no minimum
degree bound or assumption of a completion to a linear incidence geometry. -/
structure Bounds (k δ : ℝ) : Prop where
  points_lo : (1-δ)*k^2 ≤ Fintype.card P
  points_hi : (Fintype.card P : ℝ) ≤ (1+δ)*k^2
  lines_hi : (Fintype.card L : ℝ) ≤ (1+δ)*k^2
  point_cap : ∀ p, (degree I p : ℝ) ≤ (1+δ)*k
  line_cap : ∀ l, (degree (dual I) l : ℝ) ≤ (1+δ)*k
  bad_join : (badMass I : ℝ) ≤ δ*k^4
  bad_meet : (badMass (dual I) : ℝ) ≤ δ*k^4

/-- The diagonal contribution and the degree choices have separate scales:
`|P|D,|L|D = O(k³)` while a witnessed ambiguity costs `O(k⁴)`. -/
private theorem discard_at_scale {k : ℝ} {D : ℕ} (B : Bounds I k tolerance)
    (hk : 0 ≤ k) (hbig : 1 ≤ tolerance*k) (hD : (D : ℝ) ≤ (1+tolerance)*k) :
    (discard I D : ℝ) ≤ 288*tolerance*k^8 := by
  have ht := tolerance_pos.le
  have h₁ : 0 ≤ 1+tolerance := by linarith only [ht]
  have diag (a : ℝ) (ha : a ≤ (1+tolerance)*k^2) : a*D ≤ 2*tolerance*k^4 := by
    calc
      _ ≤ ((1+tolerance)*k^2)*((1+tolerance)*k) := mul_le_mul ha hD (Nat.cast_nonneg _) (by positivity)
      _ = (1+tolerance)^2*k^3 := by ring
      _ ≤ 2*k^3 := mul_le_mul_of_nonneg_right (by norm_num [tolerance]) (pow_nonneg hk _)
      _ ≤ 2*k^3*(tolerance*k) := le_mul_of_one_le_right (by positivity) hbig
      _ = _ := by ring
  have jp := add_le_add B.bad_join (diag _ B.points_hi)
  have ml := add_le_add B.bad_meet (diag _ B.lines_hi)
  have four : (D:ℝ)^4 ≤ 2*k^4 := by
    calc
      _ ≤ ((1+tolerance)*k)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD _
      _ = (1+tolerance)^4*k^4 := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [tolerance]) (pow_nonneg hk _)
  have two : (D:ℝ)^2*(Fintype.card P : ℝ) ≤ 2*k^4 := by
    calc
      _ ≤ ((1+tolerance)*k)^2*((1+tolerance)*k^2) := by gcongr; exact B.points_hi
      _ = (1+tolerance)^3*k^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [tolerance]) (pow_nonneg hk _)
  have hj := mul_le_mul jp four (pow_nonneg (Nat.cast_nonneg D) 4) (by positivity)
  have hm := mul_le_mul ml two (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  unfold discard; push_cast
  linarith only [hj, hm]

/-- Finite chart-to-table specialization, retaining the table for clients that
need more than its order. Padding uses the degree cap, not a hidden lower
bound on the size of a typical pencil. -/
theorem chart_table {k : ℝ} (hk : 100000000000000 ≤ k) (B : Bounds I k tolerance)
    (hfail : (failures I : ℝ) ≤ tolerance*k^8) :
    ∃ D : ℕ, ∃ T : SwitchTable D, k ≤ D ∧ (D : ℝ) ≤ (1+tolerance)*k ∧
      (T.error : ℝ) + D*T.holes ≤ (1/200000000:ℝ)*(D:ℝ)^3 := by
  let D := ⌊(1+tolerance)*k⌋₊
  have hk₀ : 0 < k := by linarith only [hk]
  have ht := tolerance_pos.le
  have hbig : 1 ≤ tolerance*k := by unfold tolerance; linarith only [hk]
  have hD : (D : ℝ) ≤ (1+tolerance)*k := Nat.floor_le (by positivity)
  have hkD : k ≤ D := by have := Nat.lt_floor_add_one ((1+tolerance)*k); dsimp [D]; linarith only [this,hbig]
  have hp (p) : degree I p ≤ D := Nat.le_floor (B.point_cap p)
  have hl (l) : degree (dual I) l ≤ D := Nat.le_floor (B.line_cap l)
  have hdisc := discard_at_scale I B hk₀.le hbig hD
  have hupper : (1-rate/2)*(Fintype.card L : ℝ)*(D:ℝ)^6 ≤ ((1-rate/2)*(1+tolerance)^7)*k^8 := by
    calc
      _ ≤ (1-rate/2)*((1+tolerance)*k^2)*((1+tolerance)*k)^6 := by
        apply mul_le_mul _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 6) (by positivity) _
        · exact mul_le_mul_of_nonneg_left B.lines_hi (by norm_num [rate])
        · have : 0 ≤ 1-rate/2 := by norm_num [rate]
          positivity
      _ = _ := by ring
  have hlower : (1-tolerance)^4*k^8 ≤ (Fintype.card P : ℝ)^4 := by
    calc
      _ = ((1-tolerance)*k^2)^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num [tolerance]) (sq_nonneg _)) B.points_lo 4
  have room : (1-rate/2)*(1+tolerance)^7 + tolerance + 288*tolerance < (1-tolerance)^4 := by
    norm_num [rate, tolerance]
  have hmass : (1-rate/2)*(Fintype.card L : ℝ)*(D:ℝ)^6 + failures I + discard I D < (Fintype.card P : ℝ)^4 := by
    exact (add_le_add (add_le_add hupper hfail) hdisc).trans_lt
      (lt_of_lt_of_le (by simpa only [add_mul] using mul_lt_mul_of_pos_right room (pow_pos hk₀ 8)) hlower)
  obtain ⟨f,hf⟩ := select_table hp hl (by norm_num : rate ≤ 2) hmass
  exact ⟨D,(board hp f).table,hkD,hD,hf⟩

/-- **Chart → power of two.** Absolute finite window, for real scales. -/
theorem chart_order_window {k : ℝ} (hk : 100000000000000 ≤ k) (B : Bounds I k tolerance)
    (hfail : (failures I : ℝ) ≤ tolerance*k^8) :
    ∃ r : ℕ, (0.88:ℝ)*k ≤ (2:ℝ)^r ∧ (2:ℝ)^r ≤ 1.08*k := by
  obtain ⟨D,T,h₁,h₂,hc⟩ := chart_table I hk B hfail
  have hpos : (0:ℝ) < D := lt_of_lt_of_le (by linarith only [hk] : 0 < k) h₁
  obtain ⟨r,hr₁,hr₂⟩ := T.order_window (by exact_mod_cast hpos) hc
  have hlo : 9*(D:ℝ) ≤ 10*(2:ℝ)^r := by exact_mod_cast hr₁
  have hhi : 98*(2:ℝ)^r ≤ 100*(D:ℝ) := by exact_mod_cast hr₂
  unfold tolerance at h₂
  exact ⟨r, by linarith only [hlo,h₁,hk], by linarith only [hhi,h₂,hk]⟩

/-- Direct input variant using the number of non-proper/non-Fano quartets. -/
theorem chart_order_window_of_proper {k : ℝ} (hk : 100000000000000 ≤ k) (B : Bounds I k tolerance)
    (hfail : (properFailures I : ℝ) ≤ tolerance*k^8) :
    ∃ r : ℕ, (0.88:ℝ)*k ≤ (2:ℝ)^r ∧ (2:ℝ)^r ≤ 1.08*k :=
  chart_order_window I hk B ((Nat.cast_le.mpr (failures_le_improper I)).trans hfail)

section Limits

variable {ι : Type*} {a : Filter ι} {Ps Ls : ι → Type*} [∀ i, Fintype (Ps i)] [∀ i, Fintype (Ls i)]

/-- Sequence/filter version for the two-sorted chart cut out of the host. No
uniformity of conditional tests is needed: all three little-oh hypotheses
are unconditional sums/counts on the whole chart at that index. -/
theorem eventually_chart_order_window (C : (i : ι) → Ps i → Ls i → Prop) (k : ι → ℝ)
    (hk : Tendsto k a atTop)
    (hP : Tendsto (fun i ↦ (Fintype.card (Ps i) : ℝ) / k i ^ 2) a (𝓝 1))
    (hL : Tendsto (fun i ↦ (Fintype.card (Ls i) : ℝ) / k i ^ 2) a (𝓝 1))
    (hcap : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in a, (∀ p, (degree (C i) p : ℝ) ≤ (1+δ)*k i) ∧
      (∀ l, (degree (dual (C i)) l : ℝ) ≤ (1+δ)*k i))
    (hjoin : (fun i ↦ (badMass (C i) : ℝ)) =o[a] (fun i ↦ k i ^ 4))
    (hmeet : (fun i ↦ (badMass (dual (C i)) : ℝ)) =o[a] (fun i ↦ k i ^ 4))
    (hquartet : (fun i ↦ (properFailures (C i) : ℝ)) =o[a] (fun i ↦ k i ^ 8)) :
    ∀ᶠ i in a, ∃ r : ℕ, (0.88:ℝ)*k i ≤ (2:ℝ)^r ∧ (2:ℝ)^r ≤ 1.08*k i := by
  have lower : 1-tolerance < 1 := by linarith only [tolerance_pos]
  have upper : 1 < 1+tolerance := by linarith only [tolerance_pos]
  filter_upwards [hk.eventually_ge_atTop 100000000000000, hP.eventually_const_lt lower,
    hP.eventually_lt_const upper, hL.eventually_lt_const upper, hcap tolerance tolerance_pos,
    hjoin.bound tolerance_pos, hmeet.bound tolerance_pos, hquartet.bound tolerance_pos] with
    i hbig p₁ p₂ l₂ hc bj bm bq
  have hk₀ : 0 < k i := by linarith only [hbig]
  have pos := pow_pos hk₀ 2
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hk₀.le _)] at bj bm bq
  exact chart_order_window_of_proper (C i) hbig
    ⟨(le_div_iff₀ pos).mp p₁.le, (div_le_iff₀ pos).mp p₂.le,
     (div_le_iff₀ pos).mp l₂.le, hc.1, hc.2, bj, bm⟩ bq

end Limits
end
end Shadow713.Pencil
