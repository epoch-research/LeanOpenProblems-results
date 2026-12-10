import Submission.BookPin
import Submission.PolaritySeed
import Submission.Normalize

/-!
# Polarity peaks and the pure-power edge limit

At orders `4 * (2 ^ j) ^ 2` the four-fold blow-up of a polarity seed attains
asymptotically the sharp upper bound `n * √n`. A pure power equivalent to the
extremal number must therefore have exponent `3/2` and coefficient `1`.
-/

namespace E713

open SimpleGraph Finset Filter Topology
open scoped Classical

private def peakOrder (j : ℕ) : ℕ := 4 * (2 ^ j) ^ 2

private lemma peakOrder_atTop : Tendsto peakOrder atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => (2 ^ j : ℕ) ^ 2) (fun j => by
    unfold peakOrder
    omega)
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

/-- Each clone has four neighbours above every neighbour of its base. -/
private lemma blow_edges {V : Type*} [Fintype V] (B : SimpleGraph V) :
    (blow B).edgeFinset.card = 16 * B.edgeFinset.card := by
  have deg (v : V × Fin 4) : (blow B).degree v = 4 * B.degree v.1 := by
    have fibers : (blow B).neighborFinset v = B.neighborFinset v.1 ×ˢ univ := by
      ext w
      simp only [mem_neighborFinset, mem_product, mem_univ, and_true]
      rfl
    rw [← card_neighborFinset_eq_degree, fibers, card_product, card_univ, Fintype.card_fin,
      card_neighborFinset_eq_degree, Nat.mul_comm]
  have cnt := (blow B).sum_degrees_eq_twice_card_edges
  simp only [Fintype.sum_prod_type, deg] at cnt
  change (∑ v : V, ∑ _i : Fin 4, 4 * B.degree v) = _ at cnt
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    B.sum_degrees_eq_twice_card_edges] at cnt
  omega

private lemma upper_ratio (hL : LayoutBound) (hT : TrimBound) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n H : ℝ) / size32 n ≤ 1 + ε := by
  obtain ⟨N, upper⟩ := Normalize.sharp_edge_upper hL hT ε hε
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  apply (div_le_iff₀ (show 0 < size32 n by unfold size32; positivity)).mpr
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by unfold size32; positivity)).mpr
  intro G d free
  obtain rfl : d = fun x y => Classical.propDecidable (G.Adj x y) := Subsingleton.elim _ _
  exact upper G free (by simpa only [Fintype.card_fin] using hn)

private lemma size32_four_sq (q : ℕ) : size32 (4 * q ^ 2) = 8 * (q : ℝ) ^ 3 := by
  simp only [size32, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq (Nat.cast_nonneg _)]
  norm_num
  ring

private lemma peak_lower (j : ℕ) (hj : 1 ≤ j) :
    1 - 3 / (2 : ℝ) ^ j ≤ (extremalNumber (peakOrder j) H : ℝ) / size32 (peakOrder j) := by
  let q : ℕ := 2 ^ j
  obtain ⟨B, lin, free, hseed⟩ := exists_polaritySeed j hj
  have hBlow : 16 * B.edgeFinset.card ≤ extremalNumber (peakOrder j) H := by
    simpa only [blow_edges, Fintype.card_prod, Fintype.card_fin, peakOrder,
      Nat.mul_comm ((2 ^ j) ^ 2) 4] using card_edgeFinset_le_extremalNumber (pin_free B lin free)
  -- Absorb the rounding error from the seed's natural-number division into q².
  change (q ^ 3 - 2 * q ^ 2) / 2 ≤ B.edgeFinset.card at hseed
  have hq : 0 < q := pow_pos (by decide) _
  have hq₂ : 0 < q ^ 2 := pow_pos hq _
  have count : 8 * (q : ℝ) ^ 3 ≤ (extremalNumber (peakOrder j) H : ℝ) + 24 * (q : ℝ) ^ 2 := by
    exact_mod_cast (show 8 * q ^ 3 ≤ extremalNumber (peakOrder j) H + 24 * q ^ 2 by omega)
  have sz : size32 (peakOrder j) = 8 * (q : ℝ) ^ 3 := size32_four_sq q
  rw [show (2 : ℝ) ^ j = (q : ℝ) by simp [q], sz]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 8 * (q : ℝ) ^ 3 - 24 * (q : ℝ) ^ 2 := by field_simp; ring
    _ ≤ _ := by linarith only [count]

private lemma peak_limit (hL : LayoutBound) (hT : TrimBound) :
    Tendsto (fun j => (extremalNumber (peakOrder j) H : ℝ) / size32 (peakOrder j)) atTop (𝓝 1) := by
  have err : Tendsto (fun j : ℕ => 3 / (2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp err).2 (1 - a) (sub_pos.mpr ha)]
      with j hj he
    exact lt_of_lt_of_le (by linarith only [he]) (peak_lower j hj)
  · filter_upwards [peakOrder_atTop.eventually (upper_ratio hL hT ((b - 1) / 2) (by linarith))]
      with j hj
    exact lt_of_le_of_lt hj (by linarith)

private lemma size32_eq_rpow (n : ℕ) : size32 n = (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) zero_le_one (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- A pure power cannot approach one along an unbounded base unless it is constant. -/
private lemma power_rigidity {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) {β c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun i => c * p i ^ β) atTop (𝓝 1)) : β = 0 ∧ c = 1 := by
  rcases lt_trichotomy β 0 with hn | rfl | hpos
  · have hz : Tendsto (fun i => c * p i ^ β) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, neg_neg, mul_zero] using
        (((tendsto_rpow_neg_atTop (neg_pos.mpr hn)).comp hp).const_mul c)
    exact (zero_ne_one (tendsto_nhds_unique hz h)).elim
  · simp only [Real.rpow_zero, mul_one] at h
    exact ⟨rfl, tendsto_const_nhds_iff.mp h⟩
  · have hinf : Tendsto (fun i => c * p i ^ β) atTop atTop :=
      ((tendsto_rpow_atTop hpos).comp hp).const_mul_atTop hc
    exact (not_tendsto_nhds_of_tendsto_atTop hinf 1 h).elim

/-- Under a pure-power asymptotic for the relabelled forbidden graph, the polarity
peak fixes the normalization of the extremal number on the entire sequence. -/
theorem pure_edgeLimit (hL : LayoutBound) (hT : TrimBound) {α c : ℝ} (hc : 0 < c)
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H735 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) / size32 n) atTop (𝓝 1) := by
  have equivH : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α) := by
    simpa only [extremalNumber_congr_right H735Iso.symm] using h
  have model : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n H : ℝ) / size32 n)
      (fun n : ℕ => c * (n : ℝ) ^ (α - 3 / 2)) := by
    refine (equivH.div (.refl (u := size32))).congr_right ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change c * (n : ℝ) ^ α / size32 n = c * (n : ℝ) ^ (α - 3 / 2)
    rw [size32_eq_rpow, Real.rpow_sub (Nat.cast_pos.mpr hn), mul_div_assoc]
  have hpeak : Tendsto (fun j => c * (peakOrder j : ℝ) ^ (α - 3 / 2)) atTop (𝓝 1) :=
    (model.comp_tendsto peakOrder_atTop).tendsto_nhds (peak_limit hL hT)
  have hp : Tendsto (fun j => (peakOrder j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp peakOrder_atTop
  obtain ⟨hα, hc'⟩ := power_rigidity hp hc hpeak
  apply model.symm.tendsto_nhds
  simp only [hα, Real.rpow_zero, mul_one, hc']
  exact tendsto_const_nhds

end E713
