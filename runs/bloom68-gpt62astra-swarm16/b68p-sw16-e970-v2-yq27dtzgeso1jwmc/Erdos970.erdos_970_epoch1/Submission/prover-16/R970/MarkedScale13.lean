import FormalConjecturesUtil

/-!
# The small-height scale in the signed rational graph (f185, §4)

The geometry of the translated window gives `T ≥ (5/576) b Q^(3/5)` before
any asymptotic comparison. The upper estimate uses `|a|`, not the sign of
`a` or `z`. The eventual estimates are uniform even in `J ≥ 1`: only the
exponent `smallScaleEta J` changes. In particular no micro-exponent `A`
enters either the constants or the threshold for a prescribed target `N`.
-/

namespace Erdos970.MarkedSmall

open Filter Set

/-- Power saving for the fixed structural height exponent `J`. -/
noncomputable def smallScaleEta (J : ℝ) : ℝ := 1 / (20 * (J + 3))

theorem smallScaleEta_mem_Ioo {J : ℝ} (hJ : 1 ≤ J) : smallScaleEta J ∈ Ioo 0 1 := by
  have hd : 0 < 20 * (J + 3) := by linarith
  exact ⟨one_div_pos.mpr hd, (div_lt_iff₀ hd).mpr (by linarith)⟩

/-- Finite scale bounds for the full range `1 ≤ e ≤ 2`, `1 ≤ s ≤ Q^(2/5)`.
The nonempty translated window implies `R > 0`, so no positivity hypothesis
on the denominator is needed. Neither the height bound nor the lower cut on
`|z|` prescribes which side of zero the window meets. -/
theorem small_graph_scale_bounds {J Q b a R z e s : ℝ}
    (hQ : 1 ≤ Q) (hb : 0 < b) (hK : b + |a| / R ≤ Q ^ J)
    (hz : z ∈ Ioc (b * R * Q / 4 - a) (b * R * Q / 2 - a))
    (hcut : b * R * Q / 32 ≤ |z|) (he : e ∈ Icc 1 2) (hs : s ∈ Icc 1 (Q ^ (2 / 5 : ℝ))) :
    let X := |z| / ((9 / 5) * R)
    let Y := (18 / 11) * X
    let T := X / (e * s)
    (5 / 288 : ℝ) * b * Q ≤ X ∧ (5 / 576 : ℝ) * b * Q ^ (3 / 5 : ℝ) ≤ T ∧
      T ≤ Y ∧ Y ≤ Q ^ (J + 2) := by
  have hQp := zero_lt_one.trans_le hQ
  have hV : 0 < b * R * Q := by linarith only [hz.1, hz.2]
  have hR := (mul_pos_iff_of_pos_left hb).mp ((mul_pos_iff_of_pos_right hQp).mp hV)
  let X := |z| / ((9 / 5) * R)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hXL : (5 / 288 : ℝ) * b * Q ≤ X := by
    apply (le_div_iff₀ (by positivity : 0 < (9 / 5 : ℝ) * R)).2
    linarith only [hcut]
  have hes := one_le_mul_of_one_le_of_one_le he.1 hs.1
  have hes' : e * s ≤ 2 * Q ^ (2 / 5 : ℝ) :=
    mul_le_mul he.2 hs.2 (zero_le_one.trans hs.1) (by norm_num)
  refine ⟨hXL, (le_div_iff₀ (zero_lt_one.trans_le hes)).2 ?_,
    (div_le_self hX hes).trans (le_mul_of_one_le_left hX (by norm_num)), ?_⟩
  · calc
      _ ≤ (5 / 576 : ℝ) * b * Q ^ (3 / 5 : ℝ) * (2 * Q ^ (2 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hes' (by positivity)
      _ = (5 / 288 : ℝ) * b * (Q ^ (3 / 5 : ℝ) * Q ^ (2 / 5 : ℝ)) := by ring
      _ = (5 / 288 : ℝ) * b * Q := by rw [← Real.rpow_add hQp]; norm_num
      _ ≤ X := hXL
  · have hzabs : |z| ≤ b * R * Q / 2 + |a| := by
      apply abs_le.mpr
      exact ⟨by linarith only [hz.1, hV, le_abs_self a], by linarith only [hz.2, neg_le_abs a]⟩
    have hzR : |z| / R ≤ b * Q / 2 + |a| / R := by
      rw [div_le_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']
      linarith only [hzabs]
    calc
      (18 / 11) * X = (10 / 11) * (|z| / R) := by dsimp [X]; ring
      _ ≤ |z| / R := mul_le_of_le_one_left (by positivity) (by norm_num)
      _ ≤ b * Q / 2 + |a| / R := hzR
      _ ≤ (b + |a| / R) * Q := by
        linarith only [mul_nonneg hb.le hQp.le,
          le_mul_of_one_le_right (by positivity : 0 ≤ |a| / R) hQ]
      _ ≤ Q ^ J * Q := mul_le_mul_of_nonneg_right hK hQp.le
      _ = Q ^ (J + 1) := (Real.rpow_add_one hQp.ne' _).symm
      _ ≤ Q ^ (J + 2) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

/-- A reusable power comparison, independent of the window. All three estimates
hold beyond a single `Q` threshold depending only on `N`, not on `J`, `b` or `T`.
The last bound works for real cutoffs; it does not require primality. -/
theorem eventually_small_scale_gap (N : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {J b T : ℝ}, 1 ≤ J → 1 ≤ b →
      (5 / 576 : ℝ) * b * Q ^ (3 / 5 : ℝ) ≤ T → T ≤ Q ^ (J + 2) →
      b * Q ^ (1 / 2 : ℝ) ≤ T ∧ N ≤ T ∧
        max b ((2 * Q) ^ (1 / 3 : ℝ)) ≤ T ^ (1 - smallScaleEta J) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).eventually_ge_atTop (576 / 5),
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 15 : ℝ))).eventually_ge_atTop
      ((2 : ℝ) ^ (1 / 3 : ℝ)),
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).eventually_ge_atTop N]
    with Q hQ hc hcub hN
  intro J b T hJ hb hlo hhi
  have hQp := zero_lt_one.trans_le hQ
  have hbp := zero_lt_one.trans_le hb
  have hT : b * Q ^ (1 / 2 : ℝ) ≤ T := calc
    _ ≤ (b * Q ^ (1 / 2 : ℝ)) * ((5 / 576) * Q ^ (1 / 10 : ℝ)) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hc])
    _ = (5 / 576 : ℝ) * b * (Q ^ (1 / 2 : ℝ) * Q ^ (1 / 10 : ℝ)) := by ring
    _ = (5 / 576 : ℝ) * b * Q ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hQp]; norm_num
    _ ≤ T := hlo
  have hTp : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hη := (smallScaleEta_mem_Ioo hJ).1
  have hexp : (J + 2) * smallScaleEta J ≤ 1 / 10 := by
    rw [smallScaleEta, mul_one_div, div_le_iff₀ (by linarith : 0 < 20 * (J + 3))]
    linarith
  have hcost : T ^ smallScaleEta J ≤ Q ^ (1 / 10 : ℝ) := calc
    _ ≤ (Q ^ (J + 2)) ^ smallScaleEta J := Real.rpow_le_rpow hTp.le hhi hη.le
    _ = Q ^ ((J + 2) * smallScaleEta J) := (Real.rpow_mul hQp.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ hexp
  have hgap : b * Q ^ (2 / 5 : ℝ) ≤ T ^ (1 - smallScaleEta J) := by
    rw [Real.rpow_sub hTp, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos hTp _)]
    calc
      _ ≤ b * Q ^ (2 / 5 : ℝ) * Q ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = b * Q ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hQp]; norm_num
      _ ≤ T := hT
  have hcube : (2 * Q) ^ (1 / 3 : ℝ) ≤ Q ^ (2 / 5 : ℝ) := calc
    _ = (2 : ℝ) ^ (1 / 3 : ℝ) * Q ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hQp.le
    _ ≤ Q ^ (1 / 15 : ℝ) * Q ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right hcub (by positivity)
    _ = _ := by rw [← Real.rpow_add hQp]; norm_num
  refine ⟨hT, hN.trans ((le_mul_of_one_le_left (by positivity) hb).trans hT), (max_le ?_ ?_).trans hgap⟩
  · exact le_mul_of_one_le_right hbp.le (Real.one_le_rpow hQ (by norm_num))
  · exact hcube.trans (le_mul_of_one_le_left (by positivity) hb)

/-- Simultaneous geometry with real parameters, retaining the quantitative
lower bound `b * Q^(1/2) ≤ T` and the real maximum cutoff. -/
theorem eventually_small_graph_scale_real (N : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {J b a R z e s : ℝ}, 1 ≤ J → 1 ≤ b → b + |a| / R ≤ Q ^ J →
      z ∈ Ioc (b * R * Q / 4 - a) (b * R * Q / 2 - a) → b * R * Q / 32 ≤ |z| →
      e ∈ Icc 1 2 → s ∈ Icc 1 (Q ^ (2 / 5 : ℝ)) →
      let X := |z| / ((9 / 5) * R)
      let Y := (18 / 11) * X
      let T := X / (e * s)
      Y ≤ Q ^ (J + 2) ∧ b * Q ^ (1 / 2 : ℝ) ≤ T ∧ N ≤ T ∧
        max b ((2 * Q) ^ (1 / 3 : ℝ)) ≤ T ^ (1 - smallScaleEta J) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_small_scale_gap N] with Q hQ hgap
  intro J b a R z e s hJ hb hK hz hcut he hs
  obtain ⟨_, hlo, hTY, hY⟩ := small_graph_scale_bounds hQ (zero_lt_one.trans_le hb) hK hz hcut he hs
  exact ⟨hY, hgap hJ hb hlo (hTY.trans hY)⟩

/-- Simultaneous small-graph geometry for natural marks. To apply an eventual
rough-count estimate at `T`, use its `atTop` threshold as `N`. Both the neutral
mark `s = 1` and any prime mark up to `Q^(2/5)` are covered, with one and the
same threshold for all the graph data, either sign of `z`, and all `J ≥ 1`. -/
theorem eventually_small_graph_scale (N : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {J : ℝ} {b e s : ℕ} {a R z : ℝ},
      1 ≤ J → 0 < b → (b : ℝ) + |a| / R ≤ Q ^ J →
      z ∈ Ioc ((b : ℝ) * R * Q / 4 - a) ((b : ℝ) * R * Q / 2 - a) →
      (b : ℝ) * R * Q / 32 ≤ |z| → (e = 1 ∨ e = 2) → 1 ≤ s → (s : ℝ) ≤ Q ^ (2 / 5 : ℝ) →
      let X := |z| / ((9 / 5) * R)
      let Y := (18 / 11) * X
      let T := X / ((e : ℝ) * s)
      Y ≤ Q ^ (J + 2) ∧ N ≤ T ∧
        ∀ p : ℕ, (p ≤ b ∨ (p : ℝ) ≤ (2 * Q) ^ (1 / 3 : ℝ)) →
          (p : ℝ) ≤ T ^ (1 - smallScaleEta J) := by
  filter_upwards [eventually_small_graph_scale_real N] with Q hscale
  intro J b e s a R z hJ hb hK hz hcut he hs hsQ
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have he' : (e : ℝ) ∈ Icc 1 2 := by rcases he with rfl | rfl <;> norm_num
  have hs' : (s : ℝ) ∈ Icc 1 (Q ^ (2 / 5 : ℝ)) := ⟨by exact_mod_cast hs, hsQ⟩
  obtain ⟨hY, _, hN, hmax⟩ := hscale hJ hb' hK hz hcut he' hs'
  refine ⟨hY, hN, fun p hp => le_trans ?_ hmax⟩
  rcases hp with hp | hp
  · exact le_max_of_le_left (by exact_mod_cast hp)
  · exact le_max_of_le_right hp

end Erdos970.MarkedSmall
