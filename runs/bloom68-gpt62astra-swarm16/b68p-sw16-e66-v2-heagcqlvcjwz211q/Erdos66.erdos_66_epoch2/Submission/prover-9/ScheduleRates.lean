import Submission.Schedule

/-! Uniform cut estimates for blocks close on the log scale. -/

namespace Erdos66.Schedule.Geometry

open Filter

variable {C : ℝ} (G : Geometry C)

/-- The log-closeness condition puts the low cut strictly past `j / 2`, and
`i` belongs to the current or preceding epoch. -/
theorem nearby_of_log_close (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j) :
    ∀ᶠ j in atTop, ∀ i ≤ j, (1 - 4 * G.κ j) * G.L j ≤ G.L i →
      j / 2 < G.lo i ∧ G.e j ≤ G.e i + 1 := by
  filter_upwards [G.nearby hC hB,
    (G.rate_tendsto (s := 3/4) (by norm_num)).eventually_le_const (by norm_num : (0:ℝ) < 1/5)]
    with j hnear hk
  intro i hij hlog
  apply hnear i hij
  have hm := G.rate_antitone_exp (by norm_num : (3/4:ℝ) ≤ 1) j
  have hsmall : 1 / (G.e j + 1 : ℝ) ≤ 1 - 4 * G.κ j := by
    rw [G.e_rate_one] at hm
    linarith only [hm, hk]
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (G.e j + 1 : ℝ))]
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using
    (mul_le_mul_of_nonneg_right hsmall (G.L_nonneg j)).trans hlog

/-- For epochs at most one apart, the ratio of rates of exponent `s ≤ 1`
is at most the ratio of the shifted epochs themselves. -/
private lemma rate_le_of_close_epochs {i j : ℕ} (hij : i ≤ j) (he : G.e j ≤ G.e i + 1)
    {s : ℝ} (hs : s ≤ 1) : G.rate s i ≤ (1 + G.rate 1 i) * G.rate s j := by
  let m := (G.e j : ℝ) + 1
  let n := (G.e i : ℝ) + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hnm : n ≤ m := by dsimp [n, m]; exact_mod_cast Nat.succ_le_succ (G.mono_e hij)
  have hmn : m ≤ n + 1 := by dsimp [n, m]; exact_mod_cast Nat.succ_le_succ he
  apply (div_le_iff₀ (G.rate_pos s j)).mp
  calc
    G.rate s i / G.rate s j = (m / n) ^ s := by
      change n ^ (-s) / m ^ (-s) = (m / n) ^ s
      rw [Real.rpow_neg hn.le, Real.rpow_neg hm.le, inv_div_inv, Real.div_rpow hm.le hn.le]
    _ ≤ m / n := Real.rpow_le_self_of_one_le ((one_le_div hn).mpr hnm) hs
    _ ≤ 1 + G.rate 1 i := by
      rw [G.e_rate_one]; change m / n ≤ 1 + 1 / n
      rwa [div_le_iff₀ hn, add_mul, one_mul, one_div_mul_cancel hn.ne']

/-- After division by `β`, both error terms still tend to zero. -/
private lemma cut_error_le_beta :
    ∀ᶠ j in atTop, (8*C + 2) * G.rate 1 j + 4 * G.κ j ≤ G.β j := by
  have hs : Tendsto (fun j ↦ (8*C + 2) * G.rate (1 - 1/2) j + 4 * G.rate (3/4 - 1/2) j)
      atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      ((G.rate_tendsto (s := 1 - 1/2) (by norm_num)).const_mul (8*C + 2)).add
        ((G.rate_tendsto (s := 3/4 - 1/2) (by norm_num)).const_mul 4)
  filter_upwards [hs.eventually_le_const zero_lt_one] with j hj
  apply (div_le_one (G.rate_pos (1/2) j)).mp
  rw [add_div, mul_div_assoc, mul_div_assoc, G.rate_ratio, G.rate_ratio]
  exact hj

/-- Uniformly over log-close earlier blocks, the low cut is within relative
`z` of `f j * L j`, and the high cut has deficit between `β j` and `2 * β j`
as a fraction of `L j`. -/
theorem nearby_cut_rates (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {z : ℝ} (hz : 0 < z) :
    ∀ᶠ j in atTop, ∀ i ≤ j, (1 - 4 * G.κ j) * G.L j ≤ G.L i →
      (1 - z) * G.f j * G.L j ≤ G.L (G.lo i) ∧
      G.L (G.lo i) ≤ (1 + z) * G.f j * G.L j ∧
      (1 - 2 * G.β j) * G.L j ≤ G.L (G.hi i) ∧
      G.L (G.hi i) ≤ (1 - G.β j) * G.L j := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (G.both_brackets hC hB)
  filter_upwards [G.nearby_of_log_close hC hB, eventually_ge_atTop (2*K), G.cut_error_le_beta,
    (G.rate_tendsto (s := 1/2) (by norm_num)).eventually_le_const hz] with j hnear hj herr hbz
  intro i hij hlog
  obtain ⟨hhalf, he⟩ := hnear i hij hlog
  have hlo_i : G.lo i ≤ i := (G.lo_le_hi i).trans (G.hi_le i)
  obtain ⟨_, _, hlo, hlo', hhi, hhi'⟩ := hK i (by omega)
  have hrate {s : ℝ} (hs : s ≤ 1) := G.rate_le_of_close_epochs hij he hs
  have ha₀ := (G.rate_pos 1 i).le
  have hf₀ := (G.rate_pos (1/4) j).le
  have hk₀ := (G.rate_pos (3/4) j).le
  have hb₁ (k : ℕ) : G.β k ≤ 1 := G.rate_le_one (by norm_num) k
  have ha : G.rate 1 i ≤ 2 * G.rate 1 j :=
    (hrate (s := 1) le_rfl).trans (mul_le_mul_of_nonneg_right
      (by linarith only [G.rate_le_one (s := 1) zero_le_one i]) (G.rate_pos 1 j).le)
  -- The step loss, epoch change, and log displacement together cost at most `β j`.
  let u := 4 * C * G.rate 1 i
  have hu : u = 4*C / (G.e i + 1 : ℝ) := by simp only [u, G.e_rate_one, mul_one_div]
  rw [← hu] at hlo' hhi'
  have hu₀ : 0 ≤ u := mul_nonneg (by positivity) ha₀
  have htotal : u + G.rate 1 i + 4 * G.κ j ≤ G.β j := calc
    _ = (4*C + 1) * G.rate 1 i + 4 * G.κ j := by dsimp only [u]; ring
    _ ≤ (4*C + 1) * (2 * G.rate 1 j) + 4 * G.κ j :=
      add_le_add_left (mul_le_mul_of_nonneg_left ha (by positivity)) _
    _ = (8*C + 2) * G.rate 1 j + 4 * G.κ j := by ring
    _ ≤ _ := herr
  have hLij := G.strictMono_L.monotone hij
  -- Transport a lower bracket at `i` back to the log scale at `j`.
  have lower {a t r : ℝ} (hcoef : (1+u)*a ≤ t*(1-4*G.κ j)) (ht : 0 ≤ t)
      (hbr : t * G.L i ≤ (1+u)*r) : a * G.L j ≤ r := by
    apply (mul_le_mul_iff_right₀ (by linarith only [hu₀] : 0 < 1+u)).mp
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hcoef (G.L_nonneg j)).trans (by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hlog ht).trans hbr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfij : G.f j ≤ G.f i := G.rate_antitone (by norm_num) hij
    refine lower (t := G.f j) ?_ hf₀ ((mul_le_mul_of_nonneg_right hfij (G.L_nonneg i)).trans hlo')
    rw [← mul_assoc, mul_comm (G.f j)]
    apply mul_le_mul_of_nonneg_right _ hf₀
    linarith only [htotal.trans hbz, ha₀, mul_nonneg hu₀ hz.le]
  · have hai : G.rate 1 i ≤ z := by linarith only [htotal.trans hbz, hu₀, hk₀]
    have hfi := (hrate (s := 1/4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right hai 1) hf₀)
    exact hlo.trans (mul_le_mul hfi hLij (G.L_nonneg i) ((G.rate_pos (1/4) i).le.trans hfi))
  · have hbi : G.β i ≤ G.β j + G.rate 1 i := by
      linarith only [hrate (s := 1/2) (by norm_num), mul_le_of_le_one_right ha₀ (hb₁ j)]
    refine lower (t := 1 - G.β i) ?_ (sub_nonneg.mpr (hb₁ i)) hhi'
    linarith only [htotal, hbi, mul_nonneg hu₀ (G.rate_pos (1/2) j).le,
      mul_nonneg (G.rate_pos (1/2) i).le hk₀]
  · have hbij : G.β j ≤ G.β i := G.rate_antitone (by norm_num) hij
    exact hhi.trans (mul_le_mul (sub_le_sub_left hbij 1) hLij (G.L_nonneg i) (sub_nonneg.mpr (hb₁ j)))

end Erdos66.Schedule.Geometry
