import FormalConjecturesUtil

/-!
# Original-degree bin losses in the star-wire trace test

`n` is the original order, `E` the original atom count, and `S` the auxiliary order
(e.g. `Nat.card X + Nat.card Y`). In the power tests take `R` to be the squared
normalized density `Ebin ^ 2 / (LX * RY)`, with real arithmetic. `D₁, D₂` are upper
endpoints of the two original-degree bins, not degrees after restriction.

The eventual thresholds are uniform in the entire finite bin at a given order.
All log powers are natural powers; the negative powers of `n` are real powers.
-/

open Filter Topology

namespace Erdos713.BinScalars

private lemma binLog_le {E n p : ℕ} (hn : 2 ≤ n) (hE : E ≤ n ^ p) :
    1 + (Nat.log 2 E : ℝ) ≤ ((p : ℝ) + 1) / Real.log 2 * Real.log n := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone : 1 ≤ Real.log n / Real.log 2 := by
    apply (le_div_iff₀ h₂).2
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog : (Nat.log 2 E : ℝ) ≤ (p : ℝ) * Real.log n / Real.log 2 := by
    refine (Nat.cast_le.mpr (Nat.log_mono_right hE)).trans ?_
    simpa only [Nat.cast_ofNat, Nat.cast_pow, Real.logb, Real.log_pow] using
      Real.natLog_le_logb (n ^ p) 2
  calc
    _ ≤ Real.log n / Real.log 2 + (p : ℝ) * Real.log n / Real.log 2 := add_le_add hone hlog
    _ = _ := by ring

/-- Any strict gap in the real exponents pays for any fixed power of the number
of bins. In particular, `a = 6 / j ≤ 0.006` when `1000 ≤ j`. The edge count need
only be eventually polynomially bounded, not monotone. -/
theorem tendsto_bin_loss {p : ℕ} {E : ℕ → ℕ} (hE : ∀ᶠ n in atTop, E n ≤ n ^ p)
    (k : ℕ) (C : ℝ) {a η : ℝ} (hgap : a < η) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ a * (n : ℝ) ^ (-η) *
      (1 + (Nat.log 2 (E n) : ℝ)) ^ k) atTop (𝓝 0) := by
  let c := ((p : ℝ) + 1) / Real.log 2
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n ^ k / (n : ℝ) ^ (η - a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hgap)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hbin : Tendsto (fun n : ℕ ↦ (1 + (Nat.log 2 (E n) : ℝ)) ^ k / (n : ℝ) ^ (η - a))
      atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n ↦ by positivity) _
      (show Tendsto (fun n : ℕ ↦ c ^ k * (Real.log n ^ k / (n : ℝ) ^ (η - a)))
        atTop (𝓝 0) by simpa using hlog.const_mul (c ^ k))
    filter_upwards [hE, eventually_ge_atTop 2] with n he hn
    rw [← mul_div_assoc, ← mul_pow]
    gcongr
    exact binLog_le hn he
  apply (show Tendsto (fun n : ℕ ↦ C * ((1 + (Nat.log 2 (E n) : ℝ)) ^ k /
    (n : ℝ) ^ (η - a))) atTop (𝓝 0) by simpa using hbin.const_mul C).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, neg_sub, Real.rpow_sub hx, Real.rpow_neg hx.le]
  ring

/-- The strict scalar comparison used between a lower trace bound `R^j` and
an upper trace bound `S * B^j`. The constant `C` can include the fixed walk and
tag constants. Take `B` equal to the stated envelope, or use a smaller actual
nonnegative trace coefficient. Only `δ > 0` is needed. -/
theorem eventually_bin_power_lt (p : ℕ) {j : ℕ} (hj : 1000 ≤ j) {δ η C : ℝ}
    (hδ : 0 < δ) (hη : 0.01 ≤ η) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {E S : ℕ} {D₁ D₂ B R : ℝ}, E ≤ n ^ p → S ≤ n ^ 6 →
      0 < D₁ → 0 < D₂ → 0 ≤ B → B ≤ C * D₁ * D₂ * (n : ℝ) ^ (-η) →
      δ ^ 2 * D₁ * D₂ / (64 * (1 + (Nat.log 2 E : ℝ)) ^ 4) ≤ R → (S : ℝ) * B ^ j < R ^ j := by
  have hjr : (1000 : ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : 0 < (j : ℝ) := by linarith
  have hgap : 6 / (j : ℝ) < η := lt_of_lt_of_le ((div_lt_iff₀ hjpos).2 (by linarith)) hη
  have hlim := tendsto_bin_loss (E := fun n ↦ n ^ p) (p := p) (.of_forall fun _ ↦ le_rfl)
    4 C hgap
  filter_upwards [hlim.eventually_lt_const (show 0 < δ ^ 2 / 64 by positivity)] with n hn
  intro E S D₁ D₂ B R he hs h₁ h₂ hB₀ hB hR
  let M : ℝ := 1 + (Nat.log 2 E : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hm : C * (n : ℝ) ^ (6 / (j : ℝ)) * (n : ℝ) ^ (-η) * M ^ 4 < δ ^ 2 / 64 := by
    refine lt_of_le_of_lt ?_ hn
    dsimp [M]
    gcongr
  have hroot : (n : ℝ) ^ (6 / (j : ℝ)) * B < R := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hB (by positivity)) ?_
    apply lt_of_lt_of_le _ hR
    apply (lt_div_iff₀ (show 0 < 64 * M ^ 4 by positivity)).2
    calc
      _ = (C * (n : ℝ) ^ (6 / (j : ℝ)) * (n : ℝ) ^ (-η) * M ^ 4) * (64 * D₁ * D₂) := by ring
      _ < δ ^ 2 / 64 * (64 * D₁ * D₂) := mul_lt_mul_of_pos_right hm (by positivity)
      _ = _ := by ring
  have hpow : ((n : ℝ) ^ (6 / (j : ℝ))) ^ j = (n : ℝ) ^ 6 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_mul_cancel₀ _ hjpos.ne']
    norm_num
  calc
    _ ≤ (n : ℝ) ^ 6 * B ^ j := by
      gcongr
      exact_mod_cast hs
    _ = ((n : ℝ) ^ (6 / (j : ℝ)) * B) ^ j := by rw [mul_pow, hpow]
    _ < R ^ j := pow_lt_pow_left₀ hroot (by positivity) (by omega)

/-- Mixed incoming loads. `aᵢ` is an absolute count: its required comparison
`n^0.012 * aᵢ ≤ L * Dᵢ` allows polylog losses in the lower bound for the original
degree. The relative summand can lose the same log power (e.g. `k = 2`). The gap
`0.012 - 0.01` absorbs both losses. For `S ≤ n^4` the trace comparison even
tolerates an extra factor `n^2` on the powered side. -/
theorem eventually_mixed_power_lt (p k : ℕ) (K : ℝ) {j : ℕ} (hj : 1000 ≤ j) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let L := K * (1 + (Nat.log 2 n : ℝ)) ^ k
      ∀ {E S : ℕ} {D₁ D₂ a₁ a₂ t₁ t₂ R : ℝ},
        E ≤ n ^ p → S ≤ n ^ 4 → 0 < D₁ → 0 < D₂ → 0 ≤ t₁ → 0 ≤ t₂ →
        (n : ℝ) ^ (0.012 : ℝ) * a₁ ≤ L * D₁ → (n : ℝ) ^ (0.012 : ℝ) * a₂ ≤ L * D₂ →
        t₁ ≤ a₁ + L * (n : ℝ) ^ (-0.012 : ℝ) * D₁ → t₂ ≤ a₂ + L * (n : ℝ) ^ (-0.012 : ℝ) * D₂ →
        δ ^ 2 * D₁ * D₂ / (64 * (1 + (Nat.log 2 E : ℝ)) ^ 4) ≤ R →
        (n : ℝ) ^ 2 * (S : ℝ) * (C * max (D₁ * t₂) (D₂ * t₁)) ^ j < R ^ j := by
  have hlim := tendsto_bin_loss (p := 1) (E := fun n ↦ n) (.of_forall fun n ↦ by simp)
    k (2 * K) (a := 0.01) (η := 0.012) (by norm_num)
  filter_upwards [eventually_bin_power_lt p hj hδ (η := 0.01) le_rfl hC,
    hlim.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with n hpower hlog hn
  intro L E S D₁ D₂ a₁ a₂ t₁ t₂ R he hs h₁ h₂ ht₁0 ht₂0 ha₁ ha₂ ht₁ ht₂ hR
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrel : 2 * L * (n : ℝ) ^ (-0.012 : ℝ) ≤ (n : ℝ) ^ (-0.01 : ℝ) := by
    rw [Real.rpow_neg hx.le (0.01 : ℝ), ← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).2
    calc
      _ = 2 * K * (n : ℝ) ^ (0.01 : ℝ) * (n : ℝ) ^ (-0.012 : ℝ) *
          (1 + (Nat.log 2 n : ℝ)) ^ k := by dsimp [L]; ring
      _ ≤ 1 := hlog.le
  have cap {D a t : ℝ} (hD : 0 ≤ D) (ha : (n : ℝ) ^ (0.012 : ℝ) * a ≤ L * D)
      (ht : t ≤ a + L * (n : ℝ) ^ (-0.012 : ℝ) * D) : t ≤ (n : ℝ) ^ (-0.01 : ℝ) * D := by
    have ha' : a ≤ L * D / (n : ℝ) ^ (0.012 : ℝ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).2 (by rwa [mul_comm a])
    calc
      t ≤ L * D / (n : ℝ) ^ (0.012 : ℝ) + L * (n : ℝ) ^ (-0.012 : ℝ) * D :=
        ht.trans (add_le_add_left ha' _)
      _ = (2 * L * (n : ℝ) ^ (-0.012 : ℝ)) * D := by rw [Real.rpow_neg hx.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrel hD
  have hcross : max (D₁ * t₂) (D₂ * t₁) ≤ D₁ * D₂ * (n : ℝ) ^ (-0.01 : ℝ) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using max_le_max
      (mul_le_mul_of_nonneg_left (cap h₂.le ha₂ ht₂) h₁.le)
      (mul_le_mul_of_nonneg_left (cap h₁.le ha₁ ht₁) h₂.le)
  have hs' : n ^ 2 * S ≤ n ^ 6 := calc
    _ ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_left _ hs
    _ = n ^ 6 := by ring
  have hB : C * max (D₁ * t₂) (D₂ * t₁) ≤ C * D₁ * D₂ * (n : ℝ) ^ (-0.01 : ℝ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcross hC
  simpa only [Nat.cast_mul, Nat.cast_pow] using hpower he hs' h₁ h₂ (by positivity) hB hR

end Erdos713.BinScalars
