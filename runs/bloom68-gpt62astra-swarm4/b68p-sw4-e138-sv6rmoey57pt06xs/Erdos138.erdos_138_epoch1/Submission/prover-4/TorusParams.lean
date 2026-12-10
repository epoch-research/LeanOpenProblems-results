import FormalConjecturesUtil

/-!
# Integer parameters for the torus construction in Erdős problem 138

`paramH`, `paramq`, `paramQ`, `paramR`, `paramM`, and `paramN` are natural numbers.
In particular the quotients in the exponents of `paramQ` and `paramR` are *natural*
quotients. The rate statements take natural logarithms only after casting to `ℝ`.
-/

namespace Torus138

open Filter Topology

/-- Ambient interval size. -/
def paramN (b k : ℕ) : ℕ := b ^ k

/-- A convenient radix growth constant for base `b`. -/
def paramG (b : ℕ) : ℕ := b + 3

/-- Small-track cutoff. -/
def paramH (k : ℕ) : ℕ := Nat.sqrt k

/-- Common multiple of all positive denominators up to the cutoff. -/
def paramq (k : ℕ) : ℕ := (paramH k).factorial

/-- Coarse cell denominator. -/
def paramQ (K D k : ℕ) : ℕ := paramq k * 2 ^ (k / (K * D))

/-- Radix, with upward rounding to ensure sufficient period. -/
def paramR (G D k : ℕ) : ℕ := 2 ^ (G * k / D + 1)

/-- Radix period. -/
def paramM (G D k : ℕ) : ℕ := paramR G D k ^ D

theorem paramH_pos {k : ℕ} (hk : 0 < k) : 0 < paramH k := Nat.sqrt_pos.2 hk

theorem paramH_lt {k : ℕ} (hk : 1 < k) : paramH k < k := Nat.sqrt_lt_self hk

theorem paramq_pos (k : ℕ) : 0 < paramq k := Nat.factorial_pos _

theorem dvd_paramq {k h : ℕ} (hh : 0 < h) (hle : h ≤ paramH k) : h ∣ paramq k :=
  Nat.dvd_factorial hh hle

theorem paramq_dvd_paramQ (K D k : ℕ) : paramq k ∣ paramQ K D k := dvd_mul_right _ _

theorem paramQ_pos (K D k : ℕ) : 0 < paramQ K D k :=
  Nat.mul_pos (paramq_pos k) (by positivity)

theorem two_le_paramR (G D k : ℕ) : 2 ≤ paramR G D k := by
  change 2 ^ 1 ≤ (2 : ℕ) ^ (G * k / D + 1)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ _)

theorem paramM_pos (G D k : ℕ) : 0 < paramM G D k :=
  pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (two_le_paramR G D k)) _

/-- The cutoff itself tends to infinity (before casting). -/
theorem tendsto_paramH : Tendsto paramH atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n ^ 2)).mono fun _ hk => Nat.le_sqrt'.2 hk

theorem tendsto_real_paramH : Tendsto (fun k => (paramH k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_paramH

/-- `log k = o(H)`: using the integer square root instead of `√k` does not affect the limit. -/
theorem tendsto_log_div_paramH :
    Tendsto (fun k : ℕ => Real.log k / paramH k) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hf : Tendsto (fun k : ℕ => (paramH k : ℝ) / Real.sqrt k) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.nat_floor_real_sqrt_eq_nat_sqrt, paramH] using
      tendsto_nat_floor_div_atTop.comp hs
  have hl : Tendsto (fun k : ℕ => Real.log k / Real.sqrt k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := hl.div hf one_ne_zero
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hk)).ne' _ _

/-- A version directly usable for lower bounds on the cutoff in terms of `log k`. -/
theorem tendsto_paramH_div_log :
    Tendsto (fun k : ℕ => (paramH k : ℝ) / Real.log k) atTop atTop := by
  have h : Tendsto (fun k : ℕ => Real.log k / paramH k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_log_div_paramH, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with k hk
    exact div_pos (Real.log_pos (by exact_mod_cast hk))
      (Nat.cast_pos.2 (paramH_pos (by omega)))
  exact (tendsto_inv_nhdsGT_zero.comp h).congr fun _ => inv_div _ _

/-- The cost of taking a whole factorial at the cutoff remains subexponential in `k`. -/
theorem tendsto_log_paramq_div :
    Tendsto (fun k : ℕ => Real.log (paramq k) / k) atTop (𝓝 0) := by
  -- `log(H!)/k ≤ H log(H)/k ≤ log(H)/H` by `H² ≤ k`.
  have hu : Tendsto (fun k => Real.log (paramH k) / paramH k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_real_paramH
  refine squeeze_zero' (.of_forall fun k => div_nonneg (Real.log_natCast_nonneg _) k.cast_nonneg)
    ?_ hu
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hl : Real.log (paramq k) ≤ Real.log ((paramH k : ℝ) ^ paramH k) :=
    Real.log_le_log (Nat.cast_pos.2 (paramq_pos k)) (by exact_mod_cast Nat.factorial_le_pow _)
  rw [Real.log_pow] at hl
  rw [div_le_div_iff₀ (Nat.cast_pos.2 hk) (Nat.cast_pos.2 (paramH_pos hk))]
  calc
    Real.log (paramq k) * paramH k ≤ ((paramH k : ℝ) * Real.log (paramH k)) * paramH k := by
      gcongr
    _ = Real.log (paramH k) * (paramH k : ℝ) ^ 2 := by ring
    _ ≤ Real.log (paramH k) * k := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.sqrt_le' k) (Real.log_natCast_nonneg _)

/-- At any diverging scale `u`, an exponential penalty of rate `c` absorbs a positive
factor of strictly smaller log-rate `a`. -/
theorem tendsto_mul_exp_neg_of_logRate {f u : ℕ → ℝ} {a c : ℝ}
    (hf : ∀ᶠ k in atTop, 0 < f k) (hu : Tendsto u atTop atTop)
    (hrate : Tendsto (fun k => Real.log (f k) / u k) atTop (𝓝 a)) (hac : a < c) :
    Tendsto (fun k => f k * Real.exp (-c * u k)) atTop (𝓝 0) := by
  have h := (hrate.sub_const c).neg_mul_atTop (sub_neg.2 hac) hu
  refine (Real.tendsto_exp_atBot.comp h).congr' ?_
  filter_upwards [hf, hu.eventually_gt_atTop 0] with k hfk huk
  change Real.exp ((Real.log (f k) / u k - c) * u k) = _
  rw [sub_mul, div_mul_cancel₀ _ huk.ne', Real.exp_sub, Real.exp_log hfk, neg_mul,
    Real.exp_neg, div_eq_mul_inv]

/-- Every fixed polynomial cost is absorbed by a positive exponential penalty in `H`. -/
theorem tendsto_pow_mul_exp_neg_paramH (t : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ t * Real.exp (-c * paramH k)) atTop (𝓝 0) := by
  apply tendsto_mul_exp_neg_of_logRate (a := 0) _ tendsto_real_paramH _ hc
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk using pow_pos (Nat.cast_pos.2 hk) _
  · simpa only [Real.log_pow, mul_div_assoc, mul_zero] using
      tendsto_log_div_paramH.const_mul (t : ℝ)

/-- After normalization, the error of natural division is negligible. This even holds
at `D = 0`, with the usual totalized division on both sides. -/
theorem tendsto_nat_mul_div_ratio (A D : ℕ) :
    Tendsto (fun k : ℕ => ((A * k / D : ℕ) : ℝ) / k) atTop (𝓝 ((A : ℝ) / D)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (a := (A : ℝ) / D) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr fun k => ?_
  change (⌊(A : ℝ) / D * k⌋₊ : ℝ) / k = _
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]

/-- Logarithmic growth rate of the cell denominator. -/
theorem tendsto_log_paramQ_div (K D : ℕ) :
    Tendsto (fun k : ℕ => Real.log (paramQ K D k) / k) atTop
      (𝓝 (Real.log 2 / ((K : ℝ) * D))) := by
  have h := tendsto_nat_mul_div_ratio 1 (K * D)
  simp only [one_mul, Nat.cast_one, Nat.cast_mul] at h
  have hr : 0 + 1 / ((K : ℝ) * D) * Real.log 2 = Real.log 2 / ((K : ℝ) * D) := by ring
  rw [← hr]
  refine (tendsto_log_paramq_div.add (h.mul_const (Real.log 2))).congr fun k => ?_
  simp only [paramQ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (Nat.cast_ne_zero.mpr (paramq_pos k).ne')
      (pow_ne_zero (k / (K * D)) (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow]
  ring

/-- Logarithmic growth rate of the number of coarse cells. -/
theorem tendsto_log_paramQ_pow_div (K : ℕ) {D : ℕ} (hD : 0 < D) :
    Tendsto (fun k : ℕ => Real.log ((paramQ K D k : ℝ) ^ D) / k) atTop
      (𝓝 (Real.log 2 / K)) := by
  have hr : (D : ℝ) * (Real.log 2 / ((K : ℝ) * D)) = Real.log 2 / K := by
    rw [← div_div, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hD.ne')]
  rw [← hr]
  simpa only [Real.log_pow, mul_div_assoc] using (tendsto_log_paramQ_div K D).const_mul (D : ℝ)

/-- Logarithmic growth rate of the radix. -/
theorem tendsto_log_paramR_div (G D : ℕ) :
    Tendsto (fun k : ℕ => Real.log (paramR G D k) / k) atTop
      (𝓝 ((G : ℝ) * Real.log 2 / D)) := by
  have h := ((tendsto_nat_mul_div_ratio G D).add
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).mul_const (Real.log 2)
  have hr : ((G : ℝ) / D + 0) * Real.log 2 = (G : ℝ) * Real.log 2 / D := by ring
  rw [← hr]
  refine h.congr fun k => ?_
  simp only [paramR, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
  ring

/-- Logarithmic growth rate of the period. -/
theorem tendsto_log_paramM_div (G : ℕ) {D : ℕ} (hD : 0 < D) :
    Tendsto (fun k : ℕ => Real.log (paramM G D k) / k) atTop (𝓝 ((G : ℝ) * Real.log 2)) := by
  have hr : (D : ℝ) * ((G : ℝ) * Real.log 2 / D) = (G : ℝ) * Real.log 2 := by
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hD.ne')]
  rw [← hr]
  simpa only [paramM, Nat.cast_pow, Real.log_pow, mul_div_assoc] using
    (tendsto_log_paramR_div G D).const_mul (D : ℝ)

theorem tendsto_log_paramN_div (b : ℕ) :
    Tendsto (fun k : ℕ => Real.log (paramN b k) / k) atTop (𝓝 (Real.log b)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp only [paramN, Nat.cast_pow, Real.log_pow]
  field_simp [Nat.cast_ne_zero.mpr hk.ne']

/-- Convert a strict gap in log-rates into an eventual exponential upper bound. -/
theorem eventually_lt_exp_of_logRate {f : ℕ → ℝ} {a c : ℝ}
    (hf : ∀ᶠ k in atTop, 0 < f k) (hrate : Tendsto (fun k => Real.log (f k) / k) atTop (𝓝 a))
    (hac : a < c) : ∀ᶠ k in atTop, f k < Real.exp (c * k) := by
  filter_upwards [hf, hrate.eventually_lt_const hac, eventually_gt_atTop (0 : ℕ)] with k hk ht hk₀
  exact (Real.log_lt_iff_lt_exp hk).mp ((div_lt_iff₀ (Nat.cast_pos.mpr hk₀)).mp ht)

/-- Convert a strict gap in log-rates into an eventual exponential lower bound. -/
theorem eventually_exp_lt_of_logRate {f : ℕ → ℝ} {a c : ℝ}
    (hf : ∀ᶠ k in atTop, 0 < f k) (hrate : Tendsto (fun k => Real.log (f k) / k) atTop (𝓝 a))
    (hca : c < a) : ∀ᶠ k : ℕ in atTop, Real.exp (c * k) < f k := by
  filter_upwards [hf, hrate.eventually_const_lt hca, eventually_gt_atTop (0 : ℕ)] with k hk ht hk₀
  exact (Real.lt_log_iff_exp_lt hk).mp ((lt_div_iff₀ (Nat.cast_pos.mpr hk₀)).mp ht)

/-- A budget allowing an arbitrary fixed polynomial and an arbitrary fixed power of a
factor whose log-rate is known. In particular the polynomial exponent costs no linear rate. -/
theorem tendsto_pow_mul_pow_mul_exp_neg_of_logRate (t s : ℕ) {f : ℕ → ℝ} {a c : ℝ}
    (hf : ∀ᶠ k in atTop, 0 < f k) (hrate : Tendsto (fun k => Real.log (f k) / k) atTop (𝓝 a))
    (hgap : (s : ℝ) * a < c) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ t * (f k) ^ s * Real.exp (-c * k)) atTop (𝓝 0) := by
  apply tendsto_mul_exp_neg_of_logRate _ (tendsto_natCast_atTop_atTop (R := ℝ)) _ hgap
  · filter_upwards [hf, eventually_gt_atTop (0 : ℕ)] with k hk hk₀
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hk₀) _) (pow_pos hk _)
  · have hpoly : Tendsto (fun k : ℕ => Real.log k / k) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h := (hpoly.const_mul (t : ℝ)).add (hrate.const_mul (s : ℝ))
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [hf, eventually_gt_atTop (0 : ℕ)] with k hk hk₀
    rw [Real.log_mul (pow_ne_zero t (Nat.cast_ne_zero.mpr hk₀.ne')) (pow_ne_zero s hk.ne'),
      Real.log_pow, Real.log_pow, add_div, mul_div_assoc, mul_div_assoc]

/-- Compare two positive factors with separated log-rates, even after a polynomial loss. -/
theorem tendsto_pow_mul_div_of_logRate (t : ℕ) {f g : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ k in atTop, 0 < f k) (hg : ∀ᶠ k in atTop, 0 < g k)
    (hrf : Tendsto (fun k => Real.log (f k) / k) atTop (𝓝 a))
    (hrg : Tendsto (fun k => Real.log (g k) / k) atTop (𝓝 b)) (hab : a < b) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ t * f k / g k) atTop (𝓝 0) := by
  have hp : ∀ᶠ k in atTop, 0 < f k / g k := hf.mp (hg.mono fun k h₂ h₁ => div_pos h₁ h₂)
  have hr : Tendsto (fun k : ℕ => Real.log (f k / g k) / k) atTop (𝓝 (a - b)) := by
    refine (hrf.sub hrg).congr' ?_
    filter_upwards [hf, hg] with k h₁ h₂ using by rw [Real.log_div h₁.ne' h₂.ne', sub_div]
  simpa only [pow_one, neg_zero, zero_mul, Real.exp_zero, mul_one, mul_div_assoc] using
    tendsto_pow_mul_pow_mul_exp_neg_of_logRate t 1 hp hr (c := 0) (by simpa using sub_neg.mpr hab)

/-- A typical coarse-word budget: `Q^D` times a polynomial is absorbed at every rate
strictly above `log 2 / K`. -/
theorem tendsto_pow_mul_paramQ_pow_mul_exp_neg (t K : ℕ) {D : ℕ} (hD : 0 < D) {c : ℝ}
    (hc : Real.log 2 / K < c) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ t * (paramQ K D k : ℝ) ^ D * Real.exp (-c * k))
      atTop (𝓝 0) := by
  have hp : ∀ᶠ k in atTop, (0 : ℝ) < (paramQ K D k : ℝ) ^ D :=
    .of_forall fun k => pow_pos (Nat.cast_pos.mpr (paramQ_pos K D k)) _
  simpa only [pow_one] using tendsto_pow_mul_pow_mul_exp_neg_of_logRate t 1 hp
    (tendsto_log_paramQ_pow_div K hD) (c := c) (by simpa using hc)

/-- An analogous polynomial-times-radix-power budget. -/
theorem tendsto_pow_mul_paramR_pow_mul_exp_neg (t s G D : ℕ) {c : ℝ}
    (hc : (s : ℝ) * ((G : ℝ) * Real.log 2 / D) < c) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ t * (paramR G D k : ℝ) ^ s * Real.exp (-c * k))
      atTop (𝓝 0) :=
  tendsto_pow_mul_pow_mul_exp_neg_of_logRate t s
    (.of_forall fun k => Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_paramR G D k)))
    (tendsto_log_paramR_div G D) hc

/-- In particular `k q / Q → 0`; this permits any fixed constant in the no-wrap bound. -/
theorem tendsto_mul_paramq_div_paramQ {K D : ℕ} (hK : 0 < K) (hD : 0 < D) :
    Tendsto (fun k : ℕ => (k : ℝ) * paramq k / paramQ K D k) atTop (𝓝 0) := by
  have hc : 0 < Real.log 2 / ((K : ℝ) * D) :=
    div_pos (Real.log_pos (by norm_num)) (mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hD))
  simpa only [pow_one] using tendsto_pow_mul_div_of_logRate 1
    (.of_forall fun k => Nat.cast_pos.mpr (paramq_pos k))
    (.of_forall fun k => Nat.cast_pos.mpr (paramQ_pos K D k))
    tendsto_log_paramq_div (tendsto_log_paramQ_div K D) hc

theorem eventually_two_mul_mul_paramq_lt_paramQ {K D : ℕ} (hK : 0 < K) (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, 2 * k * paramq k < paramQ K D k := by
  filter_upwards [(tendsto_mul_paramq_div_paramQ hK hD).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
  have h := (div_lt_iff₀ (Nat.cast_pos.mpr (paramQ_pos K D k))).mp hk
  have hr : 2 * (k : ℝ) * paramq k < paramQ K D k := by linarith
  exact_mod_cast hr

theorem lt_two_pow_paramG_sub_one (b : ℕ) : b < 2 ^ (paramG b - 1) :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold paramG; omega))

/-- The period bound is pointwise, not just eventual. -/
theorem mul_paramN_lt_paramM (b k : ℕ) {D : ℕ} (hD : 0 < D) :
    k * paramN b k < paramM (paramG b) D k := by
  calc
    k * paramN b k ≤ 2 ^ k * (2 ^ b) ^ k :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)
    _ = 2 ^ ((b + 1) * k) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (paramG b * k) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right _ (by unfold paramG; omega))
    _ < paramM (paramG b) D k := by
      unfold paramM paramR
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2)
        ((Nat.lt_mul_div_succ _ hD).trans_eq (Nat.mul_comm _ _))

/-- Simultaneous integer hypotheses for invoking the torus lemmas. No lower bound on `b`
is needed here; in particular this applies to every `b ≥ 2`, `K ≥ 2`, and `D ≥ 1`. -/
theorem eventually_torusParams (b : ℕ) {K D : ℕ} (hK : 0 < K) (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ 1 ≤ paramH k ∧ paramH k < k ∧
      paramq k ∣ paramQ K D k ∧ (∀ h : ℕ, 0 < h → h ≤ paramH k → h ∣ paramq k) ∧
      2 * k * paramq k < paramQ K D k ∧ k * paramN b k < paramM (paramG b) D k ∧
      2 ≤ paramR (paramG b) D k := by
  filter_upwards [eventually_ge_atTop 2, eventually_two_mul_mul_paramq_lt_paramQ hK hD] with k hk hq
  exact ⟨hk, paramH_pos (by omega), paramH_lt hk, paramq_dvd_paramQ K D k, fun _ => dvd_paramq,
    hq, mul_paramN_lt_paramM b k hD, two_le_paramR _ _ _⟩

end Torus138
