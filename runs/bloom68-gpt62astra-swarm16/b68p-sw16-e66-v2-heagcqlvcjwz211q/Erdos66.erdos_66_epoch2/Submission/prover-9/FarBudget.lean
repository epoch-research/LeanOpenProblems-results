import Submission.FarScales
import Submission.FarWindow

/-! # Slot budgets for the medium-far estimate

A window inside the last half of the slab's era indices spends at most
`2 * M * log N / (e J + 1)` on either product. The factor `2` allows the
one-stage change at `J/2`; there is no factor for the length of the window.
-/

namespace Erdos66.FarBudget

open Filter Finset Schedule FarScales

variable {C : ℝ} (G : Geometry C)

/-- Product of field factors over all the active slots of era `i`. In
particular `windowProd G K i` is its palette product. -/
noncomputable def windowProd (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ r ∈ Ico (G.lo i) (G.hi i), u r

/-- Root-bound overhead for the entire window, before restricting to a seam. -/
noncomputable abbrev F (t : ℕ → ℝ) := windowProd G (fun r ↦ 12 * t r)

lemma one_le_windowProd {u : ℕ → ℝ} (hu : ∀ r, 1 ≤ u r) (i : ℕ) :
    1 ≤ windowProd G u i := one_le_prod fun r _ ↦ hu r

/-- A single constant works for all sufficiently late slots. -/
def SlotBudget (K t : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ r in atTop,
    max (Real.log (K r)) (Real.log (24 * t r)) ≤ M * Real.log (G.p r) / (G.e r + 1 : ℝ)

/-- The stronger tag/palette budget already pays for both logs, including
`log 24`: `log (K² + 1) ≥ log 2` and `log (24*t) ≤ 24*t`. -/
lemma logs_le_tagCost {K t : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t) :
    max (Real.log K) (Real.log (24 * t)) ≤ 64 * t * Real.log (K^2 + 1) := by
  have hsq : 1 ≤ K^2 := one_le_pow₀ hK
  have hlog : 1/2 ≤ Real.log (K^2 + 1) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ K^2 + 1 by linarith)
    linarith [Real.log_two_gt_d9]
  apply max_le
  · calc Real.log K ≤ Real.log (K^2 + 1) := Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (K - 1)])
         _ ≤ _ := le_mul_of_one_le_left (by linarith) (by linarith)
  · have ht' : 0 ≤ 64 * t := by linarith
    linarith [Real.log_le_sub_one_of_pos (show 0 < 24 * t by linarith),
      mul_le_mul_of_nonneg_left hlog ht']

lemma slotBudget_of_tagCost {K t : ℕ → ℝ} (hK : ∀ r, 1 ≤ K r) (ht : ∀ r, 1 ≤ t r)
    {M : ℝ} (hM : 1 ≤ M) (h : ∀ᶠ r in atTop,
      64 * t r * Real.log ((K r)^2 + 1) ≤ M * Real.log (G.p r) / (G.e r + 1 : ℝ)) :
    SlotBudget G K t :=
  ⟨M, hM, h.mono (fun r hr ↦ (logs_le_tagCost (hK r) (ht r)).trans hr)⟩

/-- Exact log-mass of an interval of square radices, including an empty interval. -/
lemma sum_log_prime {a b : ℕ} (hab : a ≤ b) :
    2 * (∑ r ∈ Ico a b, Real.log (G.p r)) = G.L b - G.L a := by
  rw [mul_sum, ← sum_Ico_sub G.L hab]
  exact sum_congr rfl (fun r _ ↦ by rw [G.L_succ]; ring)

/-- Every complete subinterval below the top site of `2*N` has log-mass at most `log N`. -/
lemma sum_log_prime_le {a b N : ℕ} (hN : 2 ≤ N) (hab : a ≤ b) (hb : b ≤ J G N) :
    ∑ r ∈ Ico a b, Real.log (G.p r) ≤ S N := by
  have hper : 0 < (period G.p (J G N) : ℝ) := by
    exact_mod_cast period_pos (fun r ↦ (G.prime r).two_le) _
  have htop : G.L (J G N) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log hper (by exact_mod_cast G.site_spec (show 1 ≤ 2*N by omega))
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.log_mul (by norm_num) (by linarith)] at htop
  dsimp only [S]
  linarith only [htop, Real.log_le_log (by norm_num : 0 < (2:ℝ)) hN',
    G.strictMono_L.monotone hb, G.L_nonneg a, sum_log_prime G hab]

private lemma slot_coefficient {M : ℝ} (hM : 0 ≤ M) {j r : ℕ} (hr : j/2 ≤ r) :
    M / (G.e r + 1 : ℝ) ≤ 2 * M / (G.e j + 1 : ℝ) := by
  have he : (G.e j : ℝ) ≤ G.e r + 1 := by
    exact_mod_cast (G.half_e j).trans (Nat.succ_le_succ (G.mono_e hr))
  have hden : (G.e j + 1 : ℝ) ≤ 2 * (G.e r + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (G.e r)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hden hM]

/-- Freeze the denominator at the top era and telescope the prime logs. Only
slots with index at least `J/2` must satisfy the per-slot inequality. -/
theorem eventually_log_windowProd {u : ℕ → ℝ} (hu : ∀ r, 0 < u r) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᶠ r in atTop, Real.log (u r) ≤ M * Real.log (G.p r) / (G.e r + 1 : ℝ)) :
    ∀ᶠ N in atTop, ∀ i, J G N / 2 ≤ G.lo i → i ≤ J G N →
      Real.log (windowProd G u i) ≤ (2 * M / (G.e (J G N) + 1 : ℝ)) * S N := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_J G).eventually_ge_atTop (2*a), eventually_ge_atTop 2] with N hJ hN
  intro i hlow htop
  rw [windowProd, Real.log_prod (fun r _ ↦ (hu r).ne')]
  let A := 2 * M / (G.e (J G N) + 1 : ℝ)
  calc ∑ r ∈ Ico (G.lo i) (G.hi i), Real.log (u r) ≤ ∑ r ∈ Ico (G.lo i) (G.hi i), A * Real.log (G.p r) := by
         apply sum_le_sum
         intro r hr
         have hhalf := hlow.trans (mem_Ico.mp hr).1
         have hp : 0 ≤ Real.log (G.p r) := Real.log_nonneg (by exact_mod_cast (G.prime r).one_lt.le)
         calc Real.log (u r) ≤ M * Real.log (G.p r) / (G.e r + 1 : ℝ) := ha r (by omega)
              _ = (M / (G.e r + 1 : ℝ)) * Real.log (G.p r) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (slot_coefficient G hM hhalf) hp
       _ = A * ∑ r ∈ Ico (G.lo i) (G.hi i), Real.log (G.p r) := (mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (sum_log_prime_le G hN (G.lo_le_hi i) ((G.hi_le i).trans htop))
         (by dsimp only [A]; positivity)

private lemma eventually_small_coefficient (M : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, 2 * M / (G.e j + 1 : ℝ) ≤ d * G.κ j := by
  have h : Tendsto (fun j ↦ (2*M) * G.rate (1-3/4) j) atTop (nhds 0) := by
    simpa using (G.rate_tendsto (s := 1-3/4) (by norm_num)).const_mul (2*M)
  filter_upwards [h.eventually_le_const hd] with j hj
  rw [← G.rate_ratio, ← mul_div_assoc] at hj
  simpa only [G.e_rate_one, mul_one_div] using (div_le_iff₀ (G.rate_pos _ _)).mp hj

/-- Both log-products are uniformly `o(κ_J * S)` on the indicated windows. -/
theorem eventually_window_logs {K t : ℕ → ℝ} (hK : ∀ r, 1 ≤ K r) (ht : ∀ r, 1 ≤ t r)
    (hslot : SlotBudget G K t) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ i, J G N / 2 ≤ G.lo i → i ≤ J G N →
      max (Real.log (F G t i)) (Real.log (windowProd G K i)) ≤ d * (G.κ (J G N) * S N) := by
  obtain ⟨M, hM, hs⟩ := hslot
  have h12 (r : ℕ) : 0 < 12 * t r := by linarith [ht r]
  have htlog := eventually_log_windowProd G h12 (zero_le_one.trans hM) (hs.mono (fun r hr ↦
    (Real.log_le_log (h12 r) (by linarith [ht r] : 12 * t r ≤ 24 * t r)).trans ((le_max_right ..).trans hr)))
  have hKlog := eventually_log_windowProd G (fun r ↦ zero_lt_one.trans_le (hK r)) (zero_le_one.trans hM)
    (hs.mono (fun _ hr ↦ (le_max_left ..).trans hr))
  filter_upwards [htlog, hKlog, (tendsto_J G).eventually (eventually_small_coefficient G M hd),
      tendsto_S.eventually_ge_atTop 0] with N h₁ h₂ hcoeff hS
  intro i hlow htop
  calc _ ≤ _ := max_le (h₁ i hlow htop) (h₂ i hlow htop)
       _ ≤ (d * G.κ (J G N)) * S N := mul_le_mul_of_nonneg_right hcoeff hS
       _ = _ := mul_assoc ..

/-- The constant and the two logarithmic activation factors, without palettes,
have log-cost `o(κ_J * S)`. This is the only part that uses `growthBudget`. -/
private lemma eventually_log_prefactor (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, Real.log 512 + 2 * Real.log (4 * Real.log (2*N : ℕ) + 1) ≤
      d * (G.κ (J G N) * S N) := by
  have hlog := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound (show 0 < d/5 by positivity)
  filter_upwards [tendsto_S.eventually hlog, eventually_sqrt_le G hB,
      tendsto_S.eventually_ge_atTop 512, eventually_ge_atTop 1] with N hl hs hS hN
  simp only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ S N))] at hl
  have hT : Real.log (2*N : ℕ) = Real.log 2 + S N := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
  have hT0 : 0 ≤ Real.log (2*N : ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))
  have h5 : 5 * S N ≤ (S N)^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hbase : 4 * Real.log (2*N : ℕ) + 1 ≤ (S N)^2 := by
    rw [hT]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₂ := Real.log_le_log (by linarith : 0 < 4 * Real.log (2*N : ℕ) + 1) hbase
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 512) hS, h₂, hl,
    mul_le_mul_of_nonneg_left hs hd.le]

private lemma budget_of_log_bounds {A B P Q s z : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hs : 0 ≤ s)
    (hz : Real.log 512 + 2 * Real.log (4*s + 1) +
      2 * (Real.log A + Real.log B + Real.log P + Real.log Q) ≤ z) :
    512 * A^2 * B^2 * ((4 * P^2 * s + 1) * (4 * Q^2 * s + 1)) ≤ Real.exp z := by
  have hfactor (u : ℝ) (hu : 1 ≤ u) :
      Real.log (4 * u^2 * s + 1) ≤ 2 * Real.log u + Real.log (4*s + 1) := by
    have hu' : 0 < u := zero_lt_one.trans_le hu
    calc _ ≤ Real.log (u^2 * (4*s + 1)) := Real.log_le_log (by positivity)
           (by linarith only [one_le_pow₀ (n := 2) hu])
         _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  linarith only [hz, hfactor P hP, hfactor Q hQ]

/-- Uniform two-window bound with an arbitrary fixed positive fraction of
`κ_J * log N` as exponent. In particular the windows need not be disjoint,
ordered, or different. -/
theorem eventually_budget_mul (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {K t : ℕ → ℝ} (hK : ∀ r, 1 ≤ K r) (ht : ∀ r, 1 ≤ t r) (hslot : SlotBudget G K t)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ i k, J G N / 2 ≤ G.lo i → i ≤ J G N → J G N / 2 ≤ G.lo k → k ≤ J G N →
      512 * (F G t i)^2 * (F G t k)^2 *
        ((4 * (windowProd G K i)^2 * Real.log (2*N : ℕ) + 1) *
         (4 * (windowProd G K k)^2 * Real.log (2*N : ℕ) + 1)) ≤ Real.exp (c * (G.κ (J G N) * S N)) := by
  filter_upwards [eventually_window_logs G hK ht hslot (d := c/16) (by positivity),
      eventually_log_prefactor G hB (d := c/2) (by positivity), eventually_ge_atTop 1] with N hw hp hN
  intro i k hi hI hk hJ
  have wi := max_le_iff.mp (hw i hi hI)
  have wk := max_le_iff.mp (hw k hk hJ)
  have hF (a : ℕ) : 0 < F G t a := zero_lt_one.trans_le (one_le_windowProd G (fun r ↦ by linarith [ht r]) a)
  apply budget_of_log_bounds (hF i) (hF k) (one_le_windowProd G hK i) (one_le_windowProd G hK k)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega)))
  linarith only [hp, wi.1, wi.2, wk.1, wk.2]

/-- The budget with exactly the `FarScales.Z` used by the medium-far graph. -/
theorem eventually_budget (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {K t : ℕ → ℝ} (hK : ∀ r, 1 ≤ K r) (ht : ∀ r, 1 ≤ t r) (hslot : SlotBudget G K t) :
    ∀ᶠ N in atTop, ∀ i k, J G N / 2 ≤ G.lo i → i ≤ J G N → J G N / 2 ≤ G.lo k → k ≤ J G N →
      512 * (F G t i)^2 * (F G t k)^2 *
        ((4 * (windowProd G K i)^2 * Real.log (2*N : ℕ) + 1) *
         (4 * (windowProd G K k)^2 * Real.log (2*N : ℕ) + 1)) ≤ Real.exp (Z G N) := by
  filter_upwards [eventually_budget_mul G hB hK ht hslot (c := 1/1000) (by norm_num)] with N h
  intro i k hi hI hk hJ
  exact (h i k hi hI hk hJ).trans_eq (by congr 1; dsimp only [Z]; ring)

/-- Restricting the seam to any subinterval can only reduce its overhead.
No special treatment is needed when it is empty. -/
lemma overhead_le_F {t : ℕ → ℝ} (ht : ∀ r, 1 ≤ t r) {i a b : ℕ}
    (ha : G.lo i ≤ a) (hb : b ≤ G.hi i) :
    FarWindow.overhead (fun r ↦ 6 * t r) a b ≤ F G t i := by
  unfold FarWindow.overhead F windowProd
  simp only [← mul_assoc, show (2:ℝ) * 6 = 12 by norm_num]
  exact prod_le_prod_of_subset_of_one_le (Ico_subset_Ico ha hb) (fun r _ ↦ by linarith [ht r])
    (fun r _ _ ↦ by linarith [ht r])

/-- Specialization to the low and high seams in `FarWindow.costs`: the small
window is `[lo i, hi i)` and the large one is `[lo k, hi k)`. -/
lemma seam_overheads_le {t : ℕ → ℝ} (ht : ∀ r, 1 ≤ t r) (i k : ℕ) :
    FarWindow.overhead (fun r ↦ 6 * t r) (G.lo i) (min (G.hi i) (G.lo k)) ≤ F G t i ∧
    FarWindow.overhead (fun r ↦ 6 * t r) (max (G.hi i) (G.lo k)) (G.hi k) ≤ F G t k :=
  ⟨overhead_le_F G ht le_rfl (min_le_left ..), overhead_le_F G ht (le_max_right ..) le_rfl⟩

end Erdos66.FarBudget
