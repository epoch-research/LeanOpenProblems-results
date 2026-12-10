import Submission.Proof.EdgePrime
import Submission.Proof.EdgeKernel

/-! # Discrete contraction of the interior Buchstab edge

The primes lie in `(T^(1/V), T^(1/s)]`, so the child parameter runs in the
oppositely oriented interval `[s-1, V-1)`. We compare *prefixes* in this
coordinate with logarithmic mass. Finite partial summation charges the
prefix error just once, times the value of the test at the left endpoint.
-/

namespace Erdos970.Research.Brun.Edge

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section

/-- Parameter of a child of length `T / p`. -/
def childParam (T : ℝ) (p : ℕ) : ℝ := Real.log T / Real.log p - 1

/-- The real cuts `y < p ≤ z`: floors occur only in the finite prime sets. -/
def edgeChildren (T V s : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊T ^ (1 / s)⌋₊ \ Nat.primesLE ⌊T ^ (1 / V)⌋₊

/-- All the children on the interior side of the boundary, including `v = 2`. -/
def interiorChildren (T V s : ℝ) : Finset ℕ :=
  (edgeChildren T V s).filter (fun p => 2 ≤ childParam T p)

theorem mem_edgeChildren {p : ℕ} {T V s : ℝ} : p ∈ edgeChildren T V s ↔
    p.Prime ∧ T ^ (1 / V) < (p : ℝ) ∧ (p : ℝ) ≤ T ^ (1 / s) :=
  mem_primesLE_sdiff_floor

private theorem prime_le_cut_iff {T q : ℝ} {p : ℕ} (hT : 1 < T) (hq : 0 < q)
    (hp : p.Prime) : (p : ℝ) ≤ T ^ (1 / q) ↔ q - 1 ≤ childParam T p := by
  have hT0 := zero_lt_one.trans hT
  have hp1 : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  rw [← Real.log_le_log_iff (zero_lt_one.trans hp1) (Real.rpow_pos_of_pos hT0 _),
    Real.log_rpow hT0, one_div_mul_eq_div, le_div_iff₀ hq, childParam,
    sub_le_sub_iff_right, le_div_iff₀ (Real.log_pos hp1), mul_comm]

private theorem cut_lt_prime_iff {T q : ℝ} {p : ℕ} (hT : 1 < T) (hq : 0 < q)
    (hp : p.Prime) : T ^ (1 / q) < (p : ℝ) ↔ childParam T p < q - 1 := by
  simpa only [not_le] using not_congr (prime_le_cut_iff hT hq hp)

/-- Reversing the prime cuts exchanges the strict and non-strict endpoints. -/
theorem mem_edgeChildren_param_iff {p : ℕ} {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s)
    (hsV : s ≤ V) : p ∈ edgeChildren T V s ↔
      p.Prime ∧ s - 1 ≤ childParam T p ∧ childParam T p < V - 1 := by
  have hs0 : 0 < s := by linarith only [hs]
  rw [mem_edgeChildren]
  constructor
  · rintro ⟨hp, hy, hz⟩
    exact ⟨hp, (prime_le_cut_iff hT hs0 hp).mp hz, (cut_lt_prime_iff hT (hs0.trans_le hsV) hp).mp hy⟩
  · rintro ⟨hp, hs', hv⟩
    exact ⟨hp, (cut_lt_prime_iff hT (hs0.trans_le hsV) hp).mpr hv, (prime_le_cut_iff hT hs0 hp).mpr hs'⟩

/-- Exact eligibility in the child coordinate, with no rounding of the real
parameters and with a strict upper endpoint even if `y` is prime. -/
theorem mem_interiorChildren_iff {p : ℕ} {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s)
    (hsV : s ≤ V) : p ∈ interiorChildren T V s ↔
      p.Prime ∧ max 2 (s - 1) ≤ childParam T p ∧ childParam T p < V - 1 := by
  rw [interiorChildren, mem_filter, mem_edgeChildren_param_iff hT hs hsV, max_le_iff]
  tauto

/-- The decreasing test against prime harmonic mass. -/
def edgeTest (v : ℝ) : ℝ := (1 + 1 / v) ^ 2 * wt v

private theorem edgeTest_nonneg (v : ℝ) : 0 ≤ edgeTest v :=
  mul_nonneg (sq_nonneg _) (wt_pos v).le

private theorem edgeTest_continuousOn : ContinuousOn edgeTest (Set.Ioi 0) := by
  intro v hv
  have hv0 : 0 < v := hv
  have hmax := hv0.trans_le (le_max_right b v)
  unfold edgeTest wt
  fun_prop (disch := positivity)

private theorem edgeTest_antitoneOn : AntitoneOn edgeTest (Set.Ioi 0) := by
  intro u hu v hv huv
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have hb : 0 < b := by norm_num [b]
  have h₁ := one_div_le_one_div_of_le hu0 huv
  have h₂ := div_le_div_of_nonneg_left hb.le (hb.trans_le (le_max_left b u))
    (max_le_max_left b huv)
  unfold edgeTest wt
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h₁) 2)
    (pow_le_pow_left₀ (div_nonneg hb.le (hb.le.trans (le_max_left b v))) h₂ 5)
    (wt_pos v).le (sq_nonneg _)

/-! ## Finite partial summation -/

/-- Comparison with a density, given a uniform upper error for closed prefixes.
Remove a largest atom `i` and test the preceding atoms against `g - g (x i)`.
The constant part of the test costs only the error for the *whole prefix*,
so the resulting error is `E * g a`, not proportional to the number of atoms. -/
private theorem weighted_sum_le_of_prefix {ι : Type*} (x m : ι → ℝ) {a E : ℝ}
    {d : ℝ → ℝ} (hE : 0 ≤ E) (S : Finset ι)
    (hprefix : ∀ R ⊆ S, ∀ i ∈ R, (∀ j ∈ R, x j ≤ x i) →
      ∑ j ∈ R, m j ≤ (∫ v in a..x i, d v) + E)
    {B : ℝ} (haB : a ≤ B) (hx : ∀ i ∈ S, x i ∈ Set.Icc a B)
    (hd : ContinuousOn d (Set.Icc a B)) (hd₀ : ∀ v ∈ Set.Icc a B, 0 ≤ d v)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a B)) (hg₀ : ∀ v ∈ Set.Icc a B, 0 ≤ g v)
    (hg' : AntitoneOn g (Set.Icc a B)) :
    ∑ i ∈ S, m i * g (x i) ≤ (∫ v in a..B, d v * g v) + E * g a := by
  classical
  induction S using induction_on_max_value x generalizing B g with
  | empty =>
    rw [sum_empty]
    exact add_nonneg (intervalIntegral.integral_nonneg haB fun v hv =>
      mul_nonneg (hd₀ v hv) (hg₀ v hv)) (mul_nonneg hE (hg₀ a ⟨le_rfl, haB⟩))
  | insert i S hi hmax ih =>
    have hc := hx i (mem_insert_self i S)
    have hsub : Set.Icc a (x i) ⊆ Set.Icc a B := Set.Icc_subset_Icc_right hc.2
    have hmass := hprefix (insert i S) Subset.rfl i (mem_insert_self ..) (by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact hmax j hj)
    have hrec := ih (fun R hR => hprefix R (hR.trans (subset_insert ..))) hc.1
      (fun j hj => ⟨(hx j (mem_insert_of_mem hj)).1, hmax j hj⟩) (hd.mono hsub)
      (fun v hv => hd₀ v (hsub hv)) (g := fun v => g v - g (x i))
      ((hg.mono hsub).sub continuousOn_const)
      (fun v hv => sub_nonneg.mpr (hg' (hsub hv) hc hv.2))
      (fun u hu v hv huv => sub_le_sub_right (hg' (hsub hu) (hsub hv) huv) _)
    have hid : IntervalIntegrable (fun v => d v * g v) volume a (x i) := ((hd.mul hg).mono hsub).intervalIntegrable_of_Icc (μ := volume) hc.1
    have hic := ((hd.mono hsub).mul_const (g (x i))).intervalIntegrable_of_Icc (μ := volume) hc.1
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, intervalIntegral.integral_sub hid hic,
      intervalIntegral.integral_mul_const] at hrec
    have hmono : (∫ v in a..x i, d v * g v) ≤ ∫ v in a..B, d v * g v := by
      refine intervalIntegral.integral_mono_interval le_rfl hc.1 hc.2 ?_
        ((hd.mul hg).intervalIntegrable_of_Icc haB)
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v hv =>
        mul_nonneg (hd₀ v ⟨hv.1.le, hv.2⟩) (hg₀ v ⟨hv.1.le, hv.2⟩))
    rw [sum_insert hi] at hmass ⊢
    linarith only [hrec, mul_le_mul_of_nonneg_right hmass (hg₀ _ hc), hmono]

/-! ## Closed prefix estimates in the child coordinate -/

/-- The comparison for `[a,c]` includes atoms at *both* ends. Apply the
half-open estimate on `[a,t)` for `c < t < V-1`, then take `t ↓ c` only on
the continuous right-hand side. All prime lower cuts used are at least `y`. -/
private theorem closed_prime_prefix_le {T V a c : ℝ} (hT : 1 < T) (ha : 0 < a)
    (hac : a ≤ c) (hcV : c < V - 1) (hy : 2 ≤ T ^ (1 / V)) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ a ≤ childParam T p ∧ childParam T p ≤ c) :
    ∑ p ∈ R, (p : ℝ)⁻¹ ≤ (∫ v in a..c, (v + 1)⁻¹) +
      primeReciprocalConst / Real.log (T ^ (1 / V)) := by
  have ha₁ : 0 < a + 1 := by linarith only [ha]
  have hc₁ : 0 < c + 1 := by linarith only [ha₁, hac]
  have hV : 0 < V := by linarith only [hc₁, hcV]
  have hL := Real.log_pos hT
  rw [intervalIntegral.integral_comp_add_right (fun v : ℝ => v⁻¹) 1, integral_inv_of_pos ha₁ hc₁]
  have hcont : ContinuousAt (fun t : ℝ => Real.log ((t + 1) / (a + 1)) +
      primeReciprocalConst / Real.log (T ^ (1 / V))) c := by fun_prop (disch := positivity)
  apply ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi c))
  filter_upwards [Ioo_mem_nhdsGT hcV] with t ht
  have ht₁ : 0 < t + 1 := by linarith only [hc₁, ht.1]
  have htV : t + 1 ≤ V := by linarith only [ht.2]
  have hcut := hy.trans (Real.rpow_le_rpow_of_exponent_le hT.le (one_div_le_one_div_of_le ht₁ htV))
  have hmass := (abs_le.mp (prime_reciprocal_rpow_interval_bound hT (by linarith only [ha] : -1 < a)
    (hac.trans ht.1.le) hcut)).2
  have hsub : R ⊆ Nat.primesLE ⌊T ^ (1 / (a + 1))⌋₊ \ Nat.primesLE ⌊T ^ (1 / (t + 1))⌋₊ := by
    intro p hp
    obtain ⟨hpp, hpa, hpc⟩ := hR p hp
    apply mem_primesLE_sdiff_floor.mpr
    refine ⟨hpp, (cut_lt_prime_iff hT ht₁ hpp).mpr ?_, (prime_le_cut_iff hT ha₁ hpp).mpr ?_⟩
    · simpa only [add_sub_cancel_right] using hpc.trans_lt ht.1
    · simpa only [add_sub_cancel_right] using hpa
  have hE : primeReciprocalConst / Real.log (T ^ (1 / V)) = primeReciprocalConst * V / Real.log T := by
    rw [Real.log_rpow (zero_lt_one.trans hT)]
    field_simp
  calc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => inv_nonneg.mpr p.cast_nonneg
    _ ≤ Real.log ((t + 1) / (a + 1)) + primeReciprocalConst * (t + 1) / Real.log T := by
      linarith only [hmass]
    _ ≤ _ := by
      rw [hE]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left htV primeReciprocalConst_pos.le) hL.le)

private theorem density_mul_edgeTest {v : ℝ} (hv : 0 < v) :
    (v + 1)⁻¹ * edgeTest v = kernel v * wt v := by
  have hv₁ : 0 < v + 1 := by linarith only [hv]
  unfold edgeTest kernel
  field_simp

/-- Discrete-to-continuous comparison on the truncated interior interval. It
also applies to empty bands (including `s = V` and `V ≤ 3`). The endpoints
in the integral are real, not obtained from the floors in `edgeChildren`. -/
theorem interior_sum_le_integral {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hy : 2 ≤ T ^ (1 / V)) :
    ∑ p ∈ interiorChildren T V s, ((1 + 1 / childParam T p) ^ 2 / (p : ℝ)) * wt (childParam T p) ≤
      (∫ v in (max 2 (s - 1))..(max 2 (V - 1)), kernel v * wt v) +
        primeReciprocalConst / Real.log (T ^ (1 / V)) * edgeTest (max 2 (s - 1)) := by
  let a := max 2 (s - 1)
  let B := max 2 (V - 1)
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left ..)
  have haB : a ≤ B := max_le_max_left 2 (sub_le_sub_right hsV 1)
  have hpos {v} (hv : v ∈ Set.Icc a B) : 0 < v := ha.trans_le hv.1
  have hI : Set.Icc a B ⊆ Set.Ioi 0 := fun _ hv => hpos hv
  have hmem (p) (hp : p ∈ interiorChildren T V s) :
      p.Prime ∧ a ≤ childParam T p ∧ childParam T p < V - 1 :=
    (mem_interiorChildren_iff hT hs hsV).mp hp
  calc
    _ = ∑ p ∈ interiorChildren T V s, (p : ℝ)⁻¹ * edgeTest (childParam T p) := by
      apply sum_congr rfl
      intro p _
      unfold edgeTest
      ring
    _ ≤ (∫ v in a..B, (v + 1)⁻¹ * edgeTest v) +
        primeReciprocalConst / Real.log (T ^ (1 / V)) * edgeTest a := by
      refine weighted_sum_le_of_prefix (childParam T) (fun p : ℕ => (p : ℝ)⁻¹)
        (div_nonneg primeReciprocalConst_pos.le (Real.log_pos (one_lt_two.trans_le hy)).le) _ ?_ haB
        (fun i hi => ⟨(hmem i hi).2.1, (hmem i hi).2.2.le.trans (le_max_right ..)⟩) ?_ ?_
        (edgeTest_continuousOn.mono hI) (fun v _ => edgeTest_nonneg v) (edgeTest_antitoneOn.mono hI)
      · intro R hR i hi hmax
        obtain ⟨_, hac, hcV⟩ := hmem i (hR hi)
        exact closed_prime_prefix_le hT ha hac hcV hy R fun p hp =>
          ⟨(hmem p (hR hp)).1, (hmem p (hR hp)).2.1, hmax p hp⟩
      · intro v hv
        have hv₀ := hpos hv
        fun_prop (disch := positivity)
      · intro v hv
        have hv₀ := hpos hv
        positivity
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le haB]
      exact fun _ hv => density_mul_edgeTest (hpos hv)

/-! ## Uniform contraction -/

/-- The endpoint test in the discrepancy bound is uniformly comparable to the
parent weight. Indeed `max b s ≤ (13/10) * max b a` for `a = max 2 (s-1)`;
this uses `s ≤ a+1` and `max b a ≥ 10/3`. -/
theorem edgeTest_left_le (s : ℝ) : edgeTest (max 2 (s - 1)) ≤ 9 * wt s := by
  let a := max 2 (s - 1)
  have ha₂ : 2 ≤ a := le_max_left ..
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 2).trans_le ha₂
  have hsa : s - 1 ≤ a := le_max_right ..
  have hb : 0 < b := by norm_num [b]
  have hba := hb.trans_le (le_max_left b a)
  have hbs := hb.trans_le (le_max_left b s)
  have hmax : max b s ≤ 13 / 10 * max b a := by
    have hbreak : (10 / 3 : ℝ) ≤ max b a := le_max_left ..
    exact max_le (by linarith only [le_max_left b a, hba])
      (by linarith only [hsa, le_max_right b a, hbreak])
  have hratio : b / max b a ≤ 13 / 10 * (b / max b s) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hba hbs]
    linarith only [mul_le_mul_of_nonneg_left hmax hb.le]
  have hw : wt a ≤ (13 / 10) ^ 5 * wt s := by
    simpa only [wt, mul_pow] using pow_le_pow_left₀ (div_nonneg hb.le hba.le) hratio 5
  have ht : 1 + 1 / a ≤ 3 / 2 := by
    linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) ha₂]
  calc
    edgeTest a ≤ (3 / 2) ^ 2 * ((13 / 10) ^ 5 * wt s) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) ht 2) hw (wt_pos a).le (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (wt_pos s).le

private theorem interior_integral_le_ray {a B : ℝ} (ha : 0 < a) (haB : a ≤ B) :
    (∫ v in a..B, kernel v * wt v) ≤ ∫ v in Set.Ioi a, kernel v * wt v := by
  rw [intervalIntegral.integral_of_le haB]
  refine setIntegral_mono_set (integrableOn ha) ?_ Set.Ioc_subset_Ioi_self.eventuallyLE
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  refine ae_of_all _ fun v hv => ?_
  have hv₀ : 0 < v := ha.trans hv
  exact mul_nonneg (div_nonneg (by linarith only [hv₀]) (sq_nonneg _)) (wt_pos v).le

/-- Quantitative estimate before choosing a large absolute bottom cutoff. -/
theorem discrete_contraction_with_error {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hy : 2 ≤ T ^ (1 / V)) :
    ∑ p ∈ interiorChildren T V s, ((1 + 1 / childParam T p) ^ 2 / (p : ℝ)) * wt (childParam T p) ≤
      (99 / 100 + 9 * primeReciprocalConst / Real.log (T ^ (1 / V))) * wt s := by
  have ha : 0 < max 2 (s - 1) := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left ..)
  have htrunc := interior_integral_le_ray ha (max_le_max_left 2 (sub_le_sub_right hsV 1))
  have hE := div_nonneg primeReciprocalConst_pos.le (Real.log_pos (one_lt_two.trans_le hy)).le
  calc
    _ ≤ _ := interior_sum_le_integral hT hs hsV hy
    _ ≤ 99 / 100 * wt s + primeReciprocalConst / Real.log (T ^ (1 / V)) * (9 * wt s) :=
      add_le_add (htrunc.trans (contraction hs)) (mul_le_mul_of_nonneg_left (edgeTest_left_le s) hE)
    _ = _ := by ring

/-- One absolute cutoff, independent of `T`, `V`, and `s`. -/
def discreteThreshold : ℝ := max 2 (Real.exp (1800 * primeReciprocalConst))

theorem two_le_discreteThreshold : 2 ≤ discreteThreshold := le_max_left ..

/-- Uniform discrete contraction, with equality at the upper prime cut and
at `v = 2` both allowed. There is no growth condition on `s` or `V`. -/
theorem discrete_contraction {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hy : discreteThreshold ≤ T ^ (1 / V)) :
    ∑ p ∈ interiorChildren T V s, ((1 + 1 / childParam T p) ^ 2 / (p : ℝ)) * wt (childParam T p) ≤
      (199 / 200) * wt s := by
  have hy₂ := two_le_discreteThreshold.trans hy
  have hyL := Real.log_pos (one_lt_two.trans_le hy₂)
  have hexp : Real.exp (1800 * primeReciprocalConst) ≤ T ^ (1 / V) := (le_max_right ..).trans hy
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog
  have herr : 9 * primeReciprocalConst / Real.log (T ^ (1 / V)) ≤ 1 / 200 := by
    apply (div_le_iff₀ hyL).mpr
    linarith only [hlog]
  exact (discrete_contraction_with_error hT hs hsV hy₂).trans
    (mul_le_mul_of_nonneg_right (by linarith only [herr]) (wt_pos s).le)

/-! ## Exact ratios of units -/

/-- Secondary units at a real length. -/
def secondaryUnit (T : ℝ) : ℝ := T / (Real.log T) ^ 2

/-- Primary units at a real length. -/
def primaryUnit (T : ℝ) : ℝ := T / Real.log T

/-- The logarithmic length of the child is exactly `v * log p`. -/
theorem log_child_length {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime) :
    Real.log (T / (p : ℝ)) = childParam T p * Real.log p := by
  have hp₁ : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  rw [Real.log_div (zero_lt_one.trans hT).ne' (zero_lt_one.trans hp₁).ne', childParam,
    sub_mul, div_mul_cancel₀ _ (Real.log_pos hp₁).ne', one_mul]

private theorem log_length_ratio {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 0 < childParam T p) : Real.log T / Real.log (T / (p : ℝ)) = 1 + 1 / childParam T p := by
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p : ℝ))
  have hnum : Real.log T = (childParam T p + 1) * Real.log p := by
    rw [childParam, sub_add_cancel, div_mul_cancel₀ _ hl.ne']
  rw [log_child_length hT hp, hnum]
  field_simp

private theorem power_unit_child_ratio {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 0 < childParam T p) (n : ℕ) :
    ((T / (p : ℝ)) / (Real.log (T / (p : ℝ))) ^ n) / (T / (Real.log T) ^ n) =
      (1 + 1 / childParam T p) ^ n / (p : ℝ) := by
  have hT₀ := zero_lt_one.trans hT
  rw [← log_length_ratio hT hp hv, div_pow]
  simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm, hT₀.ne']

/-- Exact scaling for the secondary unit `F(T) = T / log(T)^2`. -/
theorem secondaryUnit_child_ratio {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 0 < childParam T p) : secondaryUnit (T / (p : ℝ)) / secondaryUnit T =
      (1 + 1 / childParam T p) ^ 2 / (p : ℝ) := power_unit_child_ratio hT hp hv 2

theorem primaryUnit_child_ratio {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 0 < childParam T p) : primaryUnit (T / (p : ℝ)) / primaryUnit T =
      (1 + 1 / childParam T p) / (p : ℝ) := by
  simpa only [pow_one, primaryUnit] using power_unit_child_ratio hT hp hv 1

/-- Primary units have a strictly smaller edge ratio on every positive child. -/
theorem primaryUnit_ratio_lt_secondary {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 0 < childParam T p) : primaryUnit (T / (p : ℝ)) / primaryUnit T <
      secondaryUnit (T / (p : ℝ)) / secondaryUnit T := by
  rw [primaryUnit_child_ratio hT hp hv, secondaryUnit_child_ratio hT hp hv]
  exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hp.pos)).mpr
    (lt_self_pow₀ (lt_add_of_pos_right 1 (one_div_pos.mpr hv)) (by decide))

/-- The contraction in actual child/parent units, for both normalizations. -/
theorem unit_contraction {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hy : discreteThreshold ≤ T ^ (1 / V)) :
    (∑ p ∈ interiorChildren T V s, primaryUnit (T / (p : ℝ)) / primaryUnit T * wt (childParam T p)) ≤
      (∑ p ∈ interiorChildren T V s, secondaryUnit (T / (p : ℝ)) / secondaryUnit T * wt (childParam T p)) ∧
    (∑ p ∈ interiorChildren T V s, secondaryUnit (T / (p : ℝ)) / secondaryUnit T * wt (childParam T p)) ≤
      (199 / 200) * wt s := by
  have hchild (p) (hp : p ∈ interiorChildren T V s) : p.Prime ∧ 0 < childParam T p := by
    obtain ⟨hpp, ha, _⟩ := (mem_interiorChildren_iff hT hs hsV).mp hp
    exact ⟨hpp, (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left ..).trans ha)⟩
  constructor
  · apply sum_le_sum
    intro p hp
    obtain ⟨hpp, hv⟩ := hchild p hp
    exact mul_le_mul_of_nonneg_right (primaryUnit_ratio_lt_secondary hT hpp hv).le (wt_pos _).le
  · refine le_trans (le_of_eq (sum_congr rfl ?_)) (discrete_contraction hT hs hsV hy)
    intro p hp
    obtain ⟨hpp, hv⟩ := hchild p hp
    rw [secondaryUnit_child_ratio hT hpp hv]

end
end Erdos970.Research.Brun.Edge
