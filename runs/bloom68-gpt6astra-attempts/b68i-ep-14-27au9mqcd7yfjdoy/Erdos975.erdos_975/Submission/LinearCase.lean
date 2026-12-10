import FormalConjecturesUtil

/-!
# The divisor-sum asymptotic for primitive linear polynomials

This file is independent of `Submission.Spec`.  It does not assert the open
higher-degree conjecture.  All sums use mathlib's convention `σ 0 0 = 0`.
-/

open Filter Finset
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975.LinearCase

/-- The sum over the natural inputs `0, ..., N - 1`. -/
noncomputable def prefixSum (v : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (σ 0 (v n) : ℝ)

/-- The real-endpoint divisor sum, including both endpoints `0` and `⌊x⌋₊`. -/
noncomputable def divisorSum (v : ℕ → ℕ) (x : ℝ) : ℝ :=
  prefixSum v (⌊x⌋₊ + 1)

/-- A polynomial version of the sum, not importing the conjecture or its statements. -/
noncomputable def polynomialSum (f : Polynomial ℤ) (x : ℝ) : ℝ :=
  divisorSum (fun n => (f.eval (n : ℤ)).toNat) x

/-- This is precisely the bounded-sum expression used in the conjecture,
without importing its file.  On integer values, `Nat.floor` is `Int.toNat`. -/
theorem polynomialSum_eq (f : Polynomial ℤ) (x : ℝ) :
    polynomialSum f x = ∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
  simp only [polynomialSum, divisorSum, prefixSum, Nat.range_succ_eq_Iic, Nat.floor_int]

lemma tendsto_log_nat_atTop :
    Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- A positive asymptotic ratio does not change the leading logarithm. -/
lemma tendsto_log_div_log {ι : Type*} {l : Filter ι}
    {u v : ι → ℝ} {c : ℝ} (hv : Tendsto v l atTop)
    (h : Tendsto (fun i => u i / v i) l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i => Real.log (u i) / Real.log (v i)) l (𝓝 1) := by
  have hl := (Real.continuousAt_log hc.ne').tendsto.comp h
  have hz := hl.div_atTop (Real.tendsto_log_atTop.comp hv)
  have he : ∀ᶠ i in l, 1 < v i ∧ 0 < u i / v i :=
    (hv.eventually_gt_atTop 1).and (h.eventually (lt_mem_nhds hc))
  have ht := hz.add_const 1
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [he] with i hi
  have hv0 : 0 < v i := lt_trans zero_lt_one hi.1
  have hu0 : 0 < u i := (div_pos_iff_of_pos_right hv0).mp hi.2
  have hlog : Real.log (v i) ≠ 0 := (Real.log_pos hi.1).ne'
  dsimp only [Function.comp_apply]
  rw [Real.log_div hu0.ne' hv0.ne', sub_div, div_self hlog]
  ring

lemma tendsto_harmonic_div_log :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
  have h := (Real.tendsto_harmonic_sub_log.div_atTop tendsto_log_nat_atTop).add_const 1
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlog : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hN)).ne'
  rw [sub_div, div_self hlog]
  ring

lemma tendsto_nat_add_div (b : ℕ) :
    Tendsto (fun N : ℕ => ((N + b : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (b : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp [Nat.cast_add, add_div, div_self hn]

lemma tendsto_harmonic_shift_div_log (b : ℕ) :
    Tendsto (fun N : ℕ => (harmonic (N + b) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
  have hN : Tendsto (fun N : ℕ => N + b) atTop atTop := tendsto_add_atTop_nat b
  have hratio := tendsto_nat_add_div b
  have hlog := tendsto_log_div_log tendsto_natCast_atTop_atTop hratio zero_lt_one
  have h := (tendsto_harmonic_div_log.comp hN).mul hlog
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlog : Real.log ((N + b : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < N + b by omega))).ne'
  dsimp only [Function.comp_apply]
  field_simp

/-- Passage from a natural prefix asymptotic to the exact real endpoint. -/
theorem divisorSum_limit_of_prefix (v : ℕ → ℕ) (c : ℝ)
    (h : Tendsto (fun N : ℕ => prefixSum v N / ((N : ℝ) * Real.log N))
      atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => divisorSum v x / (x * Real.log x)) atTop (𝓝 c) := by
  let u : ℝ → ℕ := fun x => ⌊x⌋₊ + 1
  have hu : Tendsto u atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hur : Tendsto (fun x : ℝ => (u x : ℝ) / x) atTop (𝓝 1) := by
    have h := tendsto_nat_floor_div_atTop.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa [u, Nat.cast_add, Nat.cast_one, add_div] using h
  have hlog := tendsto_log_div_log tendsto_id hur zero_lt_one
  have ht := ((h.comp hu).mul hur).mul hlog
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [hu.eventually_ge_atTop 2] with x hx
  have hupos : (0 : ℝ) < u x := by exact_mod_cast (show 0 < u x by omega)
  have hlog : Real.log (u x : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hx)).ne'
  dsimp only [divisorSum]
  change prefixSum v (u x) / (↑(u x) * Real.log ↑(u x)) * (↑(u x) / x) *
      (Real.log ↑(u x) / Real.log x) = prefixSum v (u x) / (x * Real.log x)
  field_simp

/-- The harmonic sum restricted to integers coprime to `a`. -/
noncomputable def coprimeHarmonic (a N : ℕ) : ℝ :=
  ∑ n ∈ range N, if a.Coprime (n + 1) then 1 / ((n + 1 : ℕ) : ℝ) else 0

lemma coprimeHarmonic_nonneg (a N : ℕ) : 0 ≤ coprimeHarmonic a N := by
  unfold coprimeHarmonic
  positivity

lemma coprimeHarmonic_mono (a : ℕ) : Monotone (coprimeHarmonic a) := by
  intro M N hMN
  exact sum_le_sum_of_subset_of_nonneg (range_mono hMN) (by intros; positivity)

lemma coprime_count_shift (a : ℕ) :
    (∑ r ∈ range a, if a.Coprime (r + 1) then (1 : ℝ) else 0) = a.totient := by
  have h := Nat.count_add' (Nat.Coprime a) a 1
  rw [Nat.count_succ, Nat.count_one] at h
  simp only [Nat.coprime_self, Nat.coprime_zero_right] at h
  have hc : Nat.count (fun r => a.Coprime (r + 1)) a = a.totient := by
    rw [Nat.totient_eq_card_coprime, ← Nat.count_eq_card_filter_range]
    omega
  rw [Nat.count_eq_card_filter_range, card_filter] at hc
  exact_mod_cast hc

lemma coprimeHarmonic_block (a k : ℕ) :
    coprimeHarmonic a (a * (k + 1)) = coprimeHarmonic a (a * k) +
      ∑ r ∈ range a, if a.Coprime (r + 1) then
        1 / ((a * k + r + 1 : ℕ) : ℝ) else 0 := by
  rw [Nat.mul_add, Nat.mul_one, coprimeHarmonic, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro r _
  have hc : a.Coprime (a * k + r + 1) ↔ a.Coprime (r + 1) := by
    simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      Nat.coprime_add_mul_right_right a (r + 1) k
  simp only [hc]

lemma coprime_block_lower (a k : ℕ) (ha : 0 < a) :
    ((a.totient : ℝ) / a) / ((k + 1 : ℕ) : ℝ) ≤
      ∑ r ∈ range a, if a.Coprime (r + 1) then
        1 / ((a * k + r + 1 : ℕ) : ℝ) else 0 := by
  have hs : (∑ r ∈ range a, (if a.Coprime (r + 1) then (1 : ℝ) else 0) /
      ((a : ℝ) * ((k + 1 : ℕ) : ℝ))) =
        ((a.totient : ℝ) / a) / ((k + 1 : ℕ) : ℝ) := by
    rw [← sum_div, coprime_count_shift, div_div]
  rw [← hs]
  apply sum_le_sum
  intro r hr
  split_ifs with h
  · apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show a * k + r + 1 ≤ a * (k + 1) by
      have := mem_range.mp hr
      nlinarith)
  · simp

lemma coprime_block_upper (a k : ℕ) (ha : 0 < a) :
    (∑ r ∈ range a, if a.Coprime (r + 1) then
        1 / ((a * (k + 1) + r + 1 : ℕ) : ℝ) else 0) ≤
      ((a.totient : ℝ) / a) / ((k + 1 : ℕ) : ℝ) := by
  have hs : (∑ r ∈ range a, (if a.Coprime (r + 1) then (1 : ℝ) else 0) /
      ((a : ℝ) * ((k + 1 : ℕ) : ℝ))) =
        ((a.totient : ℝ) / a) / ((k + 1 : ℕ) : ℝ) := by
    rw [← sum_div, coprime_count_shift, div_div]
  rw [← hs]
  apply sum_le_sum
  intro r _
  split_ifs with h
  · apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show a * (k + 1) ≤ a * (k + 1) + r + 1 by omega)
  · simp

/-- Full blocks of coprime harmonic terms have a uniformly bounded error. -/
theorem coprimeHarmonic_bounds (a K : ℕ) (ha : 0 < a) :
    ((a.totient : ℝ) / a) * (harmonic K : ℝ) ≤ coprimeHarmonic a (a * K) ∧
    coprimeHarmonic a (a * K) ≤
      coprimeHarmonic a a + ((a.totient : ℝ) / a) * (harmonic K : ℝ) := by
  have hlow (K : ℕ) : ((a.totient : ℝ) / a) * (harmonic K : ℝ) ≤
      coprimeHarmonic a (a * K) := by
    induction K with
    | zero => simp [coprimeHarmonic]
    | succ K ih =>
      rw [coprimeHarmonic_block, harmonic_succ]
      push_cast
      have h := coprime_block_lower a K ha
      push_cast at h
      rw [mul_add]
      exact add_le_add ih (by simpa [div_eq_mul_inv] using h)
  have hupp (K : ℕ) : coprimeHarmonic a (a * (K + 1)) ≤
      coprimeHarmonic a a + ((a.totient : ℝ) / a) * (harmonic K : ℝ) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [coprimeHarmonic_block, harmonic_succ]
      push_cast
      have h := coprime_block_upper a K ha
      push_cast at h
      have hh := add_le_add ih h
      convert hh using 1 <;> first | rfl | ring
  exact ⟨hlow K, (coprimeHarmonic_mono a (by nlinarith)).trans (hupp K)⟩

/-- A primitive linear congruence has one residue class of solutions. -/
lemma exists_linear_residue (a b d : ℕ) (hd : 0 < d) (had : a.Coprime d) :
    ∃ r : ℕ, ∀ n : ℕ, d ∣ a * n + b ↔ Nat.ModEq d n r := by
  let : NeZero d := ⟨hd.ne'⟩
  let z : ZMod d := -(a : ZMod d)⁻¹ * (b : ZMod d)
  refine ⟨z.val, fun n => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val]
  push_cast
  have hinv : (a : ZMod d)⁻¹ * (a : ZMod d) = 1 := by
    rw [mul_comm, ZMod.coe_mul_inv_eq_one a had]
  constructor
  · intro h
    have hh := congrArg (fun t : ZMod d => (a : ZMod d)⁻¹ * t) h
    rw [mul_add, ← mul_assoc, hinv, one_mul, mul_zero] at hh
    dsimp only [z]
    linear_combination hh
  · intro h
    rw [h]
    dsimp only [z]
    have hinv' := ZMod.coe_mul_inv_eq_one a had
    calc
      (a : ZMod d) * (-(a : ZMod d)⁻¹ * (b : ZMod d)) + (b : ZMod d) =
          -((a : ZMod d) * (a : ZMod d)⁻¹) * (b : ZMod d) + (b : ZMod d) := by ring
      _ = 0 := by rw [hinv']; ring

/-- The error in counting a linear congruence in a natural prefix is at most one. -/
theorem linear_count_error (a b d N : ℕ) (hab : a.Coprime b) (hd : 0 < d) :
    |(Nat.count (fun n => d ∣ a * n + b) N : ℝ) -
      (if a.Coprime d then (N : ℝ) / d else 0)| ≤ 1 := by
  by_cases had : a.Coprime d
  · obtain ⟨r, hr⟩ := exists_linear_residue a b d hd had
    have hp : (fun n => d ∣ a * n + b) = (fun n => Nat.ModEq d n r) := by
      funext n
      exact propext (hr n)
    simp only [hp]
    rw [Nat.count_modEq_card N hd, if_pos had]
    have hlo : (N : ℝ) / d < (N / d : ℕ) + (1 : ℝ) := by
      simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
        Nat.lt_floor_add_one ((N : ℝ) / d)
    have hhi : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  · have hc : Nat.count (fun n => d ∣ a * n + b) N = 0 := by
      apply Nat.count_of_forall_not
      intro n _ hn
      apply had
      apply Nat.Coprime.coprime_dvd_right hn
      simpa [Nat.mul_comm] using (Nat.coprime_mul_right_add_right a b n).mpr hab
    simp [hc, had]

/-- Switching the two divisor sums, with any valid upper bound on the values. -/
lemma prefixSum_eq_sum_count (v : ℕ → ℕ) (N M : ℕ)
    (hpos : ∀ n < N, 0 < v n) (hbound : ∀ n < N, v n ≤ M) :
    prefixSum v N = ∑ d ∈ Icc 1 M, (Nat.count (fun n => d ∣ v n) N : ℝ) := by
  have hdiv (n : ℕ) (hn : n ∈ range N) :
      (v n).divisors = (Icc 1 M).filter (fun d => d ∣ v n) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (hpos n (mem_range.mp hn)),
        (Nat.le_of_dvd (hpos n (mem_range.mp hn)) hd).trans
          (hbound n (mem_range.mp hn))⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, (hpos n (mem_range.mp hn)).ne'⟩
  calc
    prefixSum v N = ∑ n ∈ range N, ∑ d ∈ Icc 1 M,
        if d ∣ v n then (1 : ℝ) else 0 := by
      unfold prefixSum
      apply sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.sigma_zero_apply, hdiv n hn, card_filter]
      push_cast
      rfl
    _ = ∑ d ∈ Icc 1 M, ∑ n ∈ range N,
        if d ∣ v n then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [Nat.count_eq_card_filter_range, card_filter]
      push_cast
      rfl

lemma coprimeHarmonic_eq_sum_Icc (a M : ℕ) :
    coprimeHarmonic a M =
      ∑ d ∈ Icc 1 M, if a.Coprime d then 1 / (d : ℝ) else 0 := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, coprimeHarmonic, Nat.add_comm 1]

/-- An explicit `O(M)` bound obtained without a hyperbola-method argument. -/
theorem linear_prefix_error (a b N M : ℕ) (hab : a.Coprime b)
    (hb : 0 < b) (hbound : ∀ n < N, a * n + b ≤ M) :
    |prefixSum (fun n => a * n + b) N - (N : ℝ) * coprimeHarmonic a M| ≤ M := by
  rw [prefixSum_eq_sum_count _ N M (by intros; omega) hbound,
    coprimeHarmonic_eq_sum_Icc, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ Icc 1 M, |(Nat.count (fun n => d ∣ a * n + b) N : ℝ) -
        (N : ℝ) * (if a.Coprime d then 1 / (d : ℝ) else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Icc 1 M, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      convert linear_count_error a b d N hab (mem_Icc.mp hd).1 using 1
      all_goals first | rfl | (split_ifs <;> simp [div_eq_mul_inv])
    _ = (M : ℝ) := by simp

lemma coprimeHarmonic_linear_limit (a b : ℕ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => coprimeHarmonic a (a * (N + b)) / Real.log N)
      atTop (𝓝 ((a.totient : ℝ) / a)) := by
  have hlow : Tendsto (fun N : ℕ => ((a.totient : ℝ) / a) *
      (harmonic (N + b) : ℝ) / Real.log N) atTop (𝓝 ((a.totient : ℝ) / a)) := by
    simpa only [mul_one, mul_div_assoc] using
      (tendsto_harmonic_shift_div_log b).const_mul ((a.totient : ℝ) / a)
  have hupp : Tendsto (fun N : ℕ => (coprimeHarmonic a a +
      ((a.totient : ℝ) / a) * (harmonic (N + b) : ℝ)) / Real.log N)
      atTop (𝓝 ((a.totient : ℝ) / a)) := by
    simpa only [zero_add, add_div] using
      ((tendsto_const_nhds (x := coprimeHarmonic a a)).div_atTop
        tendsto_log_nat_atTop).add hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_le_div_of_nonneg_right (coprimeHarmonic_bounds a (N + b) ha).1
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_le_div_of_nonneg_right (coprimeHarmonic_bounds a (N + b) ha).2
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))

/-- The complete natural progression asymptotic, initially with a positive intercept. -/
theorem linear_prefix_limit_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    Tendsto (fun N : ℕ => prefixSum (fun n => a * n + b) N /
      ((N : ℝ) * Real.log N)) atTop (𝓝 ((a.totient : ℝ) / a)) := by
  have hbound (N : ℕ) : ∀ n < N, a * n + b ≤ a * (N + b) := by
    intro n hn
    have hb' : b ≤ a * b := Nat.le_mul_of_pos_left b ha
    nlinarith
  have herr (N : ℕ) := linear_prefix_error a b N (a * (N + b)) hab hb (hbound N)
  have hboundlim : Tendsto (fun N : ℕ => ((a * (N + b) : ℕ) : ℝ) /
      ((N : ℝ) * Real.log N)) atTop (𝓝 0) := by
    convert ((tendsto_nat_add_div b).const_mul (a : ℝ)).div_atTop
      tendsto_log_nat_atTop using 1
    ext N
    simp only [Nat.cast_mul, div_mul_eq_div_div, mul_div_assoc]
  have herrlim : Tendsto (fun N : ℕ =>
      (prefixSum (fun n => a * n + b) N - (N : ℝ) *
        coprimeHarmonic a (a * (N + b))) / ((N : ℝ) * Real.log N))
        atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hboundlim
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hpos : 0 < (N : ℝ) * Real.log N :=
      mul_pos (by exact_mod_cast (show 0 < N by omega))
        (Real.log_pos (by exact_mod_cast hN))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (herr N) hpos.le
  have ht := herrlim.add (coprimeHarmonic_linear_limit a b ha)
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hlog : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
  field_simp
  ring

/-- Real endpoints, including `0`, for every primitive positive natural progression. -/
theorem linear_divisorSum_limit_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    Tendsto (fun x : ℝ => divisorSum (fun n => a * n + b) x / (x * Real.log x))
      atTop (𝓝 ((a.totient : ℝ) / a)) :=
  divisorSum_limit_of_prefix _ _ (linear_prefix_limit_pos a b ha hb hab)

/-- Removing any fixed initial segment preserves a normalized divisor-sum limit. -/
theorem prefix_limit_of_shift (v : ℕ → ℕ) (k : ℕ) (c : ℝ)
    (h : Tendsto (fun N : ℕ => prefixSum (fun n => v (n + k)) N /
      ((N : ℝ) * Real.log N)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => prefixSum v N / ((N : ℝ) * Real.log N))
      atTop (𝓝 c) := by
  have heq (N : ℕ) : prefixSum v (N + k) =
      prefixSum v k + prefixSum (fun n => v (n + k)) N := by
    unfold prefixSum
    rw [Nat.add_comm N k, sum_range_add]
    simp only [Nat.add_comm k]
  have hlog := tendsto_log_div_log tendsto_natCast_atTop_atTop
    (tendsto_nat_add_div k) zero_lt_one
  have hrat : Tendsto (fun N : ℕ => ((N : ℝ) * Real.log N) /
      (((N + k : ℕ) : ℝ) * Real.log (N + k : ℕ))) atTop (𝓝 1) := by
    have ht := ((tendsto_nat_add_div k).inv₀ one_ne_zero).mul (hlog.inv₀ one_ne_zero)
    simpa only [inv_one, one_mul, inv_div, div_mul_div_comm] using ht
  have hden : Tendsto (fun N : ℕ => ((N + k : ℕ) : ℝ) * Real.log (N + k : ℕ))
      atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)).atTop_mul_atTop₀
      (tendsto_log_nat_atTop.comp (tendsto_add_atTop_nat k))
  have ht := (h.mul hrat).add
    ((tendsto_const_nhds (x := prefixSum v k)).div_atTop hden)
  simp only [mul_one, add_zero] at ht
  apply (tendsto_add_atTop_iff_nat k).mp
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hl : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
  rw [heq]
  field_simp
  ring

/-- Arbitrary integer intercepts are handled by a finite shift, including all
initial negative or zero values and the `Int.toNat` convention. -/
theorem linear_prefix_limit_int (a : ℕ) (b : ℤ) (ha : 0 < a)
    (hab : IsCoprime (a : ℤ) b) :
    Tendsto (fun N : ℕ => prefixSum (fun n => ((a : ℤ) * n + b).toNat) N /
      ((N : ℝ) * Real.log N)) atTop (𝓝 ((a.totient : ℝ) / a)) := by
  let k : ℕ := b.natAbs + 1
  let B : ℤ := (a : ℤ) * k + b
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hk : (k : ℤ) = |b| + 1 := by simp [k]
  have hB : 0 < B := by
    dsimp only [B]
    have := neg_le_abs b
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    nlinarith
  have hBc : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB.le
  have hBn : 0 < B.toNat := by omega
  have hab' : a.Coprime B.toNat := by
    apply Nat.isCoprime_iff_coprime.mp
    rw [hBc]
    simpa [B, mul_comm] using hab.mul_add_right_right (k : ℤ)
  have heq : (fun n : ℕ => ((a : ℤ) * (n + k : ℕ) + b).toNat) =
      (fun n => a * n + B.toNat) := by
    funext n
    have hi : (a : ℤ) * (n + k : ℕ) + b = ((a * n + B.toNat : ℕ) : ℤ) := by
      push_cast
      rw [hBc]
      dsimp only [B]
      ring
    rw [hi, Int.toNat_natCast]
  apply prefix_limit_of_shift _ k
  simpa only [heq] using linear_prefix_limit_pos a B.toNat ha hBn hab'

/-- The full primitive progression theorem with an arbitrary integer intercept. -/
theorem linear_divisorSum_limit_int (a : ℕ) (b : ℤ) (ha : 0 < a)
    (hab : IsCoprime (a : ℤ) b) :
    Tendsto (fun x : ℝ => divisorSum (fun n => ((a : ℤ) * n + b).toNat) x /
      (x * Real.log x)) atTop (𝓝 ((a.totient : ℝ) / a)) :=
  divisorSum_limit_of_prefix _ _ (linear_prefix_limit_int a b ha hab)

/-- All primitive linear integer polynomials with positive leading coefficient.
The limit is the explicit positive constant `φ(a) / a`. -/
theorem linear_polynomial_limit (a b : ℤ) (ha : 0 < a) (hab : IsCoprime a b) :
    Tendsto (fun x : ℝ => polynomialSum (Polynomial.C a * Polynomial.X + Polynomial.C b) x /
      (x * Real.log x)) atTop (𝓝 ((a.toNat.totient : ℝ) / (a : ℝ))) := by
  have hac : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have han : 0 < a.toNat := by omega
  have har : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast hac
  have hcop : IsCoprime (a.toNat : ℤ) b := by rwa [hac]
  simpa [polynomialSum, Polynomial.eval_add, Polynomial.eval_mul, hac, har] using
    linear_divisorSum_limit_int a.toNat b han hcop

lemma linear_limit_constant_pos (a : ℤ) (ha : 0 < a) :
    0 < (a.toNat.totient : ℝ) / (a : ℝ) := by
  have hac := Int.toNat_of_nonneg ha.le
  have han : 0 < a.toNat := by omega
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr han) (by exact_mod_cast ha)

lemma linear_isCoprime_of_isPrimitive (a b : ℤ)
    (h : (Polynomial.C a * Polynomial.X + Polynomial.C b).IsPrimitive) :
    IsCoprime a b := by
  have hd : Polynomial.C (a.gcd b : ℤ) ∣
      Polynomial.C a * Polynomial.X + Polynomial.C b := by
    apply dvd_add
    · exact dvd_mul_of_dvd_left (map_dvd Polynomial.C (Int.gcd_dvd_left a b)) _
    · exact map_dvd Polynomial.C (Int.gcd_dvd_right a b)
  have hu := h (a.gcd b : ℤ) hd
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  simpa only [Int.natAbs_natCast] using Int.isUnit_iff_natAbs_eq.mp hu

/-- The same theorem with the usual polynomial-primitivity hypothesis. -/
theorem linear_polynomial_limit_of_primitive (a b : ℤ) (ha : 0 < a)
    (hprim : (Polynomial.C a * Polynomial.X + Polynomial.C b).IsPrimitive) :
    Tendsto (fun x : ℝ => polynomialSum (Polynomial.C a * Polynomial.X + Polynomial.C b) x /
      (x * Real.log x)) atTop (𝓝 ((a.toNat.totient : ℝ) / (a : ℝ))) :=
  linear_polynomial_limit a b ha (linear_isCoprime_of_isPrimitive a b hprim)

/-- Every admissible degree-one polynomial satisfies the conjectured asymptotic,
with an explicit positive constant.  This statement is only about degree one. -/
theorem degree_one_limit (f : Polynomial ℤ) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    0 < (f.leadingCoeff.toNat.totient : ℝ) / (f.leadingCoeff : ℝ) ∧
    Tendsto (fun x : ℝ => polynomialSum f x / (x * Real.log x)) atTop
      (𝓝 ((f.leadingCoeff.toNat.totient : ℝ) / (f.leadingCoeff : ℝ))) := by
  obtain ⟨a, ha0, b, rfl⟩ := Polynomial.natDegree_eq_one.mp hdeg
  have ha : 0 < a := by
    by_contra ha
    have ha' : a ≤ -1 := by omega
    have he : ∀ᶠ n : ℤ in atTop, 1 ≤ a * n + b := by simpa using hpos
    obtain ⟨n, hn, hn0, hnb⟩ :=
      (he.and ((eventually_ge_atTop 0).and (eventually_ge_atTop b))).exists
    nlinarith
  have hab := linear_isCoprime_of_isPrimitive a b
    (hirr.isPrimitive (by rw [Polynomial.natDegree_linear ha0]; decide))
  rw [Polynomial.leadingCoeff_linear ha0]
  exact ⟨linear_limit_constant_pos a ha, linear_polynomial_limit a b ha hab⟩

/-- Existential form of the degree-one result; no assertion about higher degree. -/
theorem degree_one_exists_positive_limit (f : Polynomial ℤ) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ => polynomialSum f x / (x * Real.log x))
      atTop (𝓝 c) :=
  ⟨_, (degree_one_limit f hdeg hirr hpos).1, (degree_one_limit f hdeg hirr hpos).2⟩

/-- Natural intercepts, including zero. -/
theorem linear_divisorSum_limit_nat (a b : ℕ) (ha : 0 < a) (hab : a.Coprime b) :
    Tendsto (fun x : ℝ => divisorSum (fun n => a * n + b) x / (x * Real.log x))
      atTop (𝓝 ((a.totient : ℝ) / a)) := by
  simpa only [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast] using
    linear_divisorSum_limit_int a (b : ℤ) ha (Nat.isCoprime_iff_coprime.mpr hab)

/-- The identity progression also gives the standard exact divisor-sum formula.
This specializes mathlib's `sum_Ioc_sigma0_eq_sum_div` to the real endpoint. -/
theorem identity_divisorSum_formula (x : ℝ) :
    divisorSum (fun n => n) x =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, ((⌊x⌋₊ / d : ℕ) : ℝ) := by
  unfold divisorSum prefixSum
  calc
    (∑ n ∈ range (⌊x⌋₊ + 1), (σ 0 n : ℝ)) =
        ∑ n ∈ Ioc 0 ⌊x⌋₊, (σ 0 n : ℝ) := by
      rw [Nat.range_succ_eq_Icc_zero, ← Ioc_insert_left (Nat.zero_le _),
        sum_insert (by simp)]
      simp
    _ = _ := by exact_mod_cast ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div ⌊x⌋₊

/-- In particular, the baseline polynomial `X` has limit one. -/
theorem X_limit :
    Tendsto (fun x : ℝ => polynomialSum Polynomial.X x / (x * Real.log x))
      atTop (𝓝 1) := by
  simpa using linear_polynomial_limit 1 0 (by norm_num) isCoprime_one_left

end Erdos975.LinearCase
