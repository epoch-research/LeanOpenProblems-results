import FormalConjecturesUtil

/-!
# Verified linear subcases of Erdős problem 975

This file is independent of `Submission.Spec`.  The definition `Erdos975Sum` below is copied
from the problem, but no theorem from the problem is imported or assumed.

## Main results

* `erdos975_X`: the full real limit for `f = X` is `1`.
* `erdos975_primitive_linear`: for every `a b : ℤ` with `a > 0` and primitive
  `C a * X + C b`, the full real limit is `linearConstant a.toNat = φ(a) / a`.
* `erdos975_irreducible_linear`: the same result under irreducibility.
* `erdos975_degree_one`: the exact existential conclusion of the original problem when
  `f.natDegree = 1`, under its original irreducibility and eventual-positivity hypotheses.

The proof sums the bounded errors in residue-class counting, and compares coprime harmonic
sums block-by-block with ordinary harmonic numbers.  A fixed prefix handles negative constant
terms, and floor asymptotics transfer the result to the original real-index sum.

No claim is made about higher-degree polynomials or the universal conjecture.
-/

open Filter Real Polynomial Finset
open scoped ArithmeticFunction.sigma Topology

namespace Linear975

/-- The sum in the original problem, including its natural-floor convention. -/
noncomputable def Erdos975Sum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊

/-- The summatory divisor function, with real-valued summands. -/
noncomputable def divisorSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, (σ 0 n : ℝ)

theorem divisorSum_eq_sum_div (N : ℕ) :
    divisorSum N = ∑ d ∈ Finset.Ioc 0 N, ((N / d : ℕ) : ℝ) := by
  unfold divisorSum
  exact_mod_cast ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N

theorem harmonic_eq_sum_Ioc (N : ℕ) :
    (harmonic N : ℝ) = ∑ d ∈ Finset.Ioc 0 N, (d : ℝ)⁻¹ := by
  have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simp only [hI, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem sum_real_div (N : ℕ) :
    (∑ d ∈ Finset.Ioc 0 N, (N : ℝ) / d) = (N : ℝ) * harmonic N := by
  rw [harmonic_eq_sum_Ioc, Finset.mul_sum]
  simp only [div_eq_mul_inv]

/-- Summing the error of natural division costs at most `N`. -/
theorem divisorSum_harmonic_bounds (N : ℕ) :
    (N : ℝ) * harmonic N - N ≤ divisorSum N ∧
      divisorSum N ≤ (N : ℝ) * harmonic N := by
  rw [divisorSum_eq_sum_div]
  constructor
  · calc
      (N : ℝ) * harmonic N - N =
          ∑ d ∈ Finset.Ioc 0 N, ((N : ℝ) / d - 1) := by
        rw [Finset.sum_sub_distrib, sum_real_div]
        simp
      _ ≤ ∑ d ∈ Finset.Ioc 0 N, ((N / d : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        simpa only [Nat.floor_div_eq_div] using
          (Nat.sub_one_lt_floor ((N : ℝ) / d)).le
  · calc
      (∑ d ∈ Finset.Ioc 0 N, ((N / d : ℕ) : ℝ)) ≤
          ∑ d ∈ Finset.Ioc 0 N, (N : ℝ) / d :=
        Finset.sum_le_sum fun _ _ ↦ Nat.cast_div_le
      _ = (N : ℝ) * harmonic N := sum_real_div N

/-- An explicit `O(N)` error bound; it also holds at `N = 0`. -/
theorem divisorSum_log_bounds (N : ℕ) :
    (N : ℝ) * log N - N ≤ divisorSum N ∧
      divisorSum N ≤ (N : ℝ) * log N + N := by
  obtain ⟨hl, hu⟩ := divisorSum_harmonic_bounds N
  have hlog : log (N : ℝ) ≤ harmonic N := by
    simpa only [Nat.floor_natCast] using
      log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
  constructor
  · exact le_trans (sub_le_sub_right
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)) _) hl
  · calc
      divisorSum N ≤ (N : ℝ) * harmonic N := hu
      _ ≤ (N : ℝ) * (1 + log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg N)
      _ = (N : ℝ) * log N + N := by ring

theorem divisorSum_ratio_bounds (N : ℕ) (hN : 2 ≤ N) :
    1 - 1 / log (N : ℝ) ≤ divisorSum N / ((N : ℝ) * log N) ∧
      divisorSum N / ((N : ℝ) * log N) ≤ 1 + 1 / log (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl : 0 < log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hd : 0 < (N : ℝ) * log N := mul_pos hn hl
  obtain ⟨hlo, hhi⟩ := divisorSum_log_bounds N
  constructor
  · calc
      1 - 1 / log (N : ℝ) =
          ((N : ℝ) * log N - N) / ((N : ℝ) * log N) := by
        field_simp
      _ ≤ divisorSum N / ((N : ℝ) * log N) :=
        div_le_div_of_nonneg_right hlo hd.le
  · calc
      divisorSum N / ((N : ℝ) * log N) ≤
          ((N : ℝ) * log N + N) / ((N : ℝ) * log N) :=
        div_le_div_of_nonneg_right hhi hd.le
      _ = 1 + 1 / log (N : ℝ) := by field_simp

/-- The classical summatory-divisor asymptotic, at natural indices. -/
theorem divisorSum_tendsto :
    Tendsto (fun N : ℕ ↦ divisorSum N / ((N : ℝ) * log N)) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun N : ℕ ↦ (1 : ℝ) / log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlo : Tendsto (fun N : ℕ ↦ 1 - 1 / log (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
  have hhi : Tendsto (fun N : ℕ ↦ 1 + 1 / log (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact (divisorSum_ratio_bounds N hN).1
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact (divisorSum_ratio_bounds N hN).2

/-- The normalization is eventually positive. -/
theorem denominator_positive : ∀ᶠ x : ℝ in atTop, 0 < x * log x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact mul_pos (lt_trans zero_lt_one hx) (Real.log_pos hx)

/-- Flooring the real variable does not change the asymptotic normalization. -/
theorem floored_denominator_ratio :
    Tendsto (fun x : ℝ ↦
      ((⌊x⌋₊ : ℝ) * log (⌊x⌋₊ : ℝ)) / (x * log x)) atTop (𝓝 1) := by
  have hf := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have hm := hf.mul (hf.log tendsto_id)
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    (denominator_positive.mono fun _ h ↦ ne_of_gt h)).mp hm

/-- Transfer any natural-index normalized limit to the exact real-index normalization. -/
theorem real_limit_of_natural_limit (A : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ A n / ((n : ℝ) * log (n : ℝ))) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ A ⌊x⌋₊ / (x * log x)) atTop (𝓝 c) := by
  have h₁ := h.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h₂ := h₁.mul floored_denominator_ratio
  simp only [mul_one] at h₂
  apply h₂.congr'
  have hn : ∀ᶠ x : ℝ in atTop,
      (⌊x⌋₊ : ℝ) * log (⌊x⌋₊ : ℝ) ≠ 0 :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_nat_floor_atTop (α := ℝ))).eventually
        (denominator_positive.mono fun _ h ↦ ne_of_gt h)
  filter_upwards [hn] with x hx
  dsimp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hx]

/-- The original sum for `X` includes zero, but `σ 0 0 = 0`. -/
theorem source_sum_X (x : ℝ) : Erdos975Sum X x = divisorSum ⌊x⌋₊ := by
  have hI : Finset.Icc 0 ⌊x⌋₊ = Finset.Iic ⌊x⌋₊ := by ext n; simp
  simpa [Erdos975Sum, divisorSum, hI] using
    (Finset.sum_Ioc_add_eq_sum_Icc (f := fun n : ℕ ↦ (σ 0 n : ℝ))
      (Nat.zero_le ⌊x⌋₊)).symm

/-- **Erdős 975 for `f = X`**, with the explicit constant `c = 1` and a full real limit. -/
theorem erdos975_X :
    Tendsto (fun x : ℝ ↦ Erdos975Sum X x / (x * log x)) atTop (𝓝 1) := by
  simpa only [source_sum_X] using
    real_limit_of_natural_limit divisorSum 1 divisorSum_tendsto

/-- `X` satisfies all three polynomial hypotheses of the original problem. -/
theorem X_admissible :
    (X : ℤ[X]).natDegree ≠ 0 ∧ Irreducible (X : ℤ[X]) ∧
      (∀ᶠ n : ℤ in atTop, 1 ≤ (X : ℤ[X]).eval n) := by
  refine ⟨by simp, Polynomial.irreducible_X, ?_⟩
  simpa only [eval_X] using (eventually_ge_atTop (1 : ℤ))

/-- The existential conclusion of the original problem, for `X`. -/
theorem erdos975_X_exists :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ Erdos975Sum X x / (x * log x)) atTop (𝓝 c) :=
  ⟨1, zero_lt_one, erdos975_X⟩


lemma linear_root_residue (a b d : ℕ) (hd : 0 < d) (had : a.Coprime d) :
    ∃ r : ℕ, ∀ n : ℕ, d ∣ a * n + b ↔ Nat.ModEq d n r := by
  let : NeZero d := ⟨hd.ne'⟩
  let z : ZMod d := -((a : ZMod d)⁻¹ * b)
  have hz : (a : ZMod d) * z + b = 0 := by
    dsimp [z]
    rw [mul_neg, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ had]
    ring
  have hu : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr had
  refine ⟨z.val, fun n ↦ ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [← hz, add_left_inj, hu.mul_right_inj]

/-- A residue class has `N/d + O(1)` representatives in `range N`, uniformly in the residue. -/
lemma residue_count_bounds (d r N : ℕ) (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ (({n ∈ range N | Nat.ModEq d n r}).card : ℝ) ∧
      (({n ∈ range N | Nat.ModEq d n r}).card : ℝ) ≤ (N : ℝ) / d + 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd r]
  have hlo : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
    simpa only [Nat.floor_div_eq_div] using (Nat.sub_one_lt_floor ((N : ℝ) / d)).le
  have hhi : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  split_ifs <;> push_cast <;> constructor <;> linarith

lemma linear_root_count_bounds (a b d N : ℕ) (hd : 0 < d) (had : a.Coprime d) :
    (N : ℝ) / d - 1 ≤ (({n ∈ range N | d ∣ a * n + b}).card : ℝ) ∧
      (({n ∈ range N | d ∣ a * n + b}).card : ℝ) ≤ (N : ℝ) / d + 1 := by
  obtain ⟨r, hr⟩ := linear_root_residue a b d hd had
  simp_rw [hr]
  exact residue_count_bounds d r N hd

lemma linear_divisor_coprime (a b d n : ℕ) (hab : a.Coprime b)
    (hd : d ∣ a * n + b) : a.Coprime d := by
  have h : a.Coprime (a * n + b) := by
    simpa only [add_comm] using (Nat.coprime_add_mul_left_right a b n).mpr hab
  exact h.coprime_dvd_right hd

/-- The harmonic sum restricted to integers coprime to a fixed modulus. -/
noncomputable def coprimeHarmonic (a M : ℕ) : ℝ :=
  ∑ d ∈ (Ioc 0 M).filter (a.Coprime ·), (d : ℝ)⁻¹

noncomputable def linearConstant (a : ℕ) : ℝ := (a.totient : ℝ) / a

lemma linearConstant_pos (a : ℕ) (ha : 0 < a) : 0 < linearConstant a := by
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr ha) (by exact_mod_cast ha)

lemma coprimeHarmonic_split (a M K : ℕ) (hMK : M ≤ K) :
    coprimeHarmonic a K = coprimeHarmonic a M +
      ∑ d ∈ (Ioc M K).filter (a.Coprime ·), (d : ℝ)⁻¹ := by
  simpa only [coprimeHarmonic, sum_filter] using
    (sum_Ioc_consecutive (fun d : ℕ ↦ if a.Coprime d then (d : ℝ)⁻¹ else 0)
      (Nat.zero_le M) hMK).symm

lemma coprimeHarmonic_mono (a : ℕ) : Monotone (coprimeHarmonic a) := by
  intro M K hMK
  rw [coprimeHarmonic_split a M K hMK]
  exact le_add_of_nonneg_right (by positivity)

lemma coprimeHarmonic_tail_bound (a M b : ℕ) :
    coprimeHarmonic a (M + b) ≤ coprimeHarmonic a M + b := by
  rw [coprimeHarmonic_split a M (M + b) (by omega)]
  refine add_le_add le_rfl ?_
  calc
    (∑ d ∈ (Ioc M (M + b)).filter (a.Coprime ·), (d : ℝ)⁻¹) ≤
        ∑ d ∈ Ioc M (M + b), (1 : ℝ) := by
      rw [sum_filter]
      apply sum_le_sum
      intro d hd
      have hd1 : (1 : ℝ) ≤ d := by
        exact_mod_cast (by have := (mem_Ioc.mp hd).1; omega : 1 ≤ d)
      split_ifs
      · exact inv_le_one_of_one_le₀ hd1
      · norm_num
    _ = (b : ℝ) := by simp

lemma coprime_block_card (a k : ℕ) :
    ((Ioc (a * k) (a * (k + 1))).filter (a.Coprime ·)).card = a.totient := by
  have he : a * k + 1 + a = a * (k + 1) + 1 := by ring
  simpa only [he, Ico_add_one_add_one_eq_Ioc] using
    Nat.filter_coprime_Ico_eq_totient a (a * k + 1)

lemma coprime_block_lower (a k : ℕ) :
    linearConstant a * ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      ∑ d ∈ (Ioc (a * k) (a * (k + 1))).filter (a.Coprime ·), (d : ℝ)⁻¹ := by
  calc
    linearConstant a * ((k + 1 : ℕ) : ℝ)⁻¹ =
        ∑ d ∈ (Ioc (a * k) (a * (k + 1))).filter (a.Coprime ·),
          ((a * (k + 1) : ℕ) : ℝ)⁻¹ := by
      simp [linearConstant, coprime_block_card, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd, _⟩ := mem_filter.mp hd
      obtain ⟨hd0, hd1⟩ := mem_Ioc.mp hd
      simpa only [one_div, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using one_div_le_one_div_of_le
        (show (0 : ℝ) < d by exact_mod_cast (by omega : 0 < d))
        (show (d : ℝ) ≤ a * (k + 1) by exact_mod_cast hd1)

lemma coprime_block_upper (a k : ℕ) (ha : 0 < a) (hk : 0 < k) :
    (∑ d ∈ (Ioc (a * k) (a * (k + 1))).filter (a.Coprime ·), (d : ℝ)⁻¹) ≤
      linearConstant a * (k : ℝ)⁻¹ := by
  calc
    (∑ d ∈ (Ioc (a * k) (a * (k + 1))).filter (a.Coprime ·), (d : ℝ)⁻¹) ≤
        ∑ d ∈ (Ioc (a * k) (a * (k + 1))).filter (a.Coprime ·),
          ((a * k : ℕ) : ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      have hkd := (mem_Ioc.mp (mem_filter.mp hd).1).1
      simpa only [one_div, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using one_div_le_one_div_of_le
        (show (0 : ℝ) < (a * k : ℕ) by exact_mod_cast Nat.mul_pos ha hk)
        (show ((a * k : ℕ) : ℝ) ≤ d by exact_mod_cast hkd.le)
    _ = linearConstant a * (k : ℝ)⁻¹ := by
      simp [linearConstant, coprime_block_card, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

lemma coprimeHarmonic_mul_lower (a N : ℕ) :
    linearConstant a * harmonic N ≤ coprimeHarmonic a (a * N) := by
  induction N with
  | zero => simp [coprimeHarmonic]
  | succ N ih =>
    rw [coprimeHarmonic_split a (a * N) (a * (N + 1)) (Nat.mul_le_mul_left a (Nat.le_succ N))]
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add]
    exact add_le_add ih (coprime_block_lower a N)

lemma coprimeHarmonic_mul_upper_aux (a : ℕ) (ha : 0 < a) (N : ℕ) :
    coprimeHarmonic a (a * (N + 1)) ≤ linearConstant a * harmonic N + a := by
  induction N with
  | zero =>
    simpa [coprimeHarmonic] using coprimeHarmonic_tail_bound a 0 a
  | succ N ih =>
    rw [coprimeHarmonic_split a (a * (N + 1)) (a * (N + 1 + 1))
      (Nat.mul_le_mul_left a (Nat.le_succ (N + 1)))]
    calc
      _ ≤ (linearConstant a * harmonic N + a) +
          linearConstant a * ((N + 1 : ℕ) : ℝ)⁻¹ :=
        add_le_add ih (coprime_block_upper a (N + 1) ha (by omega))
      _ = linearConstant a * harmonic (N + 1) + a := by
        rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
        ring

/-- The coefficient of the logarithm is `φ(a)/a`; the bounded error is uniform in `N`. -/
lemma coprimeHarmonic_bounds (a b N : ℕ) (ha : 0 < a) :
    linearConstant a * harmonic N ≤ coprimeHarmonic a (a * N + b) ∧
      coprimeHarmonic a (a * N + b) ≤ linearConstant a * harmonic N + (a + b) := by
  constructor
  · exact (coprimeHarmonic_mul_lower a N).trans (coprimeHarmonic_mono a (by omega))
  · calc
      coprimeHarmonic a (a * N + b) ≤ coprimeHarmonic a (a * N) + b :=
        coprimeHarmonic_tail_bound a (a * N) b
      _ ≤ coprimeHarmonic a (a * (N + 1)) + b :=
        add_le_add
          (coprimeHarmonic_mono a (Nat.mul_le_mul_left a (Nat.le_succ N))) le_rfl
      _ ≤ linearConstant a * harmonic N + (a + b) := by
        have := coprimeHarmonic_mul_upper_aux a ha N
        linarith

/-- The positive-index sum for a natural affine function. -/
noncomputable def linearDivisorSum (a b N : ℕ) : ℝ :=
  ∑ n ∈ range N, (σ 0 (a * (n + 1) + b) : ℝ)

lemma linearDivisorSum_eq_root_count (a b N : ℕ) (ha : 0 < a) (hab : a.Coprime b) :
    linearDivisorSum a b N =
      ∑ d ∈ (Ioc 0 (a * N + b)).filter (a.Coprime ·),
        (({n ∈ range N | d ∣ a * n + (a + b)}).card : ℝ) := by
  unfold linearDivisorSum
  calc
    (∑ n ∈ range N, (σ 0 (a * (n + 1) + b) : ℝ)) =
        ∑ n ∈ range N, ∑ d ∈ (Ioc 0 (a * N + b)).filter (a.Coprime ·),
          if d ∣ a * n + (a + b) then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      have hnN : n + 1 ≤ N := Nat.succ_le_of_lt (mem_range.mp hn)
      have hm : 0 < a * (n + 1) + b := by positivity
      have hmM : a * (n + 1) + b ≤ a * N + b := by gcongr
      have he : a * (n + 1) + b = a * n + (a + b) := by ring
      have hdv : (a * (n + 1) + b).divisors =
          ((Ioc 0 (a * N + b)).filter (a.Coprime ·)).filter
            (fun d ↦ d ∣ a * n + (a + b)) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
        constructor
        · rintro ⟨hd, hm0⟩
          refine ⟨⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd, hm0⟩),
            (Nat.le_of_dvd hm hd).trans hmM⟩,
            linear_divisor_coprime a b d (n + 1) hab hd⟩, ?_⟩
          rwa [← he]
        · rintro ⟨_, hd⟩
          exact ⟨by rwa [he], hm.ne'⟩
      simp only [ArithmeticFunction.sigma_zero_apply, sum_boole, hdv]
    _ = _ := by rw [sum_comm]; simp only [sum_boole]

/-- Summing the uniform residue-class error gives an explicit linear error. -/
lemma linearDivisorSum_harmonic_bounds (a b N : ℕ) (ha : 0 < a) (hab : a.Coprime b) :
    (N : ℝ) * coprimeHarmonic a (a * N + b) - (a * N + b) ≤ linearDivisorSum a b N ∧
      linearDivisorSum a b N ≤ (N : ℝ) * coprimeHarmonic a (a * N + b) + (a * N + b) := by
  rw [linearDivisorSum_eq_root_count a b N ha hab]
  have hcard : (((Ioc 0 (a * N + b)).filter (a.Coprime ·)).card : ℝ) ≤ a * N + b := by
    have hc : ((Ioc 0 (a * N + b)).filter (a.Coprime ·)).card ≤ a * N + b := by
      simpa using (card_filter_le (Ioc 0 (a * N + b)) (a.Coprime ·))
    exact_mod_cast hc
  have hsum : (∑ d ∈ (Ioc 0 (a * N + b)).filter (a.Coprime ·), (N : ℝ) / d) =
      (N : ℝ) * coprimeHarmonic a (a * N + b) := by
    simp only [coprimeHarmonic, mul_sum, div_eq_mul_inv]
  constructor
  · calc
      _ ≤ (N : ℝ) * coprimeHarmonic a (a * N + b) -
          (((Ioc 0 (a * N + b)).filter (a.Coprime ·)).card : ℝ) := by linarith
      _ = ∑ d ∈ (Ioc 0 (a * N + b)).filter (a.Coprime ·), ((N : ℝ) / d - 1) := by
        rw [sum_sub_distrib, hsum]
        simp
      _ ≤ _ := by
        apply sum_le_sum
        intro d hd
        exact (linear_root_count_bounds a (a + b) d N
          (mem_Ioc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2).1
  · calc
      _ ≤ ∑ d ∈ (Ioc 0 (a * N + b)).filter (a.Coprime ·), ((N : ℝ) / d + 1) := by
        apply sum_le_sum
        intro d hd
        exact (linear_root_count_bounds a (a + b) d N
          (mem_Ioc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2).2
      _ = (N : ℝ) * coprimeHarmonic a (a * N + b) +
          (((Ioc 0 (a * N + b)).filter (a.Coprime ·)).card : ℝ) := by
        rw [sum_add_distrib, hsum]
        simp
      _ ≤ _ := by linarith

lemma linearDivisorSum_log_bounds (a b N : ℕ) (ha : 0 < a) (hab : a.Coprime b)
    (hN : 1 ≤ N) :
    linearConstant a * (N : ℝ) * log N - (linearConstant a + 2 * a + 2 * b) * N ≤
      linearDivisorSum a b N ∧
    linearDivisorSum a b N ≤
      linearConstant a * (N : ℝ) * log N + (linearConstant a + 2 * a + 2 * b) * N := by
  have hc := (linearConstant_pos a ha).le
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : log (N : ℝ) ≤ harmonic N := by
    simpa only [Nat.floor_natCast] using log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
  have hlog' := harmonic_le_one_add_log N
  obtain ⟨hrl, hru⟩ := linearDivisorSum_harmonic_bounds a b N ha hab
  obtain ⟨hhl, hhu⟩ := coprimeHarmonic_bounds a b N ha
  have h₁ := mul_le_mul_of_nonneg_left hhl (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h₂ := mul_le_mul_of_nonneg_left hhu (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h₃ := mul_le_mul_of_nonneg_left hlog (mul_nonneg hc (Nat.cast_nonneg N))
  have h₄ := mul_le_mul_of_nonneg_left hlog' (mul_nonneg hc (Nat.cast_nonneg N))
  have hbN : (b : ℝ) ≤ b * (N : ℝ) := by nlinarith [Nat.cast_nonneg b (α := ℝ)]
  constructor <;> nlinarith [Nat.cast_nonneg a (α := ℝ), Nat.cast_nonneg b (α := ℝ)]

/-- All coprime natural affine functions with positive slope have the predicted asymptotic. -/
lemma linearDivisorSum_tendsto (a b : ℕ) (ha : 0 < a) (hab : a.Coprime b) :
    Tendsto (fun N : ℕ ↦ linearDivisorSum a b N / ((N : ℝ) * log N))
      atTop (𝓝 (linearConstant a)) := by
  let K : ℝ := linearConstant a + 2 * a + 2 * b
  have hsmall : Tendsto (fun N : ℕ ↦ K / log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlo : Tendsto (fun N : ℕ ↦ linearConstant a - K / log (N : ℝ))
      atTop (𝓝 (linearConstant a)) := by
    simpa using (tendsto_const_nhds (x := linearConstant a)).sub hsmall
  have hhi : Tendsto (fun N : ℕ ↦ linearConstant a + K / log (N : ℝ))
      atTop (𝓝 (linearConstant a)) := by
    simpa using (tendsto_const_nhds (x := linearConstant a)).add hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hl : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    calc
      linearConstant a - K / log (N : ℝ) =
          (linearConstant a * N * log N - K * N) / ((N : ℝ) * log N) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (linearDivisorSum_log_bounds a b N ha hab (by omega)).1 (mul_pos hn hl).le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hl : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    calc
      _ ≤ (linearConstant a * N * log N + K * N) / ((N : ℝ) * log N) :=
        div_le_div_of_nonneg_right (linearDivisorSum_log_bounds a b N ha hab (by omega)).2
          (mul_pos hn hl).le
      _ = linearConstant a + K / log (N : ℝ) := by field_simp

/-- A fixed translation does not change the `x log x` normalization. -/
lemma shifted_denominator_ratio (k : ℝ) :
    Tendsto (fun x : ℝ ↦ ((x + k) * log (x + k)) / (x * log x)) atTop (𝓝 1) := by
  have he : Asymptotics.IsEquivalent atTop (fun x : ℝ ↦ x + k) (fun x : ℝ ↦ x) :=
    Asymptotics.IsEquivalent.refl.add_const_of_norm_tendsto_atTop
      (by simpa only [Function.comp_def] using tendsto_norm_atTop_atTop)
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    (denominator_positive.mono fun _ h ↦ ne_of_gt h)).mp (he.mul (he.log tendsto_id))

lemma natural_limit_of_shifted (A : ℕ → ℝ) (c : ℝ) (k : ℕ)
    (h : Tendsto (fun N : ℕ ↦ A (N + k) / ((N : ℝ) * log N)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ A N / ((N : ℝ) * log N)) atTop (𝓝 c) := by
  have hr : Tendsto (fun N : ℕ ↦
      (((N + k : ℕ) : ℝ) * log ((N + k : ℕ) : ℝ)) / ((N : ℝ) * log N))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.cast_add] using
      (shifted_denominator_ratio (k : ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (tendsto_add_atTop_iff_nat k).mp
  have ht := h.div hr (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at ht
  apply ht.congr'
  have hn : ∀ᶠ N : ℕ in atTop, (N : ℝ) * log N ≠ 0 :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (denominator_positive.mono fun _ h ↦ ne_of_gt h)
  filter_upwards [hn] with N hN
  exact div_div_div_cancel_right₀ hN _ _

lemma fixed_prefix_natural_vanishes (K : ℝ) :
    Tendsto (fun N : ℕ ↦ K / ((N : ℝ) * log N)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- The original summand and zero-inclusive convention, at a natural upper index. -/
noncomputable def naturalSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)

lemma source_sum_natural (f : ℤ[X]) (x : ℝ) :
    Erdos975Sum f x = naturalSum f ⌊x⌋₊ := by
  simp only [Erdos975Sum, naturalSum, Nat.range_succ_eq_Iic]

/-- A fixed prefix handles every integer constant term, including negative ones. -/
lemma naturalSum_linear_tendsto (a b : ℤ) (ha : 0 < a) (hab : IsCoprime a b) :
    Tendsto (fun N : ℕ ↦ naturalSum (C a * X + C b) N / ((N : ℝ) * log N))
      atTop (𝓝 (linearConstant a.toNat)) := by
  let A : ℕ := a.toNat
  let k : ℕ := b.natAbs
  let B : ℕ := (a * (k : ℤ) + b).toNat
  have hA : (A : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hApos : 0 < A := by omega
  have hbk : -(k : ℤ) ≤ b := by
    simpa only [k, Int.natCast_natAbs] using neg_abs_le b
  have hBnonneg : 0 ≤ a * (k : ℤ) + b := by
    have hak : (k : ℤ) ≤ a * k := by nlinarith [Int.natCast_nonneg k]
    linarith
  have hB : (B : ℤ) = a * (k : ℤ) + b := Int.toNat_of_nonneg hBnonneg
  have hAB : A.Coprime B := by
    have hi : IsCoprime (A : ℤ) (B : ℤ) := by
      rw [hA, hB]
      simpa only [add_comm] using hab.add_mul_left_right (k : ℤ)
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hi
  have hsplit (N : ℕ) : naturalSum (C a * X + C b) (N + k) =
      naturalSum (C a * X + C b) k + linearDivisorSum A B N := by
    unfold naturalSum linearDivisorSum
    rw [show N + k + 1 = (k + 1) + N by omega, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro n _
    have he : a * ((k + 1 + n : ℕ) : ℤ) + b = ((A * (n + 1) + B : ℕ) : ℤ) := by
      push_cast
      rw [hA, hB]
      ring
    simp only [eval_add, eval_mul, eval_C, eval_X, he, Nat.floor_natCast]
  apply natural_limit_of_shifted (naturalSum (C a * X + C b)) (linearConstant A) k
  have ht := (fixed_prefix_natural_vanishes (naturalSum (C a * X + C b) k)).add
    (linearDivisorSum_tendsto A B hApos hAB)
  simpa only [zero_add, hsplit, add_div] using ht

/-- Every primitive affine function with positive integer slope has constant `φ(a)/a`. -/
theorem erdos975_linear_of_isCoprime (a b : ℤ) (ha : 0 < a) (hab : IsCoprime a b) :
    Tendsto (fun x : ℝ ↦ Erdos975Sum (C a * X + C b) x / (x * log x))
      atTop (𝓝 (linearConstant a.toNat)) := by
  simpa only [source_sum_natural] using
    real_limit_of_natural_limit (naturalSum (C a * X + C b)) (linearConstant a.toNat)
      (naturalSum_linear_tendsto a b ha hab)

lemma linear_isCoprime_of_isPrimitive (a b : ℤ)
    (hprim : (C a * X + C b).IsPrimitive) : IsCoprime a b := by
  apply IsRelPrime.isCoprime
  intro d hda hdb
  obtain ⟨u, hu⟩ := hda
  obtain ⟨v, hv⟩ := hdb
  apply hprim d
  refine ⟨C u * X + C v, ?_⟩
  rw [hu, hv]
  simp only [map_mul]
  ring

/-- The full real limit for every primitive integer linear polynomial with positive slope. -/
theorem erdos975_primitive_linear (a b : ℤ) (ha : 0 < a)
    (hprim : (C a * X + C b).IsPrimitive) :
    Tendsto (fun x : ℝ ↦ Erdos975Sum (C a * X + C b) x / (x * log x))
      atTop (𝓝 (linearConstant a.toNat)) :=
  erdos975_linear_of_isCoprime a b ha (linear_isCoprime_of_isPrimitive a b hprim)

/-- In particular, the original conclusion holds for every positive-slope irreducible linear. -/
theorem erdos975_irreducible_linear (a b : ℤ) (ha : 0 < a)
    (hirr : Irreducible (C a * X + C b)) :
    Tendsto (fun x : ℝ ↦ Erdos975Sum (C a * X + C b) x / (x * log x))
      atTop (𝓝 (linearConstant a.toNat)) := by
  apply erdos975_primitive_linear a b ha
  apply hirr.isPrimitive
  rw [natDegree_linear ha.ne']
  norm_num

/-- The constant in the positive-slope linear case is strictly positive. -/
lemma linearConstant_int_pos (a : ℤ) (ha : 0 < a) : 0 < linearConstant a.toNat := by
  apply linearConstant_pos
  omega

/-- The exact existential conclusion of the problem for all positive-slope irreducible linears. -/
theorem erdos975_irreducible_linear_exists (a b : ℤ) (ha : 0 < a)
    (hirr : Irreducible (C a * X + C b)) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ ↦ Erdos975Sum (C a * X + C b) x / (x * log x)) atTop (𝓝 c) :=
  ⟨linearConstant a.toNat, linearConstant_int_pos a ha,
    erdos975_irreducible_linear a b ha hirr⟩

/-- Every integer translate of `X` has constant exactly `1`. -/
theorem erdos975_X_add_C (b : ℤ) :
    Tendsto (fun x : ℝ ↦ Erdos975Sum (X + C b) x / (x * log x)) atTop (𝓝 1) := by
  simpa [linearConstant] using
    erdos975_linear_of_isCoprime 1 b zero_lt_one ⟨1, 0, by ring⟩

lemma linear_slope_pos_of_eventually_pos (a b : ℤ) (ha : a ≠ 0)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ a * n + b) : 0 < a := by
  have hgood : ∀ᶠ n : ℤ in atTop, 1 ≤ a * n + b ∧ 0 ≤ n ∧ b + 1 ≤ n := by
    filter_upwards [hpos, eventually_ge_atTop (0 : ℤ), eventually_ge_atTop (b + 1)]
      with n hn hn0 hnb
    exact ⟨hn, hn0, hnb⟩
  obtain ⟨n, hn, hn0, hnb⟩ := hgood.exists
  by_contra! h
  have ha1 : a + 1 ≤ 0 := by omega
  nlinarith [mul_nonpos_of_nonpos_of_nonneg ha1 hn0]

lemma degree_one_eq_linear (f : ℤ[X]) (hd : f.natDegree = 1) :
    f = C f.leadingCoeff * X + C (f.coeff 0) := by
  have hc : f.coeff 1 = f.leadingCoeff := by rw [← hd]; exact coeff_natDegree
  simpa only [hc] using eq_X_add_C_of_natDegree_le_one hd.le

lemma degree_one_leadingCoeff_pos (f : ℤ[X]) (hd : f.natDegree = 1)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) : 0 < f.leadingCoeff := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  apply linear_slope_pos_of_eventually_pos f.leadingCoeff (f.coeff 0)
    (leadingCoeff_ne_zero.mpr hf0)
  filter_upwards [hpos] with n hn
  rwa [degree_one_eq_linear f hd, eval_add, eval_mul, eval_C, eval_X, eval_C] at hn

/-- The full degree-one subcase, with its explicit constant determined by the leading coefficient. -/
theorem erdos975_degree_one_limit (f : ℤ[X]) (hd : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun x : ℝ ↦ Erdos975Sum f x / (x * log x))
      atTop (𝓝 (linearConstant f.leadingCoeff.toNat)) := by
  have he := degree_one_eq_linear f hd
  have hi : Irreducible (C f.leadingCoeff * X + C (f.coeff 0)) := he ▸ hirr
  simpa only [← he] using erdos975_irreducible_linear f.leadingCoeff (f.coeff 0)
    (degree_one_leadingCoeff_pos f hd hpos) hi

/-- Erdős 975 restricted to degree one.  No assertion about higher degrees is made. -/
theorem erdos975_degree_one (f : ℤ[X]) (hd : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) :=
  ⟨linearConstant f.leadingCoeff.toNat,
    linearConstant_int_pos _ (degree_one_leadingCoeff_pos f hd hpos),
    erdos975_degree_one_limit f hd hirr hpos⟩


end Linear975
