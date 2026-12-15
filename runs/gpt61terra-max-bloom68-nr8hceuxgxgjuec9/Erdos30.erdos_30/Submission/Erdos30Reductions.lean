import FormalConjecturesUtil

/-!
# Reductions for the two-sided Erdős 30 assertion

This module does not import `Submission.Spec` or either of its stubbed proofs.
`htest` is defined by the same expression as `Erdos30.h` in that file, and `P`
is its conjectured two-sided big-O proposition, not a proof of it.  The
square reduction uses only monotonicity of `htest` and interpolation between
consecutive integer squares.
-/

namespace Erdos30Reductions

open Filter Asymptotics

/-- Maximum cardinality of a Sidon subset of the interval `[1, N]`. -/
noncomputable abbrev htest (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/-- Signed error; the bounds below control its absolute value. -/
noncomputable def error (N : ℕ) : ℝ := (htest N : ℝ) - Real.sqrt (N : ℝ)

/-- The exact two-sided big-O assertion in `Submission.Spec`, stated independently. -/
noncomputable def P : Prop :=
  ∀ ε : ℝ, 0 < ε → error =O[atTop] (fun N : ℕ => (N : ℝ)^ε)

/-- The big-O condition, with its constant and threshold made explicit. -/
theorem P_iff_explicit :
    P ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(htest N : ℝ) - Real.sqrt (N : ℝ)| ≤ C * (N : ℝ)^ε := by
  change (∀ ε : ℝ, 0 < ε → (fun N : ℕ => (htest N : ℝ) - Real.sqrt (N : ℝ))
    =O[atTop] (fun N : ℕ => (N : ℝ)^ε)) ↔ _
  simp only [Asymptotics.isBigO_iff', Filter.eventually_atTop, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- Taking the maximum over a larger interval cannot decrease the maximum. -/
theorem htest_mono : Monotone htest := by
  intro m n hmn
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc le_rfl hmn
  unfold htest Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro A hA
  obtain ⟨hA, hs⟩ := Finset.mem_filter.mp hA
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans hsub), hs⟩

/-- Powers with smaller exponent are little-o of powers with larger exponent. -/
private theorem nat_rpow_little_o {a b : ℝ} (hab : a < b) :
    (fun n : ℕ => (n : ℝ)^a) =o[atTop] (fun n => (n : ℝ)^b) := by
  have hdenom : ∀ᶠ n : ℕ in atTop, (n : ℝ)^b ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) b).ne'
  apply (Asymptotics.isLittleO_iff_tendsto' (hdenom.mono (fun n hn hzero => (hn hzero).elim))).2
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simpa only [neg_sub, Function.comp_apply] using (Real.rpow_sub hnR a b)

/-- Quantifying over all positive exponents makes big-O equivalent to little-o. -/
theorem P_iff_little_o :
    P ↔ ∀ ε : ℝ, 0 < ε → error =o[atTop] (fun n : ℕ => (n : ℝ)^ε) := by
  change (∀ ε : ℝ, 0 < ε → error =O[atTop] (fun n : ℕ => (n : ℝ)^ε)) ↔ _
  constructor
  · intro h ε hε
    exact (h (ε/2) (by linarith)).trans_isLittleO (nat_rpow_little_o (by linarith))
  · intro h ε hε
    exact (h ε hε).isBigO

/-- The constant can be replaced by one, and the inequality made strict, eventually. -/
theorem P_iff_eventual_unit :
    P ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |error n| < (n : ℝ)^ε := by
  constructor
  · intro h ε hε
    have hb := Asymptotics.isLittleO_iff.mp ((P_iff_little_o.mp h) ε hε)
      (show 0 < (1/2 : ℝ) by norm_num)
    filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hp : (0 : ℝ) < (n : ℝ)^ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) ε
    simp only [Real.norm_eq_abs, abs_of_pos hp] at hn
    nlinarith
  · intro h ε hε
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [h ε hε] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)]
    exact hn.le

/-- It is enough, and necessary, to check the error at integer squares. -/
theorem P_iff_squares :
    P ↔ ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      |(htest (m^2) : ℝ) - (m : ℝ)| < (m : ℝ)^δ := by
  constructor
  · intro h δ hδ
    have hg := (P_iff_eventual_unit.mp h) (δ/2) (by linarith)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hg
    apply Filter.eventually_atTop.mpr
    refine ⟨N₀, ?_⟩
    intro m hm
    have hm2 : N₀ ≤ m^2 := hm.trans (Nat.le_self_pow (by decide) m)
    have hb := hN₀ (m^2) hm2
    have hpow : (((m^2 : ℕ) : ℝ) ^ (δ/2)) = (m : ℝ)^δ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
      congr 1
      ring
    have hsqrt : Real.sqrt (((m^2 : ℕ) : ℝ)) = (m : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)]
    dsimp [error] at hb
    rwa [hsqrt, hpow] at hb
  · intro hsquare ε hε
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hsquare ε hε)
    apply Asymptotics.IsBigO.of_bound (2 : ℝ)
    apply Filter.eventually_atTop.mpr
    refine ⟨max 2 (M^2), ?_⟩
    intro n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    let m := Nat.sqrt n
    have hm : M ≤ m := Nat.le_sqrt'.mpr ((le_max_right _ _).trans hn)
    have hmsq : m^2 ≤ n := Nat.sqrt_le' n
    have hmp1sq : n ≤ (m+1)^2 := by
      have := Nat.lt_succ_sqrt' n
      dsimp [m] at *
      omega
    have hbot := hM m hm
    have htop := hM (m+1) (by omega)
    have hhnat_lo : htest (m^2) ≤ htest n := htest_mono hmsq
    have hhnat_hi : htest n ≤ htest ((m+1)^2) := htest_mono hmp1sq
    have hhreal_lo : (htest (m^2) : ℝ) ≤ (htest n : ℝ) := by exact_mod_cast hhnat_lo
    have hhreal_hi : (htest n : ℝ) ≤ (htest ((m+1)^2) : ℝ) := by exact_mod_cast hhnat_hi
    have hrlo : (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.nat_sqrt_le_real_sqrt
    have hrhi : Real.sqrt (n : ℝ) < (m : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
    have hmlen : m ≤ n := Nat.sqrt_le_self n
    have hmpluslen : m+1 ≤ n := Nat.sqrt_lt_self (by omega)
    have hmR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmlen
    have hmpR : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmpluslen
    have hp0 : (m : ℝ)^ε ≤ (n : ℝ)^ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hmR hε.le
    have hp1 : ((m : ℝ)+1)^ε ≤ (n : ℝ)^ε :=
      Real.rpow_le_rpow (by positivity) hmpR hε.le
    have hone : (1 : ℝ) ≤ (n : ℝ)^ε :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) hε.le
    have hbot' := (abs_lt.mp hbot).1
    have htop' := (abs_lt.mp htop).2
    simp only [Nat.cast_add, Nat.cast_one] at htop'
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)]
    dsimp [error]
    rw [abs_le]
    constructor <;> linarith

/-- Exact disproof criterion: a fixed positive power occurs as a two-sided error
at arbitrarily large arguments.  The coefficient one is without loss. -/
theorem not_P_iff_polynomial_error :
    ¬ P ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      (N : ℝ)^ε ≤ |(htest N : ℝ) - Real.sqrt (N : ℝ)| := by
  rw [P_iff_eventual_unit]
  simp only [error, not_forall, Filter.not_eventually, not_lt, exists_prop,
    Filter.frequently_atTop]

/-- The disproof criterion may equivalently be witnessed on integer squares. -/
theorem not_P_iff_squares :
    ¬ P ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      (m : ℝ)^δ ≤ |(htest (m^2) : ℝ) - (m : ℝ)| := by
  rw [P_iff_squares]
  simp only [not_forall, Filter.not_eventually, not_lt, exists_prop,
    Filter.frequently_atTop]

#print axioms P_iff_explicit
#print axioms P_iff_little_o
#print axioms P_iff_eventual_unit
#print axioms P_iff_squares
#print axioms not_P_iff_polynomial_error
#print axioms not_P_iff_squares

end Erdos30Reductions
