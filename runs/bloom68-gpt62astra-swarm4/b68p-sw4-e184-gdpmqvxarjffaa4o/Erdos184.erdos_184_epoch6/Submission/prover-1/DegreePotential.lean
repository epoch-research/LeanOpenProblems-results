import FormalConjecturesUtil

/-!
# A bounded degree potential

The exponent `10000 / 9999` is chosen so that the weight series converges, yet a vertex
with `d ^ 10000 < t ^ 9999` has weight at least `12 / t` when `t ≥ 1`. This makes the
cardinality estimate independent of any lower cutoff on `t`.
-/

namespace EG184

/-- The maximum with one keeps the weight positive and finite even at degree zero. -/
noncomputable def degWeight (d : ℕ) : ℝ :=
  12 / (max 1 d : ℕ) ^ (10000 / 9999 : ℝ)

@[simp] theorem degWeight_zero : degWeight 0 = 12 := by simp [degWeight]

theorem degWeight_pos (d : ℕ) : 0 < degWeight d := by
  have hd : 0 < max 1 d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact div_pos (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _)

theorem degWeight_nonneg (d : ℕ) : 0 ≤ degWeight d := (degWeight_pos d).le

theorem degWeight_summable : Summable degWeight := by
  have hp : (1 : ℝ) < 10000 / 9999 := by norm_num
  apply ((Real.summable_nat_rpow_inv.mpr hp).mul_left 12).congr_atTop
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with d hd
  simp [degWeight, max_eq_right hd, div_eq_mul_inv]

/-- Credit at degree `d` pays for the last weight in each strict degree drop. -/
noncomputable def degCredit : ℕ → ℝ
  | 0 => 0
  | d + 1 => degCredit d + degWeight (d + 1)

@[simp] theorem degCredit_zero : degCredit 0 = 0 := rfl

@[simp] theorem degCredit_succ (d : ℕ) :
    degCredit (d + 1) = degCredit d + degWeight (d + 1) := rfl

theorem credit_mono : Monotone degCredit :=
  monotone_nat_of_le_succ fun d => le_add_of_nonneg_right (degWeight_nonneg (d + 1))

theorem degCredit_nonneg (d : ℕ) : 0 ≤ degCredit d := credit_mono (Nat.zero_le d)

theorem weight_le_credit_drop {d e : ℕ} (h : e < d) :
    degCredit e + degWeight d ≤ degCredit d := by
  cases d with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ d => exact add_le_add_left (credit_mono (Nat.le_of_lt_succ h)) _

theorem degCredit_eq_sum (d : ℕ) : degCredit d = ∑ k ∈ Finset.Icc 1 d, degWeight k := by
  induction d with
  | zero => simp
  | succ d ih => rw [degCredit_succ, Finset.sum_Icc_succ_top (Nat.succ_pos d), ih]

/-- A single absolute bound for all the cumulative credits. -/
noncomputable def creditBound : ℝ := ∑' k, degWeight k

theorem creditBound_nonneg : 0 ≤ creditBound := tsum_nonneg degWeight_nonneg

theorem credit_le (d : ℕ) : degCredit d ≤ creditBound := by
  rw [degCredit_eq_sum]
  exact degWeight_summable.sum_le_tsum _ (fun k _ => degWeight_nonneg k)

theorem degWeight_partial_sums_bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, (∑ k ∈ Finset.Icc 1 d, degWeight k) ≤ K :=
  ⟨creditBound, creditBound_nonneg, fun d => degCredit_eq_sum d ▸ credit_le d⟩

/-- Each vertex below the integer power threshold costs at least `12 / t` in weight.
The weak bound also covers `d = 0`, `t = 1`, when the denominator is exactly one. -/
theorem degWeight_ge_of_low {t d : ℕ} (ht : 0 < t) (hlow : d ^ 10000 < t ^ 9999) :
    12 / (t : ℝ) ≤ degWeight d := by
  have hpos : 0 < max 1 d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos) _)
  by_cases hd : 1 ≤ d
  · rw [max_eq_right hd]
    apply le_of_pow_le_pow_left₀ (n := 9999) (by decide) (Nat.cast_nonneg t)
    have hexp : (10000 / 9999 : ℝ) * (9999 : ℕ) = (10000 : ℕ) := by norm_num
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d), hexp, Real.rpow_natCast]
    exact_mod_cast hlow.le
  · have hd0 : d = 0 := by omega
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from ht)
    simpa [hd0] using ht1

/-- The full filtered set of heavy vertices suffices. No nonemptiness or containment
hypotheses on the two finsets are needed for this numerical estimate. -/
theorem card_le_twelve_mul_filter_heavy {V : Type*} (R S : Finset V) (d : V → ℕ)
    (hRS : S.card ≤ 3 * R.card) (hsum : (∑ v ∈ R, degWeight (d v)) < 1) :
    S.card ≤ 12 * (R.filter (fun v => S.card ^ 9999 ≤ (d v) ^ 10000)).card := by
  obtain ht | ht := Nat.eq_zero_or_pos S.card
  · rw [ht]
    exact Nat.zero_le _
  let p (v : V) := S.card ^ 9999 ≤ (d v) ^ 10000
  let L := R.filter (fun v => ¬ p v)
  have hcost : (L.card : ℝ) * (12 / (S.card : ℝ)) < 1 := calc
    _ = ∑ _v ∈ L, (12 / (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ L, degWeight (d v) := Finset.sum_le_sum fun v hv =>
      degWeight_ge_of_low ht (lt_of_not_ge (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v ∈ R, degWeight (d v) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun v _ _ => degWeight_nonneg (d v))
    _ < 1 := hsum
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr ht), one_mul] at hcost
  have hlow : L.card * 12 < S.card := by exact_mod_cast hcost
  have hpartition : (R.filter p).card + L.card = R.card :=
    Finset.card_filter_add_card_filter_not p
  change S.card ≤ 12 * (R.filter p).card
  omega

/-- Small weight on a sufficiently large `R` supplies a large subset of high-degree vertices. -/
theorem dense_or_heavy {V : Type*} (R S : Finset V) (d : V → ℕ) (_hR : R.Nonempty)
    (hRS : S.card ≤ 3 * R.card) (hsum : (∑ v ∈ R, degWeight (d v)) < 1) :
    ∃ A ⊆ R, S.card ≤ 12 * A.card ∧ ∀ v ∈ A, S.card ^ 9999 ≤ (d v) ^ 10000 :=
  ⟨R.filter (fun v => S.card ^ 9999 ≤ (d v) ^ 10000), Finset.filter_subset _ _,
    card_le_twelve_mul_filter_heavy R S d hRS hsum, fun _ hv => (Finset.mem_filter.mp hv).2⟩

end EG184
