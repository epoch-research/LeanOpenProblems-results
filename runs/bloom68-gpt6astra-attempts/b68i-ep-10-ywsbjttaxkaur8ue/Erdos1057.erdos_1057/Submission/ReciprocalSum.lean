import FormalConjecturesUtil

/-!
# A finite reciprocal-power sum from an explicit tail counting bound

No primality assumption is used. Dyadic bins give a bound uniform in the finite
set, including its largest element. The constant is deliberately not optimized.
-/

open scoped BigOperators

namespace ReciprocalSum

/-- The constant in the dyadic reciprocal-sum bound. -/
noncomputable def dyadicConstant (η : ℝ) : ℝ :=
  2 / (1 - (2 : ℝ) ^ (-(η / 2)))

/-- The dyadic constant is a finite positive real whenever `η > 0`. -/
theorem dyadicConstant_pos {η : ℝ} (hη : 0 < η) : 0 < dyadicConstant η := by
  unfold dyadicConstant
  apply div_pos (by norm_num)
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

private noncomputable def dyadicIndex (x : ℝ) : ℕ :=
  Classical.choose (exists_nat_pow_near (le_max_left 1 x) (by norm_num : (1 : ℝ) < 2))

private lemma dyadicIndex_spec {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ dyadicIndex x ≤ x ∧ x < (2 : ℝ) ^ (dyadicIndex x + 1) := by
  have h := Classical.choose_spec
    (exists_nat_pow_near (le_max_left 1 x) (by norm_num : (1 : ℝ) < 2))
  change (2 : ℝ) ^ dyadicIndex x ≤ max 1 x ∧
    max 1 x < (2 : ℝ) ^ (dyadicIndex x + 1) at h
  simpa only [max_eq_right hx] using h

private lemma nat_pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (z : ℝ) :
    (x ^ n) ^ z = (x ^ z) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm (n : ℝ) z, Real.rpow_mul_natCast hx]

private lemma div_dyadic_rpow {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (a : ℝ) :
    (T / (2 : ℝ) ^ n) ^ a = T ^ a * ((2 : ℝ) ^ (-a)) ^ n := by
  rw [Real.div_rpow hT (by positivity), nat_pow_rpow (by norm_num),
    Real.rpow_neg (by norm_num), inv_pow, div_eq_mul_inv]

private lemma card_le_of_positive_le (P : Finset ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hpos : ∀ p ∈ P, 1 ≤ p) (hle : ∀ p ∈ P, (p : ℝ) ≤ W) :
    (P.card : ℝ) ≤ W := by
  have hsub : P ⊆ Finset.Icc 1 ⌊W⌋₊ := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨hpos p hp, Nat.le_floor (hle p hp)⟩
  have hcard : P.card ≤ ⌊W⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hW)

private lemma sum_le_geometric_fibres (P : Finset ℕ) (f : ℕ → ℝ) (k : ℕ → ℕ)
    {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ n, ∑ p ∈ P.filter (fun p => k p = n), f p ≤ A * r ^ n) :
    ∑ p ∈ P, f p ≤ A / (1 - r) := by
  classical
  calc
    ∑ p ∈ P, f p =
        ∑ n ∈ P.image k, ∑ p ∈ P.filter (fun p => k p = n), f p :=
      (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem k hp) f).symm
    _ ≤ ∑ n ∈ P.image k, A * r ^ n := Finset.sum_le_sum (fun n _ => hf n)
    _ = A * ∑ n ∈ P.image k, r ^ n := (Finset.mul_sum ..).symm
    _ ≤ A * ∑' n : ℕ, r ^ n := mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)
        (summable_geometric_of_lt_one hr0 hr1)) hA
    _ = A / (1 - r) := by rw [tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Positive integers up to `T` contribute at most `C(η) T^(η/2)`. -/
theorem sum_rpow_le_of_le (P : Finset ℕ) {T η : ℝ}
    (hT : 0 < T) (hη0 : 0 < η) (hη1 : η < 1)
    (hpos : ∀ p ∈ P, 1 ≤ p) (hle : ∀ p ∈ P, (p : ℝ) ≤ T) :
    ∑ p ∈ P, (p : ℝ) ^ (-(1 - η / 2)) ≤ dyadicConstant η * T ^ (η / 2) := by
  classical
  let k : ℕ → ℕ := fun p => dyadicIndex (T / (p : ℝ))
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(η / 2)) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-(η / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbound : ∑ p ∈ P, (p : ℝ) ^ (-(1 - η / 2)) ≤
      (2 * T ^ (η / 2)) / (1 - (2 : ℝ) ^ (-(η / 2))) := by
    apply sum_le_geometric_fibres P _ k (by positivity) hr0 hr1
    intro n
    let Q := P.filter (fun p => k p = n)
    let U : ℝ := T / (2 : ℝ) ^ n
    have hU : 0 < U := div_pos hT (by positivity)
    have hmem : ∀ p ∈ Q, U / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ U := by
      intro p hp
      obtain ⟨hpP, hkp⟩ := Finset.mem_filter.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hpos p hpP))
      have hratio : 1 ≤ T / (p : ℝ) := (le_div_iff₀ hp0).mpr (by simpa using hle p hpP)
      have hspec := dyadicIndex_spec hratio
      change (2 : ℝ) ^ k p ≤ T / (p : ℝ) ∧
        T / (p : ℝ) < (2 : ℝ) ^ (k p + 1) at hspec
      rw [hkp] at hspec
      constructor
      · have hlt : T < (2 : ℝ) ^ (n + 1) * (p : ℝ) :=
          (div_lt_iff₀ hp0).mp hspec.2
        have hl : T / (2 : ℝ) ^ (n + 1) < (p : ℝ) :=
          (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hlt)
        simpa [U, pow_succ, div_div] using hl.le
      · exact (le_div_iff₀ (by positivity)).mpr
          (by simpa [mul_comm] using (le_div_iff₀ hp0).mp hspec.1)
    have hcard : (Q.card : ℝ) ≤ U := card_le_of_positive_le Q hU.le
      (fun p hp => hpos p (Finset.mem_filter.mp hp).1) (fun p hp => (hmem p hp).2)
    calc
      ∑ p ∈ Q, (p : ℝ) ^ (-(1 - η / 2)) ≤
          (Q.card : ℝ) * (U / 2) ^ (-(1 - η / 2)) := by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul Q
          (fun p => (p : ℝ) ^ (-(1 - η / 2))) ((U / 2) ^ (-(1 - η / 2)))
          (fun p hp => Real.rpow_le_rpow_of_nonpos (by positivity)
            (hmem p hp).1 (by linarith))
      _ ≤ U * (U / 2) ^ (-(1 - η / 2)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
      _ = 2 * (U / 2) ^ (η / 2) := by
        have hpow : (U / 2) ^ (η / 2) = (U / 2) * (U / 2) ^ (-(1 - η / 2)) := by
          nth_rw 1 [show η / 2 = 1 + -(1 - η / 2) by ring]
          rw [Real.rpow_add (by positivity), Real.rpow_one]
        rw [hpow]
        ring
      _ ≤ 2 * U ^ (η / 2) := by
        gcongr
        linarith
      _ = (2 * T ^ (η / 2)) * ((2 : ℝ) ^ (-(η / 2))) ^ n := by
        rw [show U = T / (2 : ℝ) ^ n from rfl, div_dyadic_rpow hT.le]
        ring
  convert hbound using 1
  unfold dyadicConstant
  ring

/-- The part strictly above `T` is bounded using only the stated tail counts. -/
theorem tail_sum_rpow_le (P : Finset ℕ) {T η : ℝ}
    (hT : 0 < T) (hη0 : 0 < η) (hη1 : η < 1)
    (hcount : ∀ w : ℝ, T ≤ w →
      ((P.filter (fun p : ℕ => T < (p : ℝ) ∧ (p : ℝ) ≤ w)).card : ℝ) ≤ w ^ (1 - η)) :
    ∑ p ∈ P.filter (fun p : ℕ => T < (p : ℝ)), (p : ℝ) ^ (-(1 - η / 2)) ≤
      dyadicConstant η * T ^ (-(η / 2)) := by
  classical
  let Q := P.filter (fun p : ℕ => T < (p : ℝ))
  let k : ℕ → ℕ := fun p => dyadicIndex ((p : ℝ) / T)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(η / 2)) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-(η / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbound : ∑ p ∈ Q, (p : ℝ) ^ (-(1 - η / 2)) ≤
      (2 * T ^ (-(η / 2))) / (1 - (2 : ℝ) ^ (-(η / 2))) := by
    apply sum_le_geometric_fibres Q _ k (by positivity) hr0 hr1
    intro n
    let R := Q.filter (fun p => k p = n)
    let L : ℝ := T * (2 : ℝ) ^ n
    have hL : 0 < L := mul_pos hT (by positivity)
    have hTL : T ≤ 2 * L := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      dsimp [L]
      nlinarith
    have hmem : ∀ p ∈ R, L ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * L := by
      intro p hp
      obtain ⟨hpQ, hkp⟩ := Finset.mem_filter.mp hp
      have hpT := (Finset.mem_filter.mp hpQ).2
      have hratio : 1 ≤ (p : ℝ) / T := (le_div_iff₀ hT).mpr (by linarith)
      have hspec := dyadicIndex_spec hratio
      change (2 : ℝ) ^ k p ≤ (p : ℝ) / T ∧
        (p : ℝ) / T < (2 : ℝ) ^ (k p + 1) at hspec
      rw [hkp] at hspec
      constructor
      · simpa [L, mul_comm] using (le_div_iff₀ hT).mp hspec.1
      · have hlt := (div_lt_iff₀ hT).mp hspec.2
        dsimp [L]
        rw [pow_succ] at hlt
        nlinarith
    have hcard : (R.card : ℝ) ≤ (2 * L) ^ (1 - η) := by
      apply le_trans _ (hcount (2 * L) hTL)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      have hpQ := (Finset.mem_filter.mp hp).1
      have hpP := Finset.mem_filter.mp hpQ
      exact Finset.mem_filter.mpr ⟨hpP.1, hpP.2, (hmem p hp).2⟩
    have htwo : (2 : ℝ) ^ (1 - η) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show 1 - η ≤ 1 by linarith)
    calc
      ∑ p ∈ R, (p : ℝ) ^ (-(1 - η / 2)) ≤
          (R.card : ℝ) * L ^ (-(1 - η / 2)) := by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul R
          (fun p => (p : ℝ) ^ (-(1 - η / 2))) (L ^ (-(1 - η / 2)))
          (fun p hp => Real.rpow_le_rpow_of_nonpos hL (hmem p hp).1 (by linarith))
      _ ≤ (2 * L) ^ (1 - η) * L ^ (-(1 - η / 2)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hL.le _)
      _ ≤ (2 * L ^ (1 - η)) * L ^ (-(1 - η / 2)) := by
        rw [Real.mul_rpow (by norm_num) hL.le]
        gcongr
      _ = 2 * L ^ (-(η / 2)) := by
        rw [mul_assoc, ← Real.rpow_add hL]
        congr 2
        ring
      _ = (2 * T ^ (-(η / 2))) * ((2 : ℝ) ^ (-(η / 2))) ^ n := by
        rw [show L = T * (2 : ℝ) ^ n from rfl,
          Real.mul_rpow hT.le (by positivity), nat_pow_rpow (by norm_num)]
        ring
  convert hbound using 1
  unfold dyadicConstant
  ring

/-- Uniform finite-set reciprocal-sum estimate from a tail counting hypothesis.

The constant depends only on `η`, not on `P`, `T`, or the largest member of `P`.
-/
theorem sum_rpow_le_of_tail_count (P : Finset ℕ) {T η : ℝ}
    (hpos : ∀ p ∈ P, 1 ≤ p) (hT : 2 ≤ T) (hη0 : 0 < η) (hη1 : η < 1)
    (hcount : ∀ w : ℝ, T ≤ w →
      ((P.filter (fun p : ℕ => T < (p : ℝ) ∧ (p : ℝ) ≤ w)).card : ℝ) ≤ w ^ (1 - η)) :
    ∑ p ∈ P, (p : ℝ) ^ (-(1 - η / 2)) ≤
      dyadicConstant η * (T ^ (η / 2) + T ^ (-(η / 2))) := by
  classical
  have hT0 : 0 < T := by linarith
  have hsmall := sum_rpow_le_of_le (P.filter (fun p : ℕ => (p : ℝ) ≤ T)) hT0 hη0 hη1
    (fun p hp => hpos p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hlarge := tail_sum_rpow_le P hT0 hη0 hη1 hcount
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ T)
    (fun p => (p : ℝ) ^ (-(1 - η / 2)))
  simp only [not_le] at hsplit
  rw [← hsplit, mul_add]
  exact add_le_add hsmall hlarge

open Filter
open scoped Topology

private lemma tendsto_rpow_div {a : ℝ} (ha : a < 1) :
    Tendsto (fun x : ℝ => x ^ a / x) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0 < 1 - a by linarith)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show -(1 - a) = a - 1 by ring, Real.rpow_sub hx, Real.rpow_one]

/-- After `T = (log x)^K`, the explicit bound divided by `log x` tends to zero
provided `0 ≤ K` and `K * (η/2) < 1`. -/
theorem tendsto_log_bound_div_log {η K : ℝ}
    (hη0 : 0 < η) (hK : 0 ≤ K) (hKη : K * (η / 2) < 1) :
    Tendsto (fun x : ℝ =>
      dyadicConstant η *
        (((Real.log x) ^ K) ^ (η / 2) + ((Real.log x) ^ K) ^ (-(η / 2))) /
          Real.log x) atTop (𝓝 0) := by
  have hpos := (tendsto_rpow_div hKη).comp Real.tendsto_log_atTop
  have hnegexp : K * (-(η / 2)) < 1 := by
    have := mul_nonpos_of_nonneg_of_nonpos hK (show -(η / 2) ≤ 0 by linarith)
    linarith
  have hneg := (tendsto_rpow_div hnegexp).comp Real.tendsto_log_atTop
  have hlim := (hpos.add hneg).const_mul (dyadicConstant η)
  simp only [add_zero, mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  simp only [Function.comp_apply, ← Real.rpow_mul hx.le]
  ring

/-- A uniform little-o estimate: the threshold in `x` works for every finite `P`
obeying the explicit counting hypothesis at that `x`. -/
theorem eventually_sum_rpow_div_log_lt {η K ε : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hK : 0 < K) (hKη : K * (η / 2) < 1)
    (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, 1 ≤ p) →
      (∀ w : ℝ, (Real.log x) ^ K ≤ w →
        ((P.filter (fun p : ℕ => (Real.log x) ^ K < (p : ℝ) ∧ (p : ℝ) ≤ w)).card : ℝ)
          ≤ w ^ (1 - η)) →
      (∑ p ∈ P, (p : ℝ) ^ (-(1 - η / 2))) / Real.log x < ε := by
  have hlim := tendsto_log_bound_div_log hη0 hK.le hKη
  have hsmall := (tendsto_order.mp hlim).2 ε hε
  have hT := ((tendsto_rpow_atTop hK).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hlog := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hsmall, hT, hlog] with x hx hTx hlogx
  intro P hpos hcount
  have hb := sum_rpow_le_of_tail_count P hpos hTx hη0 hη1 hcount
  exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hlogx).mpr hb) hx

/-- The uniform estimate also applies to an arbitrary family of finite sets.
No restriction on how the family or its maximum varies with `x` is needed. -/
theorem isLittleO_sum_rpow_log (P : ℝ → Finset ℕ) {η K : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hK : 0 < K) (hKη : K * (η / 2) < 1)
    (hpos : ∀ᶠ x : ℝ in atTop, ∀ p ∈ P x, 1 ≤ p)
    (hcount : ∀ᶠ x : ℝ in atTop, ∀ w : ℝ, (Real.log x) ^ K ≤ w →
      (((P x).filter (fun p : ℕ => (Real.log x) ^ K < (p : ℝ) ∧ (p : ℝ) ≤ w)).card : ℝ)
        ≤ w ^ (1 - η)) :
    (fun x : ℝ => ∑ p ∈ P x, (p : ℝ) ^ (-(1 - η / 2))) =o[atTop] Real.log := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hlog := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [eventually_sum_rpow_div_log_lt hη0 hη1 hK hKη hε, hpos, hcount, hlog]
    with x hx hposx hcountx hlogx
  have h := hx (P x) hposx hcountx
  have hnonneg : 0 ≤ ∑ p ∈ P x, (p : ℝ) ^ (-(1 - η / 2)) :=
    Finset.sum_nonneg (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_of_pos hlogx]
  exact ((div_lt_iff₀ hlogx).mp h).le

end ReciprocalSum
