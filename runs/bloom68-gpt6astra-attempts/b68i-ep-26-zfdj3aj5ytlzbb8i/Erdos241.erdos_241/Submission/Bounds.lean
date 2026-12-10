import Submission.Basic
import Submission.BoseChowla

/-!
# Bounds and an asymptotic interface for the strong B₃ extremal function

All bounds concern `Erdos241.Basic.intervalMax`, which is definitionally the expression
for `Erdos241.f` in the specification. This file does not import the specification.

The unconditional results are the Bose–Chowla prime-power lower bounds, arbitrarily
large endpoints with the sharp lower constant one, a uniform lower constant one half,
and the elementary counting upper constant `18 ^ (1 / 3)`.

The final asymptotic equivalences and sufficient conditions are interfaces, not a
resolution of the conjecture: every unproved sharp eventual bound is an explicit
hypothesis. A lower bound along a subsequence is not an eventual lower bound.
-/

namespace Erdos241.Bounds

open Basic Filter
open scoped Asymptotics Topology

/- ## Transferring the construction to the finite maximum -/

/-- The two strong B₃ predicates agree, including repeated summands. -/
theorem strongBh_three_iff_isStrongB3 (A : Finset ℕ) :
    StrongBh 3 A ↔ BoseChowla.IsStrongB3 (A : Set ℕ) := Iff.rfl

/-- The exact prime-power lower bound supplied by Bose–Chowla. -/
theorem primePower_le_intervalMax {q : ℕ} (hq : IsPrimePow q) :
    q ≤ intervalMax (q ^ 3 - 2) 3 := by
  obtain ⟨A, hA, hcard, hstrong⟩ := BoseChowla.exists_strongB3_primePower hq
  have h := card_le_intervalMax hA ((strongBh_three_iff_isStrongB3 A).mpr hstrong)
  simpa only [hcard] using h

/-- The construction also gives a lower bound in every larger interval. -/
theorem primePower_le_intervalMax_of_cube_sub_two_le {q N : ℕ}
    (hq : IsPrimePow q) (hN : q ^ 3 - 2 ≤ N) : q ≤ intervalMax N 3 :=
  (primePower_le_intervalMax hq).trans (intervalMax_mono 3 hN)

/-- A version without natural-number subtraction. -/
theorem primePower_le_intervalMax_cube {q : ℕ} (hq : IsPrimePow q) :
    q ≤ intervalMax (q ^ 3) 3 :=
  primePower_le_intervalMax_of_cube_sub_two_le hq (Nat.sub_le _ _)

/-- A convenient sufficient size condition for a general endpoint. -/
theorem primePower_le_intervalMax_of_cube_le {q N : ℕ}
    (hq : IsPrimePow q) (hN : q ^ 3 ≤ N) : q ≤ intervalMax N 3 :=
  primePower_le_intervalMax_of_cube_sub_two_le hq ((Nat.sub_le _ _).trans hN)

/-- In particular, every prime supplies the exact lower bound. -/
theorem prime_le_intervalMax {p : ℕ} (hp : p.Prime) :
    p ≤ intervalMax (p ^ 3 - 2) 3 :=
  primePower_le_intervalMax hp.isPrimePow

/-- Positive powers of two are admissible prime powers. -/
theorem isPrimePow_two_pow {k : ℕ} (hk : 0 < k) : IsPrimePow (2 ^ k : ℕ) :=
  (isPrimePow_nat_iff _).mpr ⟨2, k, Nat.prime_two, hk, rfl⟩

/-- The explicit powers-of-two lower-bound subsequence. -/
theorem two_pow_le_intervalMax {k : ℕ} (hk : 0 < k) :
    2 ^ k ≤ intervalMax ((2 ^ k) ^ 3) 3 :=
  primePower_le_intervalMax_cube (isPrimePow_two_pow hk)

/- ## Real cube roots and unconditional bounds -/

/-- Real cube roots undo cubes of nonnegative numbers. -/
theorem rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
  simpa only [one_div, Nat.cast_ofNat] using
    (Real.pow_rpow_inv_natCast hx (by decide : (3 : ℕ) ≠ 0))

/-- Cast-friendly cube-root cancellation. -/
theorem rpow_one_third_nat_cube (q : ℕ) :
    ((q ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = q := by
  rw [Nat.cast_pow]
  exact rpow_one_third_cube (Nat.cast_nonneg q)

theorem rpow_one_third_nonneg (N : ℕ) : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

theorem rpow_one_third_pos {N : ℕ} (hN : 0 < N) :
    0 < (N : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

theorem eventually_rpow_one_third_pos :
    ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ^ ((1 : ℝ) / 3) :=
  (eventually_gt_atTop 0).mono fun _ hN ↦ rpow_one_third_pos hN

/-- The sharp lower constant one holds at prime-power cubes. -/
theorem rpow_le_intervalMax_primePower_cube {q : ℕ} (hq : IsPrimePow q) :
    ((q ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax (q ^ 3) 3 : ℝ) := by
  rw [rpow_one_third_nat_cube]
  exact_mod_cast primePower_le_intervalMax_cube hq

/-- The sharp lower constant one holds along the powers-of-two cubes. -/
theorem rpow_le_intervalMax_two_pow_cube {k : ℕ} (hk : 0 < k) :
    (((2 ^ k) ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤
      (intervalMax ((2 ^ k) ^ 3) 3 : ℝ) :=
  rpow_le_intervalMax_primePower_cube (isPrimePow_two_pow hk)

/-- Robust subsequence statement: no boundedness convention for `limsup` is needed. -/
theorem exists_ge_rpow_le_intervalMax (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ) := by
  refine ⟨(2 ^ (M + 1)) ^ 3, ?_, rpow_le_intervalMax_two_pow_cube (by omega)⟩
  exact (Nat.le_succ M).trans ((show M + 1 < 2 ^ (M + 1) from Nat.lt_two_pow_self).le.trans
    (Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _))

/-- Filter formulation of the arbitrarily large sharp lower bounds. -/
theorem frequently_rpow_le_intervalMax :
    ∃ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ) :=
  frequently_atTop.mpr exists_ge_rpow_le_intervalMax

/-- Powers of two give a uniform half-constant lower bound, already for `N ≥ 8`.
No result on prime gaps is used. -/
theorem half_rpow_le_intervalMax {N : ℕ} (hN : 8 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ) := by
  let k := Nat.log 8 N
  have hk : 0 < k := Nat.log_pos (by decide) hN
  have hcube (j : ℕ) : (2 ^ j) ^ 3 = (8 : ℕ) ^ j := by
    rw [← pow_mul, Nat.mul_comm j 3, pow_mul]
    norm_num
  have hqN : (2 ^ k) ^ 3 ≤ N := by
    rw [hcube]
    exact Nat.pow_log_le_self 8 (by omega)
  have hnext : N < (2 ^ (k + 1)) ^ 3 := by
    rw [hcube]
    exact Nat.lt_pow_succ_log_self (by decide) N
  have hroot : (N : ℝ) ^ ((1 : ℝ) / 3) < (2 ^ (k + 1) : ℕ) := by
    have h := Real.rpow_lt_rpow (Nat.cast_nonneg N)
      (Nat.cast_lt.mpr hnext : (N : ℝ) < ((2 ^ (k + 1)) ^ 3 : ℕ))
      (by norm_num : (0 : ℝ) < 1 / 3)
    simpa only [rpow_one_third_nat_cube] using h
  have hmax : ((2 ^ k : ℕ) : ℝ) ≤ (intervalMax N 3 : ℝ) := by
    exact_mod_cast primePower_le_intervalMax_of_cube_le (isPrimePow_two_pow hk) hqN
  simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hroot
  linarith

/-- Eventual version of the uniform lower bound. -/
theorem eventually_half_rpow_le_intervalMax :
    ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ) :=
  (eventually_ge_atTop 8).mono fun _ hN ↦ half_rpow_le_intervalMax hN

/-- The elementary counting bound as a real cube-root upper bound. -/
theorem intervalMax_le_rpow_mul (N : ℕ) :
    (intervalMax N 3 : ℝ) ≤ (18 * (N : ℝ)) ^ ((1 : ℝ) / 3) := by
  have hc : (intervalMax N 3 : ℝ) ^ 3 ≤ 18 * (N : ℝ) := by
    exact_mod_cast intervalMax_cube_le N
  have h := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [rpow_one_third_cube (Nat.cast_nonneg _)] at h

/-- The elementary upper constant is `18 ^ (1 / 3)`, not the conjectural constant one. -/
theorem intervalMax_le_const_mul_rpow (N : ℕ) :
    (intervalMax N 3 : ℝ) ≤ (18 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 18) (Nat.cast_nonneg N)] using
    intervalMax_le_rpow_mul N

/- ## The normalized ratio and its unconditional liminf/limsup bounds -/

/-- The normalized extremal function. At zero, Lean's division convention gives zero;
all asymptotic uses of division below explicitly pass to positive endpoints. -/
noncomputable def ratio (N : ℕ) : ℝ :=
  (intervalMax N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)

theorem ratio_nonneg (N : ℕ) : 0 ≤ ratio N :=
  div_nonneg (Nat.cast_nonneg _) (rpow_one_third_nonneg N)

@[simp] theorem ratio_zero : ratio 0 = 0 := by
  simp [ratio]

/-- Convert a lower bound to a ratio bound at a positive endpoint. -/
theorem lower_bound_iff_ratio {N : ℕ} {c : ℝ} (hN : 0 < N) :
    c * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ) ↔ c ≤ ratio N :=
  (le_div_iff₀ (rpow_one_third_pos hN)).symm

/-- Convert an upper bound to a ratio bound at a positive endpoint. -/
theorem upper_bound_iff_ratio {N : ℕ} {c : ℝ} (hN : 0 < N) :
    (intervalMax N 3 : ℝ) ≤ c * (N : ℝ) ^ ((1 : ℝ) / 3) ↔ ratio N ≤ c :=
  (div_le_iff₀ (rpow_one_third_pos hN)).symm

/-- A global upper bound for the normalized sequence. -/
theorem ratio_le (N : ℕ) : ratio N ≤ (18 : ℝ) ^ ((1 : ℝ) / 3) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [ratio_zero]
    positivity
  · exact (upper_bound_iff_ratio hN).mp (intervalMax_le_const_mul_rpow N)

theorem ratio_isBoundedUnder_le : atTop.IsBoundedUnder (· ≤ ·) ratio :=
  isBoundedUnder_of ⟨(18 : ℝ) ^ ((1 : ℝ) / 3), ratio_le⟩

theorem ratio_isBoundedUnder_ge : atTop.IsBoundedUnder (· ≥ ·) ratio :=
  isBoundedUnder_of ⟨0, ratio_nonneg⟩

/-- Robust normalized form of `limsup ≥ 1`, with positive witnesses. -/
theorem exists_ge_one_le_ratio (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ 0 < N ∧ 1 ≤ ratio N := by
  obtain ⟨N, hMN, hN⟩ := exists_ge_rpow_le_intervalMax (max M 1)
  have hpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 1) ((le_max_right M 1).trans hMN)
  refine ⟨N, (le_max_left M 1).trans hMN, hpos, ?_⟩
  exact (lower_bound_iff_ratio hpos).mp (by simpa only [one_mul] using hN)

theorem frequently_one_le_ratio : ∃ᶠ N : ℕ in atTop, 1 ≤ ratio N := by
  apply frequently_atTop.mpr
  intro M
  obtain ⟨N, hMN, _, hN⟩ := exists_ge_one_le_ratio M
  exact ⟨N, hMN, hN⟩

/-- The literal real-valued limsup statement; boundedness is proved, not assumed. -/
theorem one_le_limsup_ratio : 1 ≤ limsup ratio atTop :=
  le_limsup_of_frequently_le frequently_one_le_ratio ratio_isBoundedUnder_le

theorem eventually_half_le_ratio : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ≤ ratio N := by
  filter_upwards [eventually_ge_atTop 8] with N hN
  exact (lower_bound_iff_ratio (by omega : 0 < N)).mp (half_rpow_le_intervalMax hN)

/-- The uniform lower bound implies a literal real-valued liminf bound. -/
theorem half_le_liminf_ratio : (1 / 2 : ℝ) ≤ liminf ratio atTop :=
  le_liminf_of_le ratio_isBoundedUnder_le.isCoboundedUnder_ge eventually_half_le_ratio

/-- The counting bound controls the real-valued limsup. -/
theorem limsup_ratio_le : limsup ratio atTop ≤ (18 : ℝ) ^ ((1 : ℝ) / 3) :=
  limsup_le_of_le ratio_isBoundedUnder_ge.isCoboundedUnder_le (Eventually.of_forall ratio_le)

/- ## Equivalent formulations of the original asymptotic assertion -/

/-- Since the comparison function is eventually positive, the original asymptotic
assertion is exactly convergence of the normalized ratio to one. -/
theorem intervalMax_isEquivalent_iff_tendsto_ratio :
    ((fun N : ℕ ↦ (intervalMax N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    Tendsto ratio atTop (𝓝 1) := by
  exact Asymptotics.isEquivalent_iff_tendsto_one
    (eventually_rpow_one_third_pos.mono fun _ h ↦ h.ne')

/-- The usual absolute-error formulation of ratio convergence. -/
theorem tendsto_ratio_iff_abs :
    Tendsto ratio atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, |ratio N - 1| < ε := by
  simp only [Metric.tendsto_nhds, Real.dist_eq]

/-- A non-strict two-sided epsilon formulation, useful for comparison estimates. -/
theorem tendsto_ratio_iff_epsilon :
    Tendsto ratio atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        1 - ε ≤ ratio N ∧ ratio N ≤ 1 + ε := by
  constructor
  · intro h ε hε
    filter_upwards [(tendsto_order.mp h).1 (1 - ε) (by linarith),
      (tendsto_order.mp h).2 (1 + ε) (by linarith)] with N hlow hupp
    exact ⟨hlow.le, hupp.le⟩
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [h ((1 - a) / 2) (by linarith)] with N hN
      linarith [hN.1]
    · intro a ha
      filter_upwards [h ((a - 1) / 2) (by linarith)] with N hN
      linarith [hN.2]

/-- Eventual lower estimates can be written either multiplicatively or as ratio estimates. -/
theorem eventually_lower_bound_iff_ratio (c : ℝ) :
    (∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ)) ↔
      ∀ᶠ N : ℕ in atTop, c ≤ ratio N := by
  constructor
  · intro h
    filter_upwards [h, eventually_gt_atTop 0] with N hN hpos
    exact (lower_bound_iff_ratio hpos).mp hN
  · intro h
    filter_upwards [h, eventually_gt_atTop 0] with N hN hpos
    exact (lower_bound_iff_ratio hpos).mpr hN

/-- Eventual upper estimates can be written either multiplicatively or as ratio estimates. -/
theorem eventually_upper_bound_iff_ratio (c : ℝ) :
    (∀ᶠ N : ℕ in atTop, (intervalMax N 3 : ℝ) ≤ c * (N : ℝ) ^ ((1 : ℝ) / 3)) ↔
      ∀ᶠ N : ℕ in atTop, ratio N ≤ c := by
  constructor
  · intro h
    filter_upwards [h, eventually_gt_atTop 0] with N hN hpos
    exact (upper_bound_iff_ratio hpos).mp hN
  · intro h
    filter_upwards [h, eventually_gt_atTop 0] with N hN hpos
    exact (upper_bound_iff_ratio hpos).mpr hN

/-- The original assertion is equivalent to two-sided eventual epsilon bounds. -/
theorem intervalMax_isEquivalent_iff_eventually_bounds :
    ((fun N : ℕ ↦ (intervalMax N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ) ∧
      (intervalMax N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [intervalMax_isEquivalent_iff_tendsto_ratio, tendsto_ratio_iff_epsilon]
  constructor
  · intro h ε hε
    exact ((eventually_lower_bound_iff_ratio (1 - ε)).mpr ((h ε hε).mono fun _ hN ↦ hN.1)).and
      ((eventually_upper_bound_iff_ratio (1 + ε)).mpr ((h ε hε).mono fun _ hN ↦ hN.2))
  · intro h ε hε
    exact ((eventually_lower_bound_iff_ratio (1 - ε)).mp ((h ε hε).mono fun _ hN ↦ hN.1)).and
      ((eventually_upper_bound_iff_ratio (1 + ε)).mp ((h ε hε).mono fun _ hN ↦ hN.2))

/-- A filter-free epsilon formulation with an explicit threshold. -/
theorem intervalMax_isEquivalent_iff_epsilon :
    ((fun N : ℕ ↦ (intervalMax N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ) ∧
      (intervalMax N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  simpa only [eventually_atTop] using intervalMax_isEquivalent_iff_eventually_bounds

/-- Here the real-valued `liminf ≥ 1` condition is exactly its robust eventual-epsilon
formulation. Both boundedness conditions needed for this interpretation are proved above. -/
theorem one_le_liminf_ratio_iff :
    1 ≤ liminf ratio atTop ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 1 - ε ≤ ratio N := by
  constructor
  · intro h ε hε
    exact (eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (by linarith : 1 - ε < 1) h) ratio_isBoundedUnder_ge).mono
        fun _ hN ↦ hN.le
  · intro h
    apply (le_liminf_iff' ratio_isBoundedUnder_le.isCoboundedUnder_ge
      ratio_isBoundedUnder_ge).mpr
    intro a ha
    simpa only [sub_sub_cancel] using h (1 - a) (sub_pos.mpr ha)

/- ## Conditional completion theorems: all sharp eventual assumptions are explicit -/

/-- Two sharp eventual estimates suffice. Neither estimate is asserted unconditionally. -/
theorem intervalMax_isEquivalent_of_eventual_lower_upper
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (intervalMax N 3 : ℝ))
    (hUpper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (intervalMax N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3)) :
    (fun N : ℕ ↦ (intervalMax N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  intervalMax_isEquivalent_iff_eventually_bounds.mpr
    fun ε hε ↦ (hLower ε hε).and (hUpper ε hε)

/-- Robust lower-liminf version: an eventual lower bound for the ratio, together with
an eventual multiplicative upper bound, suffices for the original equivalence. -/
theorem intervalMax_isEquivalent_of_ratio_lower_upper
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 1 - ε ≤ ratio N)
    (hUpper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (intervalMax N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3)) :
    (fun N : ℕ ↦ (intervalMax N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  intervalMax_isEquivalent_of_eventual_lower_upper
    (fun ε hε ↦ (eventually_lower_bound_iff_ratio (1 - ε)).mpr (hLower ε hε)) hUpper

/-- Main usable conditional theorem. The two remaining sharp inputs are explicit:
`liminf ratio ≥ 1` and the eventual upper estimate for every positive epsilon.
No boundedness or positivity assumption is hidden: these have already been proved. -/
theorem intervalMax_isEquivalent_of_liminf_and_upper
    (hLower : 1 ≤ liminf ratio atTop)
    (hUpper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (intervalMax N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3)) :
    (fun N : ℕ ↦ (intervalMax N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  intervalMax_isEquivalent_of_ratio_lower_upper (one_le_liminf_ratio_iff.mp hLower) hUpper

/-- The two inputs to the conditional theorem are also necessary. -/
theorem intervalMax_isEquivalent_iff_liminf_and_upper :
    ((fun N : ℕ ↦ (intervalMax N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    (1 ≤ liminf ratio atTop) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (intervalMax N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  constructor
  · intro h
    have hb := intervalMax_isEquivalent_iff_eventually_bounds.mp h
    refine ⟨one_le_liminf_ratio_iff.mpr ?_, fun ε hε ↦ (hb ε hε).mono fun _ hN ↦ hN.2⟩
    intro ε hε
    exact (eventually_lower_bound_iff_ratio (1 - ε)).mp ((hb ε hε).mono fun _ hN ↦ hN.1)
  · rintro ⟨hLower, hUpper⟩
    exact intervalMax_isEquivalent_of_liminf_and_upper hLower hUpper

end Erdos241.Bounds
