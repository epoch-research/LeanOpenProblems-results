import Submission.BoseChowlaConstruction
import Submission.BoseChowlaExtremal

/-!
# Conditional Bose--Chowla asymptotic lower bounds

The only input to the lower-bound assembly is real-input prime proximity, stated explicitly
as `PrimeProximityStatement`. The finite-field construction and extremal maximum are proved
in the two imported modules. In particular, no theorem about the unresolved sharp upper
bound is used, and this module does not import `Submission.Spec` or any analytic placeholders.

The lower bound is proved for every fixed order `r ≥ 2`, with a named specialization to `r = 3`.
For order three the elementary counting upper bound suffices to define a finite real liminf,
which is at least one. A separate, explicit `SharpUpperBound` hypothesis gives asymptotic
equivalence; that hypothesis is not asserted here.
-/

open Filter Erdos241Bounds
open scoped Asymptotics Topology

namespace BoseChowlaAsymptotics

/-- Real-input prime proximity, kept as an explicit hypothesis rather than an axiom. -/
def PrimeProximityStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
    ∃ p : ℕ, p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x

/-- The construction and extremal modules use exactly the same multiset uniqueness property. -/
theorem isBh_iff (A : Finset ℕ) (r : ℕ) :
    BoseChowla.IsBh A r ↔ Erdos241Bounds.IsBh A r := Iff.rfl

/-- An explicit prime-size lower bound at every interval containing the Bose--Chowla set. -/
theorem prime_le_maxBh {p N r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (hN : p ^ r - 1 ≤ N) : p ≤ maxBh N r := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hA, hcard, hBh⟩ := BoseChowla.exists_bh_set_prime p r hr
  rw [← hcard]
  exact card_le_maxBh (hA.trans (Finset.Icc_subset_Icc_right hN))
    ((isBh_iff A r).mp hBh)

/-- Raising the nonnegative real `r`th root of a natural number to `r` recovers that number. -/
theorem nat_root_pow (N r : ℕ) (hr : r ≠ 0) :
    ((N : ℝ) ^ ((1 : ℝ) / r)) ^ r = (N : ℝ) := by
  simpa only [one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hr

/-- A prime no larger than the real `r`th root of `N` is a lower bound for `maxBh N r`. -/
theorem prime_le_maxBh_of_le_root {p N r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (hpN : (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / r)) : p ≤ maxBh N r := by
  have hpow : (p : ℝ) ^ r ≤ (N : ℝ) := by
    calc
      (p : ℝ) ^ r ≤ ((N : ℝ) ^ ((1 : ℝ) / r)) ^ r :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hpN r
      _ = (N : ℝ) := nat_root_pow N r (by omega)
  have hpowNat : p ^ r ≤ N := by exact_mod_cast hpow
  exact prime_le_maxBh hp hr ((Nat.sub_le _ _).trans hpowNat)

/-- The real `r`th roots tend to infinity along natural inputs when `r` is positive. -/
theorem tendsto_nat_root_atTop {r : ℕ} (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / r)) atTop atTop :=
  (tendsto_rpow_atTop (div_pos zero_lt_one (Nat.cast_pos.mpr hr))).comp
    tendsto_natCast_atTop_atTop

/-- Prime proximity and Bose--Chowla give the eventual lower bound at every order `r ≥ 2`. -/
theorem eventually_lower_bound (hPrime : PrimeProximityStatement) {r : ℕ} (hr : 2 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / r) ≤ (maxBh N r : ℝ) := by
  intro ε hε
  obtain ⟨X, hX⟩ := hPrime ε hε
  filter_upwards [(tendsto_nat_root_atTop (by omega : 0 < r)).eventually
    (eventually_ge_atTop X)] with N hN
  obtain ⟨p, hp, hlower, hupper⟩ := hX _ hN
  exact hlower.le.trans (by exact_mod_cast prime_le_maxBh_of_le_root hp hr hupper)

/-- The requested `B₃` lower bound, with prime proximity as its sole external hypothesis. -/
theorem eventually_lower_bound_three (hPrime : PrimeProximityStatement) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (maxBh N 3 : ℝ) :=
  eventually_lower_bound hPrime (by decide : 2 ≤ 3)

/-- The extremal cardinality normalized by the expected scale. -/
noncomputable def ratio (N r : ℕ) : ℝ :=
  (maxBh N r : ℝ) / (N : ℝ) ^ ((1 : ℝ) / r)

theorem ratio_nonneg (N r : ℕ) : 0 ≤ ratio N r :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- The eventual lower bound in normalized form. -/
theorem eventually_ratio_lower_bound (hPrime : PrimeProximityStatement)
    {r : ℕ} (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 - ε ≤ ratio N r := by
  filter_upwards [eventually_lower_bound hPrime hr ε hε, eventually_ge_atTop 1]
    with N hN hNpos
  have hroot : 0 < (N : ℝ) ^ ((1 : ℝ) / r) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  exact (le_div_iff₀ hroot).mpr hN

/-- A deliberately non-sharp uniform bound from elementary multiset counting.
This is only used to ensure the real-valued liminf is finite. -/
theorem ratio_three_le_three (N : ℕ) : ratio N 3 ≤ 3 := by
  have hcube : (maxBh N 3 : ℝ) ^ 3 ≤ 18 * (N : ℝ) := by
    exact_mod_cast maxBh_three_cube_le N
  have hle : (maxBh N 3 : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity)
      (by decide : (3 : ℕ) ≠ 0)).mp
    calc
      (maxBh N 3 : ℝ) ^ 3 ≤ 18 * (N : ℝ) := hcube
      _ ≤ 27 * (N : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)
      _ = (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
        have hroot := nat_root_pow N 3 (by decide)
        norm_num only [Nat.cast_ofNat] at hroot
        rw [mul_pow, hroot]
        norm_num
  by_cases hN : N = 0
  · simp [ratio, hN, maxBh_zero]
  · have hroot : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) _
    exact (div_le_iff₀ hroot).mpr hle

/-- In particular, the normalized `B₃` maximum has real liminf at least one. -/
theorem liminf_ratio_three_ge_one (hPrime : PrimeProximityStatement) :
    1 ≤ Filter.liminf (fun N : ℕ ↦ ratio N 3) atTop := by
  have hco : atTop.IsCoboundedUnder (· ≥ ·) (fun N : ℕ ↦ ratio N 3) :=
    isCoboundedUnder_ge_of_le atTop ratio_three_le_three
  have hb : atTop.IsBoundedUnder (· ≥ ·) (fun N : ℕ ↦ ratio N 3) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun N : ℕ ↦ ratio_nonneg N 3))
  refine (le_liminf_iff' hco hb).mpr ?_
  intro y hy
  filter_upwards [eventually_ratio_lower_bound hPrime (by decide : 2 ≤ 3)
    (1 - y) (sub_pos.mpr hy)] with N hN
  linarith

/-- The complementary sharp upper estimate, stated only as a proposition.
No proof of this hypothesis for `r = 3` is claimed. -/
def SharpUpperBound (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (maxBh N r : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / r)

theorem eventually_ratio_upper_bound {r : ℕ} (hUpper : SharpUpperBound r)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ratio N r ≤ 1 + ε := by
  filter_upwards [hUpper ε hε, eventually_ge_atTop 1] with N hN hNpos
  have hroot : 0 < (N : ℝ) ^ ((1 : ℝ) / r) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  exact (div_le_iff₀ hroot).mpr hN

/-- Adding the explicitly assumed sharp upper bound squeezes the normalized maximum to one. -/
theorem ratio_tendsto_one (hPrime : PrimeProximityStatement) {r : ℕ} (hr : 2 ≤ r)
    (hUpper : SharpUpperBound r) :
    Tendsto (fun N : ℕ ↦ ratio N r) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_ratio_lower_bound hPrime hr ((1 - a) / 2)
      (by linarith)] with N hN
    linarith
  · intro b hb
    filter_upwards [eventually_ratio_upper_bound hUpper ((b - 1) / 2)
      (by linarith)] with N hN
    linarith

/-- Conditional asymptotic equivalence; the sharp upper estimate remains an assumption. -/
theorem asymptotic_of_sharp_upper (hPrime : PrimeProximityStatement) {r : ℕ} (hr : 2 ≤ r)
    (hUpper : SharpUpperBound r) :
    (fun N : ℕ ↦ (maxBh N r : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / r)) := by
  have hne : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / r) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr
    (ratio_tendsto_one hPrime hr hUpper)

/-- Asymptotic equivalence implies the sharp upper estimate, without any prime hypothesis. -/
theorem sharp_upper_of_asymptotic {r : ℕ}
    (h : (fun N : ℕ ↦ (maxBh N r : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / r))) : SharpUpperBound r := by
  have hne : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / r) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _).ne'
  have ht : Tendsto (fun N : ℕ ↦ ratio N r) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp h
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (show 1 < 1 + ε by linarith)),
    eventually_ge_atTop 1] with N hN hNpos
  have hroot : 0 < (N : ℝ) ^ ((1 : ℝ) / r) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  exact ((div_lt_iff₀ hroot).mp hN).le

/-- With prime proximity supplied, the only remaining condition is the sharp upper estimate. -/
theorem asymptotic_iff_sharp_upper (hPrime : PrimeProximityStatement) {r : ℕ} (hr : 2 ≤ r) :
    ((fun N : ℕ ↦ (maxBh N r : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / r))) ↔ SharpUpperBound r :=
  ⟨sharp_upper_of_asymptotic, asymptotic_of_sharp_upper hPrime hr⟩

/-- The `B₃` specialization of the preceding conditional equivalence. -/
theorem asymptotic_three_iff_sharp_upper (hPrime : PrimeProximityStatement) :
    ((fun N : ℕ ↦ (maxBh N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔ SharpUpperBound 3 :=
  asymptotic_iff_sharp_upper hPrime (by decide : 2 ≤ 3)

end BoseChowlaAsymptotics
