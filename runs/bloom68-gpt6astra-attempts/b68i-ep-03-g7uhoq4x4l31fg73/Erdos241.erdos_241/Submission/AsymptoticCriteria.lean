import FormalConjecturesUtil

/-!
# Generic criteria for cube-root asymptotics

All results concern an arbitrary function `g : ℕ → ℕ`. The cube root is the real
power `x ^ ((1 : ℝ) / 3)`, and `~[atTop]` is real asymptotic equivalence.

* `isEquivalent_of_eventually_bounds` is the two-sided epsilon criterion.
* `not_isEquivalent_of_unbounded_excess` excludes a fixed multiplicative excess
  at arbitrarily large indices.
* `not_isEquivalent_of_nat_cubic_family` and
  `not_isEquivalent_of_int_cubic_family` accept integer witnesses and a fixed
  rational cubic improvement. Their hypotheses use `∀ T, ∃ N ≥ T, ...`; no
  choice of an increasing sequence is required.
* `isEquivalent_of_eventually_cubic_upper` combines a cubic upper estimate with
  the epsilon form of the lower-liminf estimate;
  `isEquivalent_of_eventually_cubic_upper_of_liminf` accepts the literal real
  `liminf` inequality for the ratio instead.

Only generic real analysis and ordered arithmetic are used.
-/

open Filter
open scoped Asymptotics Topology

namespace Erdos241.Criteria

variable {g : ℕ → ℕ}

/-- Nonnegativity of the real cube root of a natural number. -/
theorem cube_root_nonneg (N : ℕ) : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- The denominator in the asymptotic ratio is positive once `N > 0`. -/
theorem cube_root_pos {N : ℕ} (hN : 0 < N) :
    0 < (N : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- Cubing a nonnegative real cube root recovers its argument, including at zero. -/
theorem cube_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow (n := 3) hx (by norm_num)

/-- The asymptotic equivalence is exactly convergence of the real ratio to one. -/
theorem isEquivalent_iff_tendsto_ratio (g : ℕ → ℕ) :
    ((fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      Tendsto (fun N ↦ (g N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 1) := by
  apply Asymptotics.isEquivalent_iff_tendsto_one
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (cube_root_pos hN).ne'

/-- Two eventual multiplicative bounds, for every positive real tolerance, suffice. -/
theorem isEquivalent_of_eventually_bounds
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (g N : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3))
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (g N : ℝ)) :
    (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  apply (isEquivalent_iff_tendsto_ratio g).2
  apply tendsto_order.2
  constructor
  · intro a ha
    have hε : 0 < (1 - a) / 2 := by linarith
    filter_upwards [hlower ((1 - a) / 2) hε,
      eventually_gt_atTop (0 : ℕ)] with N hl hN
    have hratio := (le_div_iff₀ (cube_root_pos hN)).2 hl
    linarith
  · intro b hb
    have hε : 0 < (b - 1) / 2 := by linarith
    filter_upwards [hupper ((b - 1) / 2) hε,
      eventually_gt_atTop (0 : ℕ)] with N hu hN
    have hratio := (div_le_iff₀ (cube_root_pos hN)).2 hu
    linarith

/-- Equivalence gives strict eventual bounds for every positive tolerance. -/
theorem eventually_strict_bounds_of_isEquivalent
    (h : (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) < (g N : ℝ) ∧
      (g N : ℝ) < (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hratio := tendsto_order.1 ((isEquivalent_iff_tendsto_ratio g).1 h)
  filter_upwards [hratio.1 (1 - ε) (by linarith),
    hratio.2 (1 + ε) (by linarith),
    eventually_gt_atTop (0 : ℕ)] with N hl hu hN
  exact ⟨(lt_div_iff₀ (cube_root_pos hN)).1 hl,
    (div_lt_iff₀ (cube_root_pos hN)).1 hu⟩

/-- A single-hypothesis, necessary-and-sufficient version of the epsilon criterion. -/
theorem isEquivalent_iff_eventually_bounds (g : ℕ → ℕ) :
    ((fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (g N : ℝ) ∧
        (g N : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  constructor
  · intro h ε hε
    exact (eventually_strict_bounds_of_isEquivalent h hε).mono
      (fun _ hN ↦ ⟨hN.1.le, hN.2.le⟩)
  · intro h
    exact isEquivalent_of_eventually_bounds
      (fun ε hε ↦ (h ε hε).mono (fun _ hN ↦ hN.2))
      (fun ε hε ↦ (h ε hε).mono (fun _ hN ↦ hN.1))

/-- A fixed positive multiplicative excess at arbitrarily large indices rules out
asymptotic equivalence. The constant `δ` must be independent of the index. -/
theorem not_isEquivalent_of_unbounded_excess {δ : ℝ} (hδ : 0 < δ)
    (hexcess : ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧
      (1 + δ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (g N : ℝ)) :
    ¬ (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  intro h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_strict_bounds_of_isEquivalent h hδ)
  obtain ⟨N, hNT, hN⟩ := hexcess T
  exact (not_le_of_gt (hT N hNT).2) hN

/-- A fixed cubic improvement `c > 1` at arbitrarily large indices also suffices.
This real-constant version is the common core of the integer witness criteria. -/
theorem not_isEquivalent_of_unbounded_cubic_excess {c : ℝ} (hc : 1 < c)
    (hexcess : ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧
      c * (N : ℝ) ≤ (g N : ℝ) ^ 3) :
    ¬ (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hc0 : 0 ≤ c := by linarith
  have hroot : 1 < c ^ ((1 : ℝ) / 3) := by
    simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hc
      (by norm_num : (0 : ℝ) < 1 / 3)
  apply not_isEquivalent_of_unbounded_excess
    (δ := c ^ ((1 : ℝ) / 3) - 1) (by linarith)
  intro T
  obtain ⟨N, hNT, hN⟩ := hexcess T
  refine ⟨N, hNT, ?_⟩
  have hcube : (c ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤
      (g N : ℝ) ^ 3 := by
    rw [mul_pow, cube_rpow_one_third hc0, cube_rpow_one_third (Nat.cast_nonneg N)]
    exact hN
  have hle := (Odd.pow_le_pow (by decide : Odd 3)).1 hcube
  simpa only [← add_sub_assoc, add_sub_cancel_left] using hle

/-- Natural-number counterfamilies: for every threshold there is a witness
`m ≤ g N` whose cube is at least `c * N`, for one fixed rational `c > 1`.
The witness `m` may depend on `N` (and on the threshold). -/
theorem not_isEquivalent_of_nat_cubic_family {c : ℚ} (hc : 1 < c)
    (hfamily : ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧
      ∃ m : ℕ, m ≤ g N ∧ (c : ℝ) * (N : ℝ) ≤ (m : ℝ) ^ 3) :
    ¬ (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  apply not_isEquivalent_of_unbounded_cubic_excess
    (c := (c : ℝ)) (by exact_mod_cast hc)
  intro T
  obtain ⟨N, hNT, m, hm, hcube⟩ := hfamily T
  refine ⟨N, hNT, hcube.trans ?_⟩
  exact (Odd.pow_le_pow (by decide : Odd 3)).2 (by exact_mod_cast hm)

/-- The same counterfamily criterion with genuinely integer-valued witnesses.
No nonnegativity assumption on `m` is needed, since cubing is increasing on `ℝ`. -/
theorem not_isEquivalent_of_int_cubic_family {c : ℚ} (hc : 1 < c)
    (hfamily : ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧
      ∃ m : ℤ, m ≤ (g N : ℤ) ∧ (c : ℝ) * (N : ℝ) ≤ (m : ℝ) ^ 3) :
    ¬ (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  apply not_isEquivalent_of_unbounded_cubic_excess
    (c := (c : ℝ)) (by exact_mod_cast hc)
  intro T
  obtain ⟨N, hNT, m, hm, hcube⟩ := hfamily T
  refine ⟨N, hNT, hcube.trans ?_⟩
  exact (Odd.pow_le_pow (by decide : Odd 3)).2 (by exact_mod_cast hm)

/-- Cubic eventual upper estimates imply the usual multiplicative upper estimates. -/
theorem eventually_upper_of_eventually_cubic_upper
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (g N : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (g N : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  intro ε hε
  have hcoeff : 1 + ε ≤ (1 + ε) ^ 3 := by
    nlinarith [sq_nonneg ε, pow_nonneg hε.le 3]
  filter_upwards [hupper ε hε] with N hN
  apply (Odd.pow_le_pow (by decide : Odd 3)).1
  calc
    (g N : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ) := hN
    _ ≤ (1 + ε) ^ 3 * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg N)
    _ = ((1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, cube_rpow_one_third (Nat.cast_nonneg N)]

/-- A sharp cubic upper estimate plus the lower-liminf estimate gives equivalence.
The lower hypothesis is stated in epsilon form, so no separate boundedness
hypotheses for a real-valued `Filter.liminf` are needed. -/
theorem isEquivalent_of_eventually_cubic_upper
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (g N : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ))
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (g N : ℝ)) :
    (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  isEquivalent_of_eventually_bounds
    (eventually_upper_of_eventually_cubic_upper hupper) hlower

/-- An actual real `liminf` bound yields the epsilon form of the lower estimate.
The ratio is nonnegative, so the bounded-below side condition is automatic. -/
theorem eventually_lower_of_one_le_liminf
    (hlower : (1 : ℝ) ≤ liminf
      (fun N : ℕ ↦ (g N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (g N : ℝ) := by
  intro ε hε
  have hnonneg : ∀ᶠ N : ℕ in atTop,
      (0 : ℝ) ≤ (g N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) :=
    Eventually.of_forall (fun N ↦ div_nonneg (Nat.cast_nonneg (g N)) (cube_root_nonneg N))
  have hratio := eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (by linarith : 1 - ε < (1 : ℝ)) hlower)
    (isBoundedUnder_of_eventually_ge hnonneg)
  filter_upwards [hratio, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  exact ((lt_div_iff₀ (cube_root_pos hpos)).1 hN).le

/-- Version accepting the literal real lower-liminf inequality for the ratio. -/
theorem isEquivalent_of_eventually_cubic_upper_of_liminf
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (g N : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ))
    (hlower : (1 : ℝ) ≤ liminf
      (fun N : ℕ ↦ (g N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop) :
    (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  isEquivalent_of_eventually_cubic_upper hupper (eventually_lower_of_one_le_liminf hlower)

#print axioms cube_root_nonneg
#print axioms cube_root_pos
#print axioms cube_rpow_one_third
#print axioms isEquivalent_iff_tendsto_ratio
#print axioms isEquivalent_of_eventually_bounds
#print axioms eventually_strict_bounds_of_isEquivalent
#print axioms isEquivalent_iff_eventually_bounds
#print axioms not_isEquivalent_of_unbounded_excess
#print axioms not_isEquivalent_of_unbounded_cubic_excess
#print axioms not_isEquivalent_of_nat_cubic_family
#print axioms not_isEquivalent_of_int_cubic_family
#print axioms eventually_upper_of_eventually_cubic_upper
#print axioms isEquivalent_of_eventually_cubic_upper
#print axioms eventually_lower_of_one_le_liminf
#print axioms isEquivalent_of_eventually_cubic_upper_of_liminf

end Erdos241.Criteria
