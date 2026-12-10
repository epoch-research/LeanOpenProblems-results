import Submission.PartialResults

set_option autoImplicit false

/-!
# Exact asymptotic reduction for Erdős problem 241

This standalone file imports only `PartialResults` (and hence Mathlib), never
`Submission.Spec`.  The `f` used throughout is `Erdos241Research.f`, the verbatim
copy of the specification's natural-number maximum over strong B_r sets.

The unconditional reduction is to **both** explicit cubic bounds.  The
upper-bound-only reduction additionally assumes `PrimeApproximation`, a precise
short-relative-interval statement about ordinary primes.  That assumption is
an explicit theorem parameter, not an axiom or an imported unproved result.
-/

namespace Erdos241Research

open Filter
open scoped Topology Asymptotics

/-- The exact sharp upper bound that remains to be established. -/
def SharpCubicUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (f N 3 : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ)

/-- Constant-one lower asymptotics, expressed without roots or quotients. -/
def SharpCubicLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (1 - ε) * (N : ℝ) ≤ (f N 3 : ℝ) ^ 3

/-- A standard consequence of relative prime gaps tending to zero (or of PNT).
No prime-number theorem is assumed implicitly or proved in this file. -/
def PrimeApproximation : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    ∃ p : ℕ, p.Prime ∧ (1 - δ) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x

/-- The real cube root really cubes to N, including N = 0. -/
lemma nat_cuberoot_cubed (N : ℕ) :
    ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
  simpa only [one_div, Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow (n := 3) (Nat.cast_nonneg N) (by decide))

lemma normalized_cube (N : ℕ) :
    ((f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 =
      (f N 3 : ℝ) ^ 3 / (N : ℝ) := by
  rw [div_pow, nat_cuberoot_cubed]

/-- Exact passage between Mathlib's asymptotic equivalence, its quotient limit,
and the pure cubic quotient.  No positivity of f or assumption at N = 0 is
needed; only the denominator is eventually nonzero. -/
theorem three_asymptotic_iff_cubic_ratio :
    ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    Tendsto (fun N : ℕ ↦ (f N 3 : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1) := by
  have hne : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  change Tendsto (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3))
    atTop (𝓝 1) ↔ _
  constructor
  · intro h
    simpa only [one_pow, normalized_cube] using h.pow 3
  · intro h
    have hr := h.rpow_const (p := (1 : ℝ) / 3) (Or.inl one_ne_zero)
    have hid (N : ℕ) :
        ((f N 3 : ℝ) ^ 3 / (N : ℝ)) ^ ((1 : ℝ) / 3) =
          (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← normalized_cube, one_div]
      exact Real.pow_rpow_inv_natCast (by positivity) (by decide : 3 ≠ 0)
    simpa only [Real.one_rpow, hid] using hr

/-- Epsilon bounds on the unnormalized cubes are exactly convergence of their
quotient to one.  Natural-number subtraction is deliberately not used. -/
theorem cubic_ratio_iff_bounds :
    Tendsto (fun N : ℕ ↦ (f N 3 : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1) ↔
      SharpCubicLower ∧ SharpCubicUpper := by
  constructor
  · intro h
    constructor
    · intro ε hε
      filter_upwards [h.eventually (le_mem_nhds (show (1 : ℝ) - ε < 1 by linarith)),
        eventually_gt_atTop (0 : ℕ)] with N hb hN
      exact (le_div_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)).mp hb
    · intro ε hε
      filter_upwards [h.eventually (ge_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
        eventually_gt_atTop (0 : ℕ)] with N hb hN
      exact (div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)).mp hb
  · rintro ⟨hl, hu⟩
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hl ((1 - a) / 2) (by linarith),
        eventually_gt_atTop (0 : ℕ)] with N hb hN
      have := (le_div_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)).mpr hb
      linarith
    · intro a ha
      filter_upwards [hu ((a - 1) / 2) (by linarith),
        eventually_gt_atTop (0 : ℕ)] with N hb hN
      have := (div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)).mpr hb
      linarith

/-- Unconditional exact equivalence for the original r = 3 asymptotic statement.
In particular, an upper bound alone is not silently treated as equivalent. -/
theorem three_asymptotic_iff_cubic_bounds :
    ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      SharpCubicLower ∧ SharpCubicUpper :=
  three_asymptotic_iff_cubic_ratio.trans cubic_ratio_iff_bounds

/-- The reduction written entirely with explicit eventual pure cubic bounds. -/
theorem three_asymptotic_iff_explicit_cubic_bounds :
    ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ≤ (f N 3 : ℝ) ^ 3) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (f N 3 : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ)) :=
  three_asymptotic_iff_cubic_bounds

/-- Once the sharp lower bound is supplied, the sharp upper bound is the exact
remaining statement, in both directions. -/
theorem three_asymptotic_iff_upper_of_lower (hl : SharpCubicLower) :
    ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔ SharpCubicUpper := by
  rw [three_asymptotic_iff_cubic_bounds]
  exact and_iff_right hl

/-- The constructed B_3 set at p^3 - 2 fits inside every larger interval. -/
lemma prime_le_f_of_cube_le {p N : ℕ} (hp : p.Prime) (hN : p ^ 3 ≤ N) :
    p ≤ f N 3 :=
  (bose_chowla_prime p 3 hp (by decide)).trans
    (f_mono 3 ((Nat.sub_le _ _).trans hN))

/-- Conditional sharp lower bound in the original cube-root normalization.
The proof uses p ≤ N^(1/3), so the actual endpoint p^3 - 2 is respected. -/
theorem eventually_root_lower_of_primeApproximation (hpr : PrimeApproximation)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (1 - δ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) := by
  have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hroot.eventually (hpr δ hδ)] with N hN
  obtain ⟨p, hp, hpl, hpu⟩ := hN
  have hpc : (p : ℝ) ^ 3 ≤ (N : ℝ) := by
    calc
      (p : ℝ) ^ 3 ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hpu 3
      _ = (N : ℝ) := nat_cuberoot_cubed N
  have hpf : (p : ℝ) ≤ (f N 3 : ℝ) := by
    exact_mod_cast prime_le_f_of_cube_le hp (by exact_mod_cast hpc)
  exact hpl.trans hpf

/-- Bose–Chowla plus relative prime approximation proves the sharp pure cubic
lower bound, with its exact coefficient 1 - ε (not (1 - ε)^3). -/
theorem sharpCubicLower_of_primeApproximation (hpr : PrimeApproximation) :
    SharpCubicLower := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · exact Eventually.of_forall fun N ↦
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg N)).trans
        (by positivity)
  have hδ : 0 < ε / 3 := by linarith
  have hδ1 : 0 ≤ 1 - ε / 3 := by linarith
  filter_upwards [eventually_root_lower_of_primeApproximation hpr hδ] with N hN
  have hcoeff : 1 - ε ≤ (1 - ε / 3) ^ 3 := by
    calc
      1 - ε ≤ 1 - ε + (ε / 3) ^ 2 * (3 - ε / 3) :=
        le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith))
      _ = (1 - ε / 3) ^ 3 := by ring
  calc
    (1 - ε) * (N : ℝ) ≤ (1 - ε / 3) ^ 3 * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg N)
    _ = ((1 - ε / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, nat_cuberoot_cubed]
    _ ≤ (f N 3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg hδ1 (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hN 3

/-- Under the explicitly stated prime hypothesis, the original asymptotic
conjecture is equivalent to exactly the sharp cubic upper bound. -/
theorem three_asymptotic_iff_upper_of_primeApproximation (hpr : PrimeApproximation) :
    ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔ SharpCubicUpper :=
  three_asymptotic_iff_upper_of_lower (sharpCubicLower_of_primeApproximation hpr)

/-- A conditional proof of precisely the original r = 3 statement.  Both
remaining hypotheses are exposed as arguments, and neither sorry in Spec is used. -/
theorem three_asymptotic_of_upper_and_primeApproximation
    (hu : SharpCubicUpper) (hpr : PrimeApproximation) :
    (fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  (three_asymptotic_iff_upper_of_primeApproximation hpr).mpr hu

/-! ### Real liminf/limsup statements, with boundedness proved explicitly -/

/-- The previously proved counting bound makes the cubic quotient bounded,
including the totalized real quotient at N = 0. -/
lemma cubic_ratio_le_eighteen (N : ℕ) :
    (f N 3 : ℝ) ^ 3 / (N : ℝ) ≤ 18 := by
  by_cases hN : N = 0
  · simp [hN]
  apply (div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero hN)).mpr
  exact_mod_cast f_three_cubic_bound N

/-- A convenient non-sharp bound used only to justify real liminf/limsup. -/
lemma root_ratio_le_three (N : ℕ) :
    (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 3)
    (by decide : 3 ≠ 0)).mp
  rw [normalized_cube]
  exact (cubic_ratio_le_eighteen N).trans (by norm_num)

/-- The sharp lower-liminf assertion follows from the explicit prime hypothesis;
no sharp upper bound is needed for this implication. -/
theorem one_le_liminf_root_ratio_of_primeApproximation (hpr : PrimeApproximation) :
    1 ≤ liminf (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop := by
  have hub : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) :=
    isBoundedUnder_of ⟨3, root_ratio_le_three⟩
  have hlb : IsBoundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) :=
    isBoundedUnder_of ⟨0, fun N ↦ by positivity⟩
  apply (le_liminf_iff' hub.isCoboundedUnder_ge hlb).mpr
  intro a ha
  filter_upwards [eventually_root_lower_of_primeApproximation hpr (sub_pos.mpr ha),
    eventually_gt_atTop (0 : ℕ)] with N hb hN
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)).mpr
  simpa only [sub_sub_cancel] using hb

/-- Unconditionally, the normalized maximum is at least one arbitrarily far
out: use prime cubes and Euclid's theorem.  This is a *frequent* bound, not an
eventual bound, and thus must not be mistaken for the sharp lower liminf. -/
theorem frequently_one_le_root_ratio :
    ∃ᶠ N : ℕ in atTop, 1 ≤ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
  apply frequently_atTop.mpr
  intro M
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 1)
  refine ⟨p ^ 3, ?_, ?_⟩
  · exact (Nat.le_succ M).trans (hpM.trans (le_self_pow hp.one_le (by decide : 3 ≠ 0)))
  · have hroot : ((p ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = (p : ℝ) := by
      rw [Nat.cast_pow, one_div]
      exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg p) (by decide : 3 ≠ 0)
    rw [hroot]
    apply (le_div_iff₀ (show (0 : ℝ) < p by exact_mod_cast hp.pos)).mpr
    simpa only [one_mul] using
      (show (p : ℝ) ≤ (f (p ^ 3) 3 : ℝ) by
        exact_mod_cast prime_le_f_of_cube_le hp le_rfl)

/-- The unconditional sharp constant supplied by the available prime
construction is a limsup lower bound; no prime-density input is used here. -/
theorem one_le_limsup_root_ratio :
    1 ≤ limsup (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop :=
  le_limsup_of_frequently_le frequently_one_le_root_ratio
    (isBoundedUnder_of ⟨3, root_ratio_le_three⟩)

/-! ### Dependency audit

Every declaration below must depend only on the usual foundational axioms
`propext`, `Classical.choice`, and `Quot.sound` (or a subset of them).
The conditional hypotheses remain theorem parameters, not axioms.
-/


end Erdos241Research
