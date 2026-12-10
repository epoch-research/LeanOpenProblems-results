import Submission.Extremal

/-!
# The sharp B₃ lower bound, conditional on relative prime-power density

The number-theoretic input isolated here is `BoseChowla.PrimePowerRelativeDensity`:
for each fixed `0 < ε < 1`, every sufficiently large real interval
`((1 - ε) * x, x]` contains a prime power. This is a *hypothesis*, not a theorem
proved in this file. A fixed-factor Bertrand theorem does not supply this input.

The conditional theorem `Erdos241.eventually_f_three_lower_of_primePowerRelativeDensity`
gives the sharp lower constant from that input and the verified finite Bose--Chowla
construction. No sharp upper bound or asymptotic equivalence for `f` is used.
`Submission.Extremal` supplies `f` and its proved finite lower-bound/monotonicity
lemmas. This module does not import either conjectural declaration.

We also identify the density input exactly with strict growth of Chebyshev's `psi`
on each such interval. Convergence of `psi x / x` to any positive constant is a
sufficient (stronger) hypothesis. None of these hypotheses is declared as an axiom.
The hypothesis is discharged unconditionally in `Submission.TauberianBoseChowla`.
-/

open Filter
open scoped Topology

namespace BoseChowla

/-- The precise relative-gap input needed to interpolate prime-power constructions.
This definition asserts no proof of that number-theoretic input. -/
def PrimePowerRelativeDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ,
      IsPrimePow q ∧ (1 - ε) * x < (q : ℝ) ∧ (q : ℝ) ≤ x

/-- A relative-gap theorem for primes suffices, by taking exponent one. -/
theorem primePowerRelativeDensity_of_primeRelativeDensity
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ x : ℝ in atTop, ∃ p : ℕ,
        p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x) :
    PrimePowerRelativeDensity := by
  intro ε hε hε1
  filter_upwards [h ε hε hε1] with x hx
  obtain ⟨p, hp, hlo, hhi⟩ := hx
  exact ⟨p, hp.isPrimePow, hlo, hhi⟩

/-- The input can equivalently be proved just at natural-number endpoints.
The passage to real endpoints absorbs the rounding error by using `ε / 2`. -/
theorem primePowerRelativeDensity_iff_nat :
    PrimePowerRelativeDensity ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᶠ n : ℕ in atTop, ∃ q : ℕ,
          IsPrimePow q ∧ (1 - ε) * (n : ℝ) < (q : ℝ) ∧ q ≤ n := by
  constructor
  · intro h ε hε hε1
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (h ε hε hε1)] with n hn
    obtain ⟨q, hq, hlo, hhi⟩ := hn
    exact ⟨q, hq, hlo, by exact_mod_cast hhi⟩
  · intro h ε hε hε1
    have hhalf := h (ε / 2) (by positivity) (by linarith)
    filter_upwards [tendsto_nat_floor_atTop.eventually hhalf,
      eventually_ge_atTop (2 / ε), eventually_ge_atTop (0 : ℝ)] with x hx hxε hx0
    obtain ⟨q, hq, hlo, hhi⟩ := hx
    refine ⟨q, hq, ?_, ?_⟩
    · have hround : (1 - ε / 2) * (x - 1) <
          (1 - ε / 2) * (⌊x⌋₊ : ℝ) :=
        mul_lt_mul_of_pos_left (by linarith [Nat.lt_floor_add_one x]) (by linarith)
      have hxε' : 2 ≤ x * ε := (div_le_iff₀ hε).mp hxε
      nlinarith
    · exact (show (q : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hhi).trans (Nat.floor_le hx0)

/-- `psi` grows strictly across an interval exactly when that interval contains a
prime power. This uses only the nonnegativity and support of the von Mangoldt function. -/
theorem psi_lt_iff_exists_isPrimePow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Chebyshev.psi a < Chebyshev.psi b ↔
      ∃ q : ℕ, IsPrimePow q ∧ a < (q : ℝ) ∧ (q : ℝ) ≤ b := by
  have hb : 0 ≤ b := ha.trans hab
  have hsub : Finset.Ioc 0 ⌊a⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ :=
    Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab)
  have hsum := Finset.sum_sdiff (f := fun n ↦ ArithmeticFunction.vonMangoldt n) hsub
  have hpos : Chebyshev.psi a < Chebyshev.psi b ↔
      0 < ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
        ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi
    constructor <;> intro h <;> linarith
  rw [hpos, Finset.sum_pos_iff_of_nonneg
    (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
  constructor
  · rintro ⟨q, hq, hpos⟩
    obtain ⟨hqb, hqa⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hq0, hqb⟩ := Finset.mem_Ioc.mp hqb
    have hqa' : ⌊a⌋₊ < q := by
      simp only [Finset.mem_Ioc] at hqa
      omega
    exact ⟨q, ArithmeticFunction.vonMangoldt_pos_iff.mp hpos,
      Nat.lt_of_floor_lt hqa', (Nat.le_floor_iff hb).mp hqb⟩
  · rintro ⟨q, hq, hqa, hqb⟩
    refine ⟨q, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
      ArithmeticFunction.vonMangoldt_pos_iff.mpr hq⟩
    · exact Finset.mem_Ioc.mpr ⟨hq.pos, (Nat.le_floor_iff hb).mpr hqb⟩
    · intro hmem
      exact (Nat.not_le_of_lt ((Nat.floor_lt ha).mpr hqa))
        (Finset.mem_Ioc.mp hmem).2

/-- An equivalent formulation of the missing input requiring only strict growth,
not a prime number theorem or a quantitative estimate for the increment. -/
theorem primePowerRelativeDensity_iff_psi_growth :
    PrimePowerRelativeDensity ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᶠ x : ℝ in atTop, Chebyshev.psi ((1 - ε) * x) < Chebyshev.psi x := by
  constructor
  · intro h ε hε hε1
    filter_upwards [h ε hε hε1, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (psi_lt_iff_exists_isPrimePow
      (mul_nonneg (by linarith) hx0) (by nlinarith)).mpr hx
  · intro h ε hε hε1
    filter_upwards [h ε hε hε1, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (psi_lt_iff_exists_isPrimePow
      (mul_nonneg (by linarith) hx0) (by nlinarith)).mp hx

/-- A positive linear asymptotic for `psi` supplies relative prime-power density.
The convergence is an explicit hypothesis: this is not a proof of that asymptotic. -/
theorem primePowerRelativeDensity_of_psi_ratio_tendsto {c : ℝ} (hc : 0 < c)
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 c)) :
    PrimePowerRelativeDensity := by
  apply primePowerRelativeDensity_iff_psi_growth.mpr
  intro ε hε hε1
  have hr : 0 < 1 - ε := by linarith
  have hscaled : Tendsto (fun x : ℝ ↦ Chebyshev.psi ((1 - ε) * x) / x)
      atTop (𝓝 ((1 - ε) * c)) := by
    have h := (hpsi.comp (tendsto_id.const_mul_atTop hr)).const_mul (1 - ε)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp
    field_simp
  have hlt := hscaled.eventually_lt hpsi (show (1 - ε) * c < c by nlinarith)
  filter_upwards [hlt, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  exact (div_lt_div_iff_of_pos_right hx0).mp hx

end BoseChowla

namespace Erdos241

/-- A wrapper around the existing finite construction using Mathlib's prime-power predicate. -/
theorem isPrimePow_le_f_three {q : ℕ} (hq : IsPrimePow q) :
    q ≤ f (q ^ 3 - 1) 3 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  exact primePower_le_f_three p k (Nat.ne_of_gt hk)

/-- Monotone interpolation, including the endpoint `q^3 - 1 = N`. -/
theorem isPrimePow_le_f_three_of_cube_le {q N : ℕ} (hq : IsPrimePow q)
    (hN : q ^ 3 ≤ N + 1) : q ≤ f N 3 :=
  (isPrimePow_le_f_three hq).trans (f_monotone 3 (by omega))

/-- A prime power below the real cube root gives an admissible finite construction. -/
theorem isPrimePow_le_f_three_of_le_root {q N : ℕ} (hq : IsPrimePow q)
    (hN : (q : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3)) : q ≤ f N 3 := by
  have hroot : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (x := (N : ℝ)) (n := 3) (by positivity) (by decide)
  have hcube : (q : ℝ) ^ 3 ≤ (N : ℝ) := by
    simpa only [hroot] using pow_le_pow_left₀ (Nat.cast_nonneg q) hN 3
  have hcube' : q ^ 3 ≤ N := by exact_mod_cast hcube
  exact isPrimePow_le_f_three_of_cube_le hq (by omega)

/-- The sharp asymptotic **lower** bound, conditional only on relative prime-power
 density. This does not prove the matching upper bound or `erdos_241`. -/
theorem eventually_f_three_lower_of_primePowerRelativeDensity
    (h : BoseChowla.PrimePowerRelativeDensity) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) := by
  by_cases hε1 : ε < 1
  · have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (h ε hε hε1)] with N hN
    obtain ⟨q, hq, hlo, hhi⟩ := hN
    exact hlo.le.trans (by exact_mod_cast isPrimePow_le_f_three_of_le_root hq hhi)
  · apply Filter.Eventually.of_forall
    intro N
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans (Nat.cast_nonneg _)

/-- An explicit-threshold version of the conditional lower bound. -/
theorem f_three_lower_of_primePowerRelativeDensity
    (h : BoseChowla.PrimePowerRelativeDensity) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) :=
  Filter.eventually_atTop.mp (eventually_f_three_lower_of_primePowerRelativeDensity h hε)

/-- Convenience corollary for a future proof of the prime number theorem in its
`psi x / x → 1` form. The analytic theorem remains an explicit premise. -/
theorem eventually_f_three_lower_of_psi_ratio_tendsto
    (hpsi : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) :=
  eventually_f_three_lower_of_primePowerRelativeDensity
    (BoseChowla.primePowerRelativeDensity_of_psi_ratio_tendsto zero_lt_one hpsi) hε

end Erdos241
