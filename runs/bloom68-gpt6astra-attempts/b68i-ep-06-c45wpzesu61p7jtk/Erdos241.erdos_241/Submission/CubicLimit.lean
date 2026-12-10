import Submission.Bounds

/-!
# Cubic-density formulation of the B₃ asymptotic

For a nonnegative function, equivalence to the real cube root is exactly
convergence of its cubic density to one. The equivalent two-sided cubic
inequalities make the missing leading-constant estimate explicit. None of
these equivalences assumes or proves convergence for the B₃ maximum.
-/

open Filter
open scoped Asymptotics Topology

namespace B3

/-- Cubing the normalization removes the real exponent without changing the limit. -/
theorem equiv_cuberoot_iff_cubic_limit {F : ℕ → ℝ} (hF : ∀ N, 0 ≤ F N) :
    (F ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      Tendsto (fun N ↦ F N ^ 3 / (N : ℝ)) atTop (𝓝 1) := by
  have hG : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    apply ne_of_gt
    exact Real.rpow_pos_of_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)) _
  rw [Asymptotics.isEquivalent_iff_tendsto_one hG]
  have hcube (N : ℕ) : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N)
      (by decide : (3 : ℕ) ≠ 0)
  constructor
  · intro h
    have h' := h.pow 3
    simpa only [Pi.div_apply, div_pow, hcube, one_pow] using h'
  · intro h
    have h' := h.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by norm_num))
    have hroot (N : ℕ) : (F N ^ 3 / (N : ℝ)) ^ ((1 : ℝ) / 3) =
        F N / (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.div_rpow (pow_nonneg (hF N) _) (Nat.cast_nonneg N)]
      congr 1
      simpa [one_div] using Real.pow_rpow_inv_natCast (hF N)
        (by decide : (3 : ℕ) ≠ 0)
    simpa only [hroot, Real.one_rpow, Pi.div_def] using h'

/-- A ratio limit is equivalent to eventual two-sided cubic bounds for every
positive error. The zero input is harmless because the bounds are eventual. -/
theorem cubic_limit_iff_eventually_sandwich (F : ℕ → ℝ) :
    Tendsto (fun N ↦ F N ^ 3 / (N : ℝ)) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (1 - ε) * (N : ℝ) ≤ F N ^ 3 ∧ F N ^ 3 ≤ (1 + ε) * (N : ℝ) := by
  constructor
  · intro h ε hε
    have hlo := h.eventually_const_lt (show 1 - ε < (1 : ℝ) by linarith)
    have hhi := h.eventually_lt_const (show (1 : ℝ) < 1 + ε by linarith)
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlo, hhi] with N hN hlo hhi
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    exact ⟨le_of_lt ((lt_div_iff₀ hpos).mp hlo),
      le_of_lt ((div_lt_iff₀ hpos).mp hhi)⟩
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhalf := h (ε / 2) (by linarith)
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hhalf.and (eventually_ge_atTop (1 : ℕ)))
    refine ⟨M, fun N hNM ↦ ?_⟩
    obtain ⟨⟨hlo, hhi⟩, hN⟩ := hM N hNM
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hlo' : 1 - ε / 2 ≤ F N ^ 3 / (N : ℝ) := (le_div_iff₀ hpos).mpr hlo
    have hhi' : F N ^ 3 / (N : ℝ) ≤ 1 + ε / 2 := (div_le_iff₀ hpos).mpr hhi
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- A real-power-free equivalent formulation of the conjectural limit. -/
theorem maxSize_equiv_iff_cubic_limit :
    ((fun N ↦ (maxSize N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      Tendsto (fun N ↦ (maxSize N 3 : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1) :=
  equiv_cuberoot_iff_cubic_limit (fun _N ↦ Nat.cast_nonneg _)

/-- The exact two-sided estimates still needed for the conjecture. -/
theorem maxSize_equiv_iff_eventually_sandwich :
    ((fun N ↦ (maxSize N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (1 - ε) * (N : ℝ) ≤ (maxSize N 3 : ℝ) ^ 3 ∧
          (maxSize N 3 : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ) :=
  maxSize_equiv_iff_cubic_limit.trans (cubic_limit_iff_eventually_sandwich _)

/-- Dense prime-power cubes would provide the lower half of the sandwich.
This is a conditional interface, not an assertion of that density hypothesis. -/
theorem eventually_lower_cube_of_dense_primePowers
    (hdense : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∃ q : ℕ, IsPrimePow q ∧ q ^ 3 ≤ N ∧ (1 - ε) * (N : ℝ) ≤ (q : ℝ) ^ 3) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ≤ (maxSize N 3 : ℝ) ^ 3 := by
  intro ε hε
  filter_upwards [hdense ε hε] with N hN
  obtain ⟨q, hq, hqN, hlower⟩ := hN
  have hqf : q ≤ maxSize N 3 :=
    (primePower_le_maxSize_cube hq).trans (maxSize_mono 3 hqN)
  have hcube : (q : ℝ) ^ 3 ≤ (maxSize N 3 : ℝ) ^ 3 := by
    exact_mod_cast Nat.pow_le_pow_left hqf 3
  exact hlower.trans hcube

end B3
