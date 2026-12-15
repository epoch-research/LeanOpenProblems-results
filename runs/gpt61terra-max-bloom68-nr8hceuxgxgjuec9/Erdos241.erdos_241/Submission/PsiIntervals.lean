import Submission.PrimePowerGap

/-!
# Chebyshev increments and prime powers

For nonnegative endpoints, a strict increment of `ψ` is equivalent to the
existence of a prime power in the half-open interval. This is an elementary
reformulation, not a proof that all fixed-relative-width increments are strict.
-/

open Filter Finset Topology
open ArithmeticFunction hiding log
open scoped Chebyshev

namespace PsiIntervals

/-- Express a `ψ` increment as a sum over the corresponding natural interval. -/
theorem psi_sub_eq_sum {y x : ℝ} (hyx : y ≤ x) :
    ψ x - ψ y = ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, Λ n := by
  have hsub : Ioc 0 ⌊y⌋₊ ⊆ Ioc 0 ⌊x⌋₊ :=
    Ioc_subset_Ioc_right (Nat.floor_mono hyx)
  rw [Chebyshev.psi, Chebyshev.psi, ← sum_sdiff_eq_sub hsub]
  have heq : Ioc 0 ⌊x⌋₊ \ Ioc 0 ⌊y⌋₊ = Ioc ⌊y⌋₊ ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  rw [heq]

/-- On nonnegative endpoints, `ψ` strictly increases exactly when the interval
contains a prime power (including ordinary primes). -/
theorem psi_lt_iff_exists_prime_power {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    ψ y < ψ x ↔ ∃ q : ℕ, IsPrimePow q ∧ y < (q : ℝ) ∧ (q : ℝ) ≤ x := by
  have hx : 0 ≤ x := hy.trans hyx
  rw [← sub_pos, psi_sub_eq_sum hyx]
  rw [Finset.sum_pos_iff_of_nonneg (fun n _ => vonMangoldt_nonneg)]
  constructor
  · rintro ⟨q, hqmem, hqpos⟩
    have hmem := Finset.mem_Ioc.mp hqmem
    exact ⟨q, vonMangoldt_pos_iff.mp hqpos,
      (Nat.floor_lt hy).mp hmem.1, (Nat.le_floor_iff hx).mp hmem.2⟩
  · rintro ⟨q, hq, hqy, hqx⟩
    exact ⟨q, Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hy).mpr hqy,
      (Nat.le_floor_iff hx).mpr hqx⟩, vonMangoldt_pos_iff.mpr hq⟩

/-- The all-width prime-power condition is precisely the assertion that `ψ`
strictly increases on every sufficiently large fixed relative interval. The
assertion remains an explicit hypothesis, not an established fact here. -/
def PsiRelativeIncrements : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ x : ℝ in atTop, ψ (c*x) < ψ x

theorem relative_prime_power_gaps_iff_psi_increments :
    PrimePowerGap.RelativePrimePowerGaps ↔ PsiRelativeIncrements := by
  constructor
  · intro h c hc hc1
    let ε := (1 - c) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [h ε hε, eventually_ge_atTop (1 : ℝ)] with x hx hxpos
    obtain ⟨q, hq, hlo, hhi⟩ := hx
    have hcx0 : 0 ≤ c*x := mul_nonneg hc.le (by linarith)
    have hcxle : c*x ≤ x := by nlinarith
    apply (psi_lt_iff_exists_prime_power hcx0 hcxle).2
    refine ⟨q, hq, ?_, hhi⟩
    have hgap : c*x < (1-ε)*x := by
      have ht : 0 < ((1-ε)-c)*x := mul_pos (by dsimp [ε]; linarith) (by linarith)
      nlinarith
    exact hgap.trans_le hlo
  · intro h ε hε
    let δ := min (ε / 2) (1 / 2 : ℝ)
    let c := 1 - δ
    have hδ : 0 < δ := by dsimp [δ]; exact lt_min (by linarith) (by norm_num)
    have hδhalf : δ ≤ (1/2 : ℝ) := by dsimp [δ]; exact min_le_right _ _
    have hδε : δ ≤ ε := by dsimp [δ]; have := min_le_left (ε / 2) (1 / 2 : ℝ); linarith
    have hc : 0 < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    filter_upwards [h c hc hc1, eventually_ge_atTop (1 : ℝ)] with x hx hxpos
    have hcx0 : 0 ≤ c*x := mul_nonneg hc.le (by linarith)
    have hcxle : c*x ≤ x := by nlinarith
    obtain ⟨q, hq, hlo, hhi⟩ := (psi_lt_iff_exists_prime_power hcx0 hcxle).1 hx
    refine ⟨q, hq, ?_, hhi⟩
    have hscale : (1-ε)*x ≤ c*x := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      dsimp [c]
      linarith
    exact hscale.trans (le_of_lt hlo)

/-- An all-width strict-increment theorem for `ψ`, if supplied, is enough for
the desired liminf. The increment condition is an explicit hypothesis. -/
theorem liminf_ge_one_of_psi_increments (h : PsiRelativeIncrements)
    {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop :=
  PrimePowerGap.liminf_ratio_ge_one_of_prime_power_gaps
    (relative_prime_power_gaps_iff_psi_increments.mpr h) hr

/-- The same conditional implication in the exact triple normalization. -/
theorem triple_liminf_ge_one_of_psi_increments (h : PsiRelativeIncrements) :
    (1 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  simpa only [BoseAsymptotic.scale, Nat.cast_ofNat] using
    (liminf_ge_one_of_psi_increments h (r := 3) (by decide))

#print axioms psi_sub_eq_sum
#print axioms psi_lt_iff_exists_prime_power
#print axioms relative_prime_power_gaps_iff_psi_increments
#print axioms liminf_ge_one_of_psi_increments
#print axioms triple_liminf_ge_one_of_psi_increments

end PsiIntervals
