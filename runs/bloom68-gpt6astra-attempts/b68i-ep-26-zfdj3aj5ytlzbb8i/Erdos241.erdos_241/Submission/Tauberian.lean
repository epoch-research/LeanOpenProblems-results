import Submission.Tauberian.WienerIkehara
import Submission.Bounds

/-!
# An unconditional Tauberian input for the Bose--Chowla lower asymptotic

The full bounded Wiener--Ikehara theorem is proved in
`Submission.Tauberian.WienerIkehara`, using the other files in that subdirectory.
Here it is applied to the von Mangoldt function.  We obtain `ψ(x)/x → 1`,
relative prime and prime-power density, and the sharp eventual lower bound
for the strong B₃ extremal function.

The modulus-one boundary specialization and the elementary downstream transfers
are adapted from `/workspace/research/lower_density/Interfaces.lean`.  They are
included here so no research file or external unbuilt source is a dependency.
Unlike the research interface, the Tauberian input here is proved.

There is no claim about the missing sharp upper bound, and this file does not
import or modify `Submission.Spec`.
-/

namespace Erdos241.Tauberian

open Filter Finset
open scoped Topology Asymptotics

/-- The density input actually needed by the finite-field construction. -/
def RelativePrimePowerDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ x : ℝ in atTop,
    ∃ q : ℕ, IsPrimePow q ∧ (1 - ε) * x < (q : ℝ) ∧ (q : ℝ) ≤ x

/-- The slightly stronger prime version requested in the research question. -/
def RelativePrimeDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ x : ℝ in atTop,
    ∃ p : ℕ, p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x

theorem primePowerDensity_of_primeDensity (h : RelativePrimeDensity) :
    RelativePrimePowerDensity := by
  intro ε hε hε1
  filter_upwards [h ε hε hε1] with x hx
  obtain ⟨p, hp, hl, hu⟩ := hx
  exact ⟨p, hp.isPrimePow, hl, hu⟩

/-- A strictly increasing summatory function has a support point between its endpoints.
The support condition suffices; no asymptotic or positivity assertion is hidden here. -/
theorem exists_support_of_sum_lt {a : ℕ → ℝ} {P : ℕ → Prop}
    (ha : ∀ n, ¬ P n → a n = 0) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (hinc : (∑ n ∈ Ioc 0 ⌊y⌋₊, a n) < ∑ n ∈ Ioc 0 ⌊x⌋₊, a n) :
    ∃ n : ℕ, P n ∧ y < (n : ℝ) ∧ (n : ℝ) ≤ x := by
  classical
  by_contra h
  have hsub : Ioc 0 ⌊y⌋₊ ⊆ Ioc 0 ⌊x⌋₊ :=
    Ioc_subset_Ioc_right (Nat.floor_mono hxy)
  have heq : (∑ n ∈ Ioc 0 ⌊y⌋₊, a n) = ∑ n ∈ Ioc 0 ⌊x⌋₊, a n := by
    apply sum_subset hsub
    intro n hn hnot
    have hn0 : 0 < n := (mem_Ioc.mp hn).1
    have hny : ⌊y⌋₊ < n := by
      by_contra hnle
      exact hnot (mem_Ioc.mpr ⟨hn0, by omega⟩)
    have hyl : y < (n : ℝ) := (Nat.floor_lt hy).mp hny
    have hnx : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (hy.trans hxy))
    apply ha n
    exact fun hp ↦ h ⟨n, hp, hyl, hnx⟩
  exact (ne_of_lt hinc) heq

/-- A ratio asymptotic implies eventual strict growth across any fixed relative interval. -/
theorem eventual_strict_growth_of_tendsto {F : ℝ → ℝ}
    (hF : Tendsto (fun x ↦ F x / x) atTop (𝓝 1)) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ x : ℝ in atTop, F (c * x) < F x := by
  have hscale : Tendsto (fun x : ℝ ↦ c * x) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have hd := hF.sub ((hF.comp hscale).mul_const c)
  have hpos := hd.eventually_const_lt (show (0 : ℝ) < 1 - 1 * c by simpa using sub_pos.mpr hc1)
  filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with x hdelta hx
  have heq : F x / x - F (c * x) / (c * x) * c = (F x - F (c * x)) / x := by
    field_simp
  dsimp only [Function.comp_apply] at hdelta
  rw [heq] at hdelta
  have : 0 < F x - F (c * x) := (div_pos_iff_of_pos_right hx).mp hdelta
  exact sub_pos.mp this

/-- `ψ(x)/x → 1` is enough: Bose–Chowla accepts prime powers, so removing them is optional. -/
theorem primePowerDensity_of_psi_asymptotic
    (hψ : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1)) :
    RelativePrimePowerDensity := by
  intro ε hε hε1
  have hc : 0 < 1 - ε := sub_pos.mpr hε1
  have hinc := eventual_strict_growth_of_tendsto hψ hc (by linarith : 1 - ε < 1)
  filter_upwards [hinc, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  exact exists_support_of_sum_lt
    (fun n hn ↦ ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn)
    (mul_nonneg hc.le hx0) (by nlinarith) hx

/-- The usual prime-density route can use `θ` without ever proving a formula for `π`. -/
theorem primeDensity_of_theta_asymptotic
    (hθ : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1)) :
    RelativePrimeDensity := by
  intro ε hε hε1
  have hc : 0 < 1 - ε := sub_pos.mpr hε1
  have hinc := eventual_strict_growth_of_tendsto hθ hc (by linarith : 1 - ε < 1)
  filter_upwards [hinc, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  simp only [Chebyshev.theta, sum_filter] at hx
  exact exists_support_of_sum_lt (P := Nat.Prime)
    (fun n hn ↦ if_neg hn) (mul_nonneg hc.le hx0) (by nlinarith) hx

/-- Existing Mathlib already supplies the *continuous boundary remainder*
needed by Wiener–Ikehara. Use residue class `1` modulo `1`. -/
theorem vonMangoldt_continuous_boundary :
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        G s = LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s - 1 / (s - 1) := by
  refine ⟨ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1),
    ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux _, ?_⟩
  intro s hs
  have h := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
    (a := (1 : ZMod 1)) isUnit_one hs
  have hres : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1) =
      fun n ↦ ArithmeticFunction.vonMangoldt n := by
    funext n
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq, Subsingleton.elim (n : ZMod 1) 1, if_true]
  simpa only [hres, Nat.totient_one, Nat.cast_one, inv_one] using h

/-- The extra step needed if one specifically wants primes, rather than prime powers. -/
theorem theta_asymptotic_of_psi_asymptotic
    (hψ : Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsq := Real.sq_sqrt hx.le
    dsimp only [Function.comp_apply]
    field_simp
    nlinarith
  have hsmall : Real.sqrt =o[atTop] (fun x : ℝ ↦ x) :=
    (Asymptotics.isLittleO_iff_tendsto (fun x hx ↦ by simp [hx])).mpr hsqrt
  have he := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsmall).tendsto_div_nhds_zero
  have h := hψ.sub he
  convert h using 1
  · funext x
    simp only [Pi.sub_apply]
    ring
  · simp

/-- **Prime number theorem in Chebyshev's ψ formulation.**  This theorem has
no Tauberian, density, or unproved analytic hypothesis. -/
theorem psi_asymptotic :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  exact bounded_wiener_ikehara ArithmeticFunction.vonMangoldt
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    ⟨Real.log 4 + 4, fun _ hx ↦ Chebyshev.psi_le_const_mul_self hx⟩
    vonMangoldt_continuous_boundary

/-- The analogous unconditional asymptotic for the prime-only Chebyshev function. -/
theorem theta_asymptotic :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) :=
  theta_asymptotic_of_psi_asymptotic psi_asymptotic

/-- Every fixed relative interval near a sufficiently large endpoint contains
a prime power. -/
theorem primePowerDensity : RelativePrimePowerDensity :=
  primePowerDensity_of_psi_asymptotic psi_asymptotic

/-- In fact every such relative interval contains a prime. -/
theorem primeDensity : RelativePrimeDensity :=
  primeDensity_of_theta_asymptotic theta_asymptotic

/-- Once density is supplied, no additional combinatorics is needed. -/
theorem eventual_lower_of_primePowerDensity (h : RelativePrimePowerDensity) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤
        (Erdos241.Basic.intervalMax N 3 : ℝ) := by
  intro ε hε
  by_cases hε1 : ε < 1
  · have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [hroot.eventually (h ε hε hε1)] with N hN
    obtain ⟨q, hq, hl, hu⟩ := hN
    have hc : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = N := by
      simpa only [one_div, Nat.cast_ofNat] using
        (Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by decide : (3 : ℕ) ≠ 0))
    have hqN : q ^ 3 ≤ N := by
      have hqR : (q : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by
        calc
          (q : ℝ) ^ (3 : ℕ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
            gcongr
          _ = N := hc
      exact_mod_cast hqR
    have hm : (q : ℝ) ≤ (Erdos241.Basic.intervalMax N 3 : ℝ) := by
      exact_mod_cast Erdos241.Bounds.primePower_le_intervalMax_of_cube_le hq hqN
    exact hl.le.trans hm
  · filter_upwards [] with N
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - ε ≤ 0)
      (Erdos241.Bounds.rpow_one_third_nonneg N)).trans (Nat.cast_nonneg _)

/-- The literal lower-liminf formulation available in `Submission.Bounds`. -/
theorem one_le_liminf_of_primePowerDensity (h : RelativePrimePowerDensity) :
    1 ≤ liminf Erdos241.Bounds.ratio atTop := by
  apply Erdos241.Bounds.one_le_liminf_ratio_iff.mpr
  intro ε hε
  exact (Erdos241.Bounds.eventually_lower_bound_iff_ratio (1 - ε)).mp
    (eventual_lower_of_primePowerDensity h ε hε)

/-- The sharp **lower** Bose--Chowla asymptotic, now unconditional. -/
theorem eventual_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤
        (Erdos241.Basic.intervalMax N 3 : ℝ) :=
  eventual_lower_of_primePowerDensity primePowerDensity

/-- The corresponding lower-liminf bound for the ratio defined in `Submission.Bounds`. -/
theorem one_le_liminf_ratio :
    1 ≤ liminf Erdos241.Bounds.ratio atTop :=
  one_le_liminf_of_primePowerDensity primePowerDensity

end Erdos241.Tauberian
