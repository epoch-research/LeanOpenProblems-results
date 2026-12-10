import FormalConjecturesUtil

/-!
# Auxiliary criteria for cube-root asymptotics

These lemmas apply to arbitrary functions `F : ℕ → ℕ`. They do not use any
problem-specific definitions or assert that any particular function satisfies
the obstruction hypotheses.
-/

open Filter Asymptotics
open scoped Topology

namespace AsymptoticCriterion

/-- Cubing the real cube root recovers every nonnegative real number, including zero. -/
theorem cube_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [Real.rpow_pow_comm hx, ← Real.rpow_natCast_mul hx]
  norm_num

/-- Cube-root asymptotic equivalence forces the normalized cubes to tend to one. -/
theorem tendsto_cube_div_of_isEquivalent_cuberoot {F : ℕ → ℕ}
    (hF : (fun N ↦ (F N : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) :
    Tendsto (fun N ↦ (F N : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1) := by
  have hroot_ne : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hratio : Tendsto
      (fun N : ℕ ↦ (F N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hroot_ne).mp hF
  simpa only [div_pow, cube_rpow_one_third (Nat.cast_nonneg _), one_pow]
    using hratio.pow 3

/-- Arbitrarily large positive indices with a fixed factor above one obstruct
convergence of the normalized cubes to one. -/
theorem not_tendsto_cube_div_of_unbounded_lower_bound {F : ℕ → ℕ} {c : ℝ}
    (hc : 1 < c)
    (hlower : ∀ N₀ : ℕ, ∃ N : ℕ,
      N₀ ≤ N ∧ 0 < N ∧ c * (N : ℝ) ≤ (F N : ℝ) ^ 3) :
    ¬ Tendsto (fun N ↦ (F N : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1) := by
  intro hlim
  have hlt : ∀ᶠ N : ℕ in atTop, (F N : ℝ) ^ 3 / (N : ℝ) < c :=
    hlim.eventually_lt_const hc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlt
  obtain ⟨N, hN₀N, hNpos, hNlower⟩ := hlower N₀
  have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  exact (not_lt_of_ge hNlower) ((div_lt_iff₀ hNpos_real).mp (hN₀ N hN₀N))

/-- A fixed cubic lower bound above the proposed leading constant, attained at
arbitrarily large positive indices, rules out cube-root asymptotic equivalence. -/
theorem not_isEquivalent_cuberoot_of_unbounded_lower_bound {F : ℕ → ℕ} {c : ℝ}
    (hc : 1 < c)
    (hlower : ∀ N₀ : ℕ, ∃ N : ℕ,
      N₀ ≤ N ∧ 0 < N ∧ c * (N : ℝ) ≤ (F N : ℝ) ^ 3) :
    ¬ ((fun N ↦ (F N : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  intro hF
  exact not_tendsto_cube_div_of_unbounded_lower_bound hc hlower
    (tendsto_cube_div_of_isEquivalent_cuberoot hF)

/-- Sequence-construction criterion: indices tending to infinity and eventually
valid lower counts suffice. Neither sequence needs to be monotone, and no
positivity hypothesis on every index is required. -/
theorem not_isEquivalent_cuberoot_of_sequence {F N m : ℕ → ℕ} {c : ℝ}
    (hc : 1 < c) (hN : Tendsto N atTop atTop)
    (hm : ∀ᶠ k : ℕ in atTop, m k ≤ F (N k))
    (hlower : ∀ᶠ k : ℕ in atTop, c * (N k : ℝ) ≤ (m k : ℝ) ^ 3) :
    ¬ ((fun n ↦ (F n : ℝ)) ~[atTop]
      (fun n ↦ (n : ℝ) ^ ((1 : ℝ) / 3))) := by
  apply not_isEquivalent_cuberoot_of_unbounded_lower_bound hc
  intro N₀
  have hw : ∀ᶠ k : ℕ in atTop,
      N₀ ≤ N k ∧ 0 < N k ∧ c * (N k : ℝ) ≤ (F (N k) : ℝ) ^ 3 := by
    filter_upwards [hN.eventually (eventually_ge_atTop N₀),
      hN.eventually (eventually_gt_atTop 0), hm, hlower] with k hk₀ hkpos hkm hklower
    refine ⟨hk₀, hkpos, hklower.trans ?_⟩
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hkm) 3
  obtain ⟨k, hk⟩ := hw.exists
  exact ⟨N k, hk⟩

/-- Conversely, convergence of the normalized cubes implies cube-root equivalence. -/
theorem isEquivalent_cuberoot_of_tendsto_cube_div {F : ℕ → ℕ}
    (hF : Tendsto (fun N ↦ (F N : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1)) :
    (fun N ↦ (F N : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hroot_ne : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  apply (Asymptotics.isEquivalent_iff_tendsto_one hroot_ne).mpr
  change Tendsto (fun N : ℕ ↦ (F N : ℝ) / (N : ℝ)^((1 : ℝ) / 3)) atTop (𝓝 1)
  have heq (N : ℕ) : ((F N : ℝ) ^ 3 / (N : ℝ)) ^ ((1 : ℝ) / 3) =
      (F N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [cube_rpow_one_third (by positivity), div_pow,
      cube_rpow_one_third (Nat.cast_nonneg _)]
  simpa only [heq, Real.one_rpow] using
    hF.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))

theorem isEquivalent_cuberoot_iff_tendsto_cube_div {F : ℕ → ℕ} :
    ((fun N ↦ (F N : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    Tendsto (fun N ↦ (F N : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 1) :=
  ⟨tendsto_cube_div_of_isEquivalent_cuberoot,
    isEquivalent_cuberoot_of_tendsto_cube_div⟩

end AsymptoticCriterion

#print axioms AsymptoticCriterion.cube_rpow_one_third
#print axioms AsymptoticCriterion.tendsto_cube_div_of_isEquivalent_cuberoot
#print axioms AsymptoticCriterion.not_tendsto_cube_div_of_unbounded_lower_bound
#print axioms AsymptoticCriterion.not_isEquivalent_cuberoot_of_unbounded_lower_bound
#print axioms AsymptoticCriterion.not_isEquivalent_cuberoot_of_sequence
