import Submission.Proof.EdgeDiscrete

/-! # Geometry of the strict oversieved exits

`v = 2` is an interior child. For `1 ≤ v < 2` the prime lies in
`(T^(1/3), T^(1/2)]` and, at the **child** length `t = T/p`,
`sqrt t < p ≤ t`. The strict inequality is important: a prime equal to
`sqrt t` would not be in the strict child sieve `Nat.primesBelow p`.
-/

namespace Erdos970.Research.Brun.Edge
open Finset Real
noncomputable section

/-- The children not in `interiorChildren`, on precisely the same prime pool. -/
def exitChildren (T V s : ℝ) : Finset ℕ :=
  (edgeChildren T V s).filter (fun p => childParam T p < 2)

theorem mem_exitChildren {T V s : ℝ} {p : ℕ} : p ∈ exitChildren T V s ↔
    p ∈ edgeChildren T V s ∧ childParam T p < 2 := mem_filter

theorem one_le_childParam_of_mem_edgeChildren {T V s : ℝ} {p : ℕ}
    (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V) (hp : p ∈ edgeChildren T V s) :
    1 ≤ childParam T p := by
  have hl := ((mem_edgeChildren_param_iff hT hs hsV).mp hp).2.1
  linarith only [hs, hl]

/-- Even at `s = 3` there are no exits: equality `v = 2` does not qualify. -/
theorem exitChildren_eq_empty_of_three_le {T V s : ℝ} (hT : 1 < T) (hs : 3 ≤ s) (hsV : s ≤ V) :
    exitChildren T V s = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro p hp hv
  have hl := ((mem_edgeChildren_param_iff hT (by linarith only [hs]) hsV).mp hp).2.1
  linarith only [hs, hl, hv]

/-- The odd benchmark needs `p ≤ t`, including `p = t` when `v = 1`. -/
theorem prime_le_child_length {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 1 ≤ childParam T p) : (p : ℝ) ≤ T / p := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hP := log_pos (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p : ℝ))
  apply (log_le_log_iff hp₀ (div_pos (zero_lt_one.trans hT) hp₀)).mp
  rw [log_child_length hT hp]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hP.le

/-- At an exit, a prime equal to the square root cannot be the cut prime. -/
theorem sqrt_child_length_lt_prime {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : childParam T p < 2) : sqrt (T / (p : ℝ)) < p := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ht₀ := div_pos (zero_lt_one.trans hT) hp₀
  have hP := log_pos (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p : ℝ))
  apply (log_lt_log_iff (sqrt_pos.mpr ht₀) hp₀).mp
  rw [log_sqrt ht₀.le, log_child_length hT hp]
  linarith only [mul_lt_mul_of_pos_right hv hP]

/-- The *inclusive* prefix required by `Sharp.sharp_row_cap` fits in the
*strict* prime pool, with no exceptional endpoint atom. -/
theorem primesLE_floor_sqrt_subset_primesBelow {t : ℝ} {p : ℕ} (hsq : sqrt t < p) :
    Nat.primesLE ⌊sqrt t⌋₊ ⊆ Nat.primesBelow p := by
  intro q hq
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hq
  exact Nat.mem_primesBelow.mpr ⟨hle.trans_lt ((Nat.floor_lt (sqrt_nonneg _)).mpr hsq), hprime⟩

theorem subset_exitChildren_iff {R : Finset ℕ} {T V s : ℝ} :
    R ⊆ exitChildren T V s ↔ R ⊆ edgeChildren T V s ∧ ∀ p ∈ R, childParam T p < 2 :=
  ⟨fun h => ⟨fun _ hp => (mem_exitChildren.mp (h hp)).1,
             fun _ hp => (mem_exitChildren.mp (h hp)).2⟩,
   fun ⟨h, hv⟩ p hp => mem_exitChildren.mpr ⟨h hp, hv p hp⟩⟩

/-- Consequently `12*h ≤ log T` implies `6*h ≤ log (T/p)` on every exit. -/
theorem half_log_le_log_child_length {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 1 ≤ childParam T p) : log T / 2 ≤ log (T/p) := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h := log_le_log hp₀ (prime_le_child_length hT hp hv)
  rw [log_div (zero_lt_one.trans hT).ne' hp₀.ne'] at h ⊢
  linarith only [h]

/-- Bound both exact child/parent ratios at once for `v ≥ 1`. -/
theorem exit_unit_ratios_le {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime)
    (hv : 1 ≤ childParam T p) :
    secondaryUnit (T/p) / secondaryUnit T ≤ 4 / (p : ℝ) ∧
    primaryUnit (T/p) / primaryUnit T ≤ 4 / (p : ℝ) := by
  have hv₀ := zero_lt_one.trans_le hv
  have hrec : 1 / childParam T p ≤ 1 := by
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hv
  have hF : secondaryUnit (T/p) / secondaryUnit T ≤ 4 / (p : ℝ) := by
    rw [secondaryUnit_child_ratio hT hp hv₀]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc (1 + 1 / childParam T p)^2 ≤ (2 : ℝ)^2 :=
           pow_le_pow_left₀ (by positivity) (by linarith only [hrec]) _
         _ = 4 := by norm_num
  exact ⟨hF, (primaryUnit_ratio_lt_secondary hT hp hv₀).le.trans hF⟩

/-- All exits lie in the *fixed parameter band* `(T^(1/3), sqrt T]`.
The lower endpoint is excluded even if it is prime. -/
theorem exitChildren_subset_band {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V) :
    exitChildren T V s ⊆ edgeChildren T 3 2 := by
  intro p hp
  obtain ⟨he, hv⟩ := mem_exitChildren.mp hp
  have hv₁ := one_le_childParam_of_mem_edgeChildren hT hs hsV he
  exact (mem_edgeChildren_param_iff hT le_rfl (by norm_num : (2 : ℝ) ≤ 3)).mpr
    ⟨(mem_edgeChildren.mp he).1, by linarith only [hv₁], by linarith only [hv]⟩

/-- Uniform harmonic mass allowance on the exit band. -/
def exitHarmonicConst : ℝ := log (3/2) + primeReciprocalConst

theorem exitHarmonicConst_pos : 0 < exitHarmonicConst :=
  add_pos (log_pos (by norm_num)) primeReciprocalConst_pos

/-- The real-cut prime estimate on `(T^(1/3), sqrt T]` controls any subset
of exits. No hypothesis on the possibly much smaller `T^(1/V)` is needed. -/
theorem exit_harmonic_le {T V s : ℝ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hL : 3 ≤ log T) {R : Finset ℕ} (hR : R ⊆ exitChildren T V s) :
    (∑ p ∈ R, (p : ℝ)⁻¹) ≤ exitHarmonicConst := by
  have hT₀ := zero_lt_one.trans hT
  have hx : 2 ≤ T^(1/3 : ℝ) := by
    apply (log_le_log_iff (by norm_num) (rpow_pos_of_pos hT₀ _)).mp
    rw [log_rpow hT₀]
    linarith only [hL, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu : (1 : ℝ) + 1 = 2 := by norm_num
  have hv : (2 : ℝ) + 1 = 3 := by norm_num
  have hband := (abs_le.mp (prime_reciprocal_rpow_interval_bound hT
    (by norm_num : (-1 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) (by rwa [hv]))).2
  rw [hu, hv] at hband
  have herr : primeReciprocalConst * 3 / log T ≤ primeReciprocalConst :=
    (div_le_iff₀ (log_pos hT)).mpr (mul_le_mul_of_nonneg_left hL primeReciprocalConst_pos.le)
  calc _ ≤ ∑ p ∈ edgeChildren T 3 2, (p : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
             (hR.trans (exitChildren_subset_band hT hs hsV)) (fun p _ _ => by positivity)
       _ ≤ exitHarmonicConst := by unfold edgeChildren exitHarmonicConst; linarith only [hband, herr]

end
end Erdos970.Research.Brun.Edge
