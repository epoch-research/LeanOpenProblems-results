import FormalConjecturesUtil

/-! Exact analytic-growth criteria for natural-valued counting functions. -/

open Filter

namespace SubpowerCriterion

/-- A fixed positive exponent is exceeded infinitely often. -/
def HasPowerSpikes (r : ℕ → ℕ) : Prop :=
  ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < (r n : ℝ)}.Infinite

/-- A uniform bound of arbitrarily small positive power, with its own constant. -/
def HasSubpowerBound (r : ℕ → ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (r n : ℝ) ≤ C * (n : ℝ) ^ ε

theorem not_spikes_iff_eventually (r : ℕ → ℕ) :
    ¬ HasPowerSpikes r ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (r n : ℝ) ≤ (n : ℝ) ^ ε := by
  constructor
  · intro h ε hε
    have hfin : {n : ℕ | (n : ℝ) ^ ε < (r n : ℝ)}.Finite := by
      apply Set.not_infinite.mp
      intro hinf
      exact h ⟨ε, hε, hinf⟩
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hle
    have hmem : n ∈ {n : ℕ | (n : ℝ) ^ ε < (r n : ℝ)} := lt_of_not_ge hle
    have := hN hmem
    omega
  · intro h ⟨ε, hε, hinf⟩
    obtain ⟨N, hN⟩ := h ε hε
    obtain ⟨n, hn, hNn⟩ := hinf.exists_gt N
    exact (not_lt_of_ge (hN n (by omega))) hn

theorem not_spikes_iff_subpower (r : ℕ → ℕ) :
    ¬ HasPowerSpikes r ↔ HasSubpowerBound r := by
  rw [not_spikes_iff_eventually]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    let C : ℕ := (Finset.range N).sup r + 1
    refine ⟨C, by positivity, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 (le_of_lt hε)
    have hC : (1 : ℝ) ≤ C := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_succ _)
    by_cases hnN : N ≤ n
    · calc
        (r n : ℝ) ≤ (n : ℝ) ^ ε := hN n hnN
        _ ≤ (C : ℝ) * (n : ℝ) ^ ε := by nlinarith
    · have hr : r n ≤ C := by
        have : r n ≤ (Finset.range N).sup r := Finset.le_sup (Finset.mem_range.mpr (by omega))
        dsimp [C]
        omega
      have hr' : (r n : ℝ) ≤ C := by exact_mod_cast hr
      nlinarith
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h (ε / 2) (by positivity)
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop C)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc
      (r n : ℝ) ≤ C * (n : ℝ) ^ (ε / 2) := hbound n hn1
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right (hN n hnN) (Real.rpow_nonneg (by positivity) _)
      _ = (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hnpos]
        congr 1
        ring

/-- Negating universal positive-power growth amounts to one subpower degree. -/
theorem not_all_spikes_iff (r : ℕ → ℕ → ℕ) (k₀ : ℕ) :
    (¬ ∀ k : ℕ, k₀ ≤ k → HasPowerSpikes (r k)) ↔
      ∃ k : ℕ, k₀ ≤ k ∧ HasSubpowerBound (r k) := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨k, hk, hnot⟩ := h
    exact ⟨k, hk, (not_spikes_iff_subpower (r k)).mp hnot⟩
  · rintro ⟨k, hk, hbound⟩ hall
    exact (not_spikes_iff_subpower (r k)).mpr hbound (hall k hk)

end SubpowerCriterion
