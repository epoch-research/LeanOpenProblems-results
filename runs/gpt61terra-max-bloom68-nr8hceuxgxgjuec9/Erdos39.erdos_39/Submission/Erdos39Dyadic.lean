import Submission.Erdos39Compactness
import Submission.AgentAK_LimDensity

/-!
A dyadic finite-horizon criterion for Erdős problem 39. This is an exact
reduction, not a proof that the required envelope exists.
-/

open Filter Asymptotics
noncomputable section
namespace Erdos39Dyadic

/-- A shift by one dyadic scale is absorbed by any positive exponent loss. -/
lemma dyadic_shift_power (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      (((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / 2 - ε)) ≤
        (((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - ε / 2)) := by
  have ht : Tendsto (fun j : ℕ => (ε / 2) * (j : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (1 : ℝ)] with j hj
  have hexp : ((j : ℝ) + 1) * (1 / 2 - ε) ≤ (j : ℝ) * (1 / 2 - ε / 2) := by
    nlinarith
  have hcomp := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hexp
  have hpow (k : ℕ) (s : ℝ) : ((2 ^ k : ℕ) : ℝ) ^ s =
      (2 : ℝ) ^ ((k : ℝ) * s) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_mul (by norm_num)]
    rw [Real.rpow_natCast]
  simpa only [hpow, Nat.cast_add, Nat.cast_one] using hcomp

/-- Any strict exponent gain absorbs the one-step dyadic shift. -/
lemma dyadic_shift_of_lt (s t : ℝ) (hst : s < t) :
    ∀ᶠ j : ℕ in atTop,
      (((2 ^ (j + 1) : ℕ) : ℝ) ^ s) ≤ (((2 ^ j : ℕ) : ℝ) ^ t) := by
  have ht : Tendsto (fun j : ℕ => (t - s) * (j : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hst) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop s] with j hj
  have hexp : ((j : ℝ) + 1) * s ≤ (j : ℝ) * t := by nlinarith
  have hcomp := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hexp
  have hpow (k : ℕ) (r : ℝ) : ((2 ^ k : ℕ) : ℝ) ^ r =
      (2 : ℝ) ^ ((k : ℝ) * r) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_mul (by norm_num)]
    rw [Real.rpow_natCast]
  simpa only [hpow, Nat.cast_add, Nat.cast_one] using hcomp

/-- The dyadic index tends to infinity. -/
lemma log_two_tendsto : Tendsto (fun N : ℕ => Nat.log 2 N) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨2 ^ k, ?_⟩
  intro N hN
  have hh := Nat.log_mono_right (b := 2) hN
  simpa only [Nat.log_pow (by decide : 1 < 2)] using hh

/-- Extend a dyadic lower envelope constantly between consecutive scales. -/
def allEnvelope (b : ℕ → ℕ) (N : ℕ) : ℕ :=
  if N = 0 then 0 else b (Nat.log 2 N)

/-- Bounds at the next dyadic endpoint interpolate at every integer scale. -/
lemma dyadic_near_half_to_all (b : ℕ → ℕ)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      (((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / 2 - ε)) ≤ (b j : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / 2 - ε) ≤ (allEnvelope b N : ℝ) := by
  intro ε hε
  let δ : ℝ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδq : δ ≤ (1 : ℝ) / 4 := min_le_right _ _
  filter_upwards [log_two_tendsto.eventually (hb δ hδ), eventually_ge_atTop (1 : ℕ)]
    with N hNdy hN
  have hN0 : N ≠ 0 := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNle : (N : ℝ) ≤ ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  calc
    (N : ℝ) ^ (1 / 2 - ε) ≤ (N : ℝ) ^ (1 / 2 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    _ ≤ (((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) ^ (1 / 2 - δ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) hNle (by linarith)
    _ ≤ (b (Nat.log 2 N) : ℝ) := hNdy
    _ = (allEnvelope b N : ℝ) := by simp [allEnvelope, hN0]

/-- Each finite dyadic witness controls every intervening prefix, with the
same piecewise constant envelope. -/
lemma dyadic_finite_to_all (b : ℕ → ℕ)
    (hfin : ∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 (2 ^ H) ∧
      IsSidon (F : Set ℕ) ∧ ∀ j ≤ H, b j ≤ Erdos39Compact.windowCount F (2 ^ j)) :
    ∀ H, ∃ F : Finset ℕ, IsSidon (F : Set ℕ) ∧
      ∀ N ≤ H, allEnvelope b N ≤ Erdos39Compact.windowCount F N := by
  intro H
  obtain ⟨F, _, hSid, hbound⟩ := hfin H
  refine ⟨F, hSid, ?_⟩
  intro N hNH
  by_cases hN0 : N = 0
  · simp [allEnvelope, hN0]
  · have hj : Nat.log 2 N ≤ H := (Nat.log_le_self 2 N).trans hNH
    have hp : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN0
    have hi : Finset.Icc 1 (2 ^ Nat.log 2 N) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc (by rfl) hp
    have hcard : Erdos39Compact.windowCount F (2 ^ Nat.log 2 N) ≤
        Erdos39Compact.windowCount F N :=
      Finset.card_le_card (Finset.inter_subset_inter_right hi)
    simpa [allEnvelope, hN0] using (hbound _ hj).trans hcard

/-- A uniformly near-half, finite dyadic envelope suffices for the exact
all-scale conjecture. -/
theorem dyadic_finite_suffices (b : ℕ → ℕ)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      (((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / 2 - ε)) ≤ (b j : ℝ))
    (hfin : ∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 (2 ^ H) ∧
      IsSidon (F : Set ℕ) ∧ ∀ j ≤ H, b j ≤ Erdos39Compact.windowCount F (2 ^ j)) :
    ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε →
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) := by
  apply Erdos39Compact.target_iff_finite_envelope.mpr
  refine ⟨allEnvelope b, dyadic_near_half_to_all b hb, ?_⟩
  apply (Erdos39Compact.finite_envelope_iff _).mpr
  exact Erdos39Compact.sidon_compactness _ (dyadic_finite_to_all b hfin)

/-- The full conjecture is equivalent to one fixed near-half dyadic
lower envelope which admits a Sidon realization at every finite horizon. -/
theorem target_iff_dyadic_finite :
    (∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε →
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ))) ↔
    (∃ b : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
        (((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / 2 - ε)) ≤ (b j : ℝ)) ∧
      ∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 (2 ^ H) ∧
        IsSidon (F : Set ℕ) ∧ ∀ j ≤ H, b j ≤ Erdos39Compact.windowCount F (2 ^ j)) := by
  constructor
  · rintro ⟨A, _, hSid, hall⟩
    let b : ℕ → ℕ := fun j => (Set.Icc 1 (2 ^ j) ∩ A).ncard
    refine ⟨b, ?_, ?_⟩
    · intro ε hε
      have ht : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
      have hh := (Erdos39AgentA.all_eps_iff_eventual_constant_one A).1 hall
        (ε / 2) (by positivity)
      filter_upwards [ht.eventually hh, dyadic_shift_power ε hε] with j hj hshift
      simpa only [b, Erdos39AgentA.counting] using hshift.trans hj
    · intro H
      have hfin := (Erdos39Compact.finite_envelope_iff
        (fun N => (Set.Icc 1 N ∩ A).ncard)).mpr ⟨A, hSid, fun _ => le_rfl⟩
      obtain ⟨F, hF, hFsid, hbound⟩ := hfin (2 ^ H)
      refine ⟨F, hF, hFsid, ?_⟩
      intro j hj
      exact hbound (2 ^ j) (Nat.pow_le_pow_right (by decide) hj)
  · rintro ⟨b, hb, hfin⟩
    exact dyadic_finite_suffices b hb hfin

/-- The exact negation asks for a finite dyadic obstruction to every
near-half envelope; the obstruction horizon may depend on the envelope. -/
theorem not_target_iff_dyadic_obstruction :
    (¬ ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε →
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ))) ↔
    (∀ b : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
        (((2 ^ (j + 1) : ℕ) : ℝ) ^ (1 / 2 - ε)) ≤ (b j : ℝ)) →
      ∃ H, ∀ F : Finset ℕ, F ⊆ Finset.Icc 1 (2 ^ H) →
        IsSidon (F : Set ℕ) → ∃ j ≤ H, Erdos39Compact.windowCount F (2 ^ j) < b j) := by
  rw [target_iff_dyadic_finite]
  push Not
  rfl

/-- The previously proved construction yields a single feasible dyadic
finite-horizon envelope for every exponent strictly below `sqrt 2 - 1`.
It does not meet the near-half hypothesis above. -/
theorem exists_subcritical_dyadic_envelope :
    ∃ b : ℕ → ℕ,
      (∀ s : ℝ, s < Real.sqrt 2 - 1 → ∀ᶠ j : ℕ in atTop,
        (((2 ^ (j + 1) : ℕ) : ℝ) ^ s) ≤ (b j : ℝ)) ∧
      ∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 (2 ^ H) ∧
        IsSidon (F : Set ℕ) ∧ ∀ j ≤ H, b j ≤ Erdos39Compact.windowCount F (2 ^ j) := by
  obtain ⟨A, _, hSid, hall⟩ := AgentAKLim.exists_sidon_eventually_below_critical
  let b : ℕ → ℕ := fun j => (Set.Icc 1 (2 ^ j) ∩ A).ncard
  refine ⟨b, ?_, ?_⟩
  · intro s hs
    let t : ℝ := (s + (Real.sqrt 2 - 1)) / 2
    have hst : s < t := by dsimp [t]; linarith
    have ht : t < Real.sqrt 2 - 1 := by dsimp [t]; linarith
    obtain ⟨N₀, hN₀⟩ := hall t ht
    have hpow : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
    filter_upwards [hpow.eventually (eventually_ge_atTop N₀), dyadic_shift_of_lt s t hst]
      with j hj hshift
    exact hshift.trans (hN₀ (2 ^ j) hj)
  · intro H
    have hfin := (Erdos39Compact.finite_envelope_iff
      (fun N => (Set.Icc 1 N ∩ A).ncard)).mpr ⟨A, hSid, fun _ => le_rfl⟩
    obtain ⟨F, hF, hFsid, hbound⟩ := hfin (2 ^ H)
    refine ⟨F, hF, hFsid, ?_⟩
    intro j hj
    exact hbound (2 ^ j) (Nat.pow_le_pow_right (by decide) hj)

end Erdos39Dyadic
