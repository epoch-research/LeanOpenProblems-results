import Submission.Mahler322

/-!
# Hypothesis K and Erdős 322

For a fixed degree, the absence of a positive-power witness is equivalent to
Hardy–Littlewood's pointwise Hypothesis K. The negation of the universal
statement would therefore require Hypothesis K for some degree at least four.
This is a logical reduction, not a proof of Hypothesis K or of either
sorry-backed statement in `Submission.Spec`.
-/

open Filter

namespace HypothesisK322

/-- The fixed-degree positive-power-growth assertion. -/
def Witness (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    {n : ℕ | (n : ℝ) ^ c < (Erdos322.representationCount k n : ℝ)}.Infinite

/-- The constants and eventual threshold can depend on the fixed degree and epsilon. -/
def hypothesisK (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop,
      (Erdos322.representationCount k n : ℝ) ≤ C * (n : ℝ) ^ ε

/-- Finitely many failures are equivalent to an eventual bound. -/
theorem finite_threshold_iff_eventually_le (f : ℕ → ℝ) (c : ℝ) :
    {n : ℕ | (n : ℝ) ^ c < f n}.Finite ↔
      ∃ N : ℕ, ∀ n ≥ N, f n ≤ (n : ℝ) ^ c := by
  constructor
  · intro hf
    obtain ⟨N, hN⟩ := Set.finite_iff_bddAbove.mp hf
    refine ⟨N + 1, ?_⟩
    intro n hn
    apply le_of_not_gt
    intro h
    have hn' : n ≤ N := hN h
    omega
  · rintro ⟨N, hN⟩
    refine (Set.finite_lt_nat N).subset ?_
    intro n hn
    by_contra h
    have hle := hN n (Nat.le_of_not_gt h)
    exact (not_lt_of_ge hle) hn

/-- Any constant times a lower power is eventually bounded by a higher power. -/
theorem absorb_constant (C a b : ℝ) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  have hC : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ (b - a) :=
    ht.eventually (eventually_ge_atTop C)
  filter_upwards [hC, eventually_ge_atTop (1 : ℕ)] with n hCn hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    C * (n : ℝ) ^ a ≤ ((n : ℝ) ^ (b - a)) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hnpos.le _)
    _ = (n : ℝ) ^ b := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring

/-- Pointwise Hypothesis K is exactly the negation of the fixed-degree assertion. -/
theorem hypothesisK_iff_not_witness (k : ℕ) :
    hypothesisK k ↔ ¬ Witness k := by
  constructor
  · intro h ⟨c, hc, hinf⟩
    obtain ⟨C, _, hbound⟩ := h (c / 2) (by linarith)
    have hsmall := absorb_constant C (c / 2) c (by linarith)
    have hevent : ∀ᶠ n : ℕ in atTop,
        (Erdos322.representationCount k n : ℝ) ≤ (n : ℝ) ^ c := by
      filter_upwards [hbound, hsmall] with n hn hn'
      exact hn.trans hn'
    obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
    exact hinf ((finite_threshold_iff_eventually_le _ c).mpr ⟨N, hN⟩)
  · intro h ε hε
    have hf : {n : ℕ | (n : ℝ) ^ ε < (Erdos322.representationCount k n : ℝ)}.Finite := by
      by_contra hnot
      exact h ⟨ε, hε, hnot⟩
    obtain ⟨N, hN⟩ := (finite_threshold_iff_eventually_le _ ε).mp hf
    refine ⟨1, by norm_num, eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro n hn
    simpa using hN n hn

/-- Mahler's construction shows Hypothesis K fails for cubes. -/
theorem not_hypothesisK_three : ¬ hypothesisK 3 := by
  intro hk
  exact ((hypothesisK_iff_not_witness 3).mp hk) Mahler322.cubic_case_strong

/-- The exact logical gap: refuting universal fixed-power growth is equivalent
    to establishing Hypothesis K for at least one fixed degree at least four. -/
theorem universal_failure_iff_exists_hypothesisK :
    (¬ ∀ k : ℕ, 3 ≤ k → Witness k) ↔
      ∃ k : ℕ, 4 ≤ k ∧ hypothesisK k := by
  classical
  constructor
  · intro h
    by_contra hno
    apply h
    intro k hk
    by_cases h3 : k = 3
    · subst k
      exact Mahler322.cubic_case_strong
    · by_contra hbad
      have hk4 : 4 ≤ k := by omega
      exact hno ⟨k, hk4, (hypothesisK_iff_not_witness k).mpr hbad⟩
  · rintro ⟨k, hk, hK⟩ hall
    exact ((hypothesisK_iff_not_witness k).mp hK) (hall k (by omega))

end HypothesisK322
