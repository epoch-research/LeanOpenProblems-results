import FormalConjecturesUtil

/-! Asymptotic growth criteria used to express distinct distance counts. -/

open Filter
open scoped Topology

namespace Erdos1083

/-- Interpreting the expression `n^(a-o(1))` through the exponent logarithm. -/
theorem exists_rpow_iff_tendsto_logb (f : ℕ → ℝ) (a : ℝ) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    (∀ᶠ n : ℕ in atTop, 0 < f n) ∧
      Tendsto (fun n : ℕ => Real.logb (n : ℝ) (f n)) atTop (𝓝 a) := by
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn using by exact_mod_cast hn
  constructor
  · rintro ⟨o, ho, heq⟩
    have ho' : Tendsto o atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).1 ho
    constructor
    · filter_upwards [hlarge, heq] with n hn hf
      exact hf ▸ Real.rpow_pos_of_pos (lt_trans zero_lt_one hn) _
    · have huv : Tendsto (fun n : ℕ => a - o n) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x := a) |>.sub ho')
      refine huv.congr' ?_
      filter_upwards [hlarge, heq] with n hn hf
      simp only [hf, Real.logb_rpow (lt_trans zero_lt_one hn) hn.ne']
  · rintro ⟨hpos, hlim⟩
    refine ⟨fun n => a - Real.logb n (f n), (Asymptotics.isLittleO_one_iff ℝ).2 ?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := a) |>.sub hlim)
    · filter_upwards [hlarge, hpos] with n hn hf
      simp only [sub_sub_cancel, Real.rpow_logb (lt_trans zero_lt_one hn) hn.ne' hf]

/-- A vanishing change in an exponent is equivalent to all fixed-slack power bounds. -/
theorem exists_rpow_iff_sandwich (f : ℕ → ℝ) (a : ℝ) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (a - ε) ≤ f n ∧ f n ≤ (n : ℝ) ^ (a + ε) := by
  rw [exists_rpow_iff_tendsto_logb]
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn using by exact_mod_cast hn
  constructor
  · rintro ⟨hpos, ht⟩ ε hε
    obtain ⟨h₁, h₂⟩ := tendsto_order.mp ht
    filter_upwards [hlarge, hpos, h₁ (a - ε) (by linarith), h₂ (a + ε) (by linarith)]
      with n hn hf hlo hhi
    exact ⟨(Real.le_logb_iff_rpow_le hn hf).mp hlo.le,
      (Real.logb_le_iff_le_rpow hn hf).mp hhi.le⟩
  · intro h
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < f n := by
      filter_upwards [hlarge, h 1 zero_lt_one] with n hn h'
      exact (Real.rpow_pos_of_pos (lt_trans zero_lt_one hn) _).trans_le h'.1
    refine ⟨hpos, tendsto_order.mpr ⟨?_, ?_⟩⟩
    · intro b hb
      filter_upwards [hlarge, hpos, h ((a - b) / 2) (by linarith)] with n hn hf h'
      have H := (Real.le_logb_iff_rpow_le hn hf).mpr h'.1
      linarith
    · intro b hb
      filter_upwards [hlarge, hpos, h ((b - a) / 2) (by linarith)] with n hn hf h'
      have H := (Real.logb_le_iff_le_rpow hn hf).mpr h'.2
      linarith

/-- With the power upper bound up to a constant, it suffices to prove all lower bounds. -/
theorem exists_rpow_iff_lower {f : ℕ → ℝ} {a C : ℝ}
    (hupper : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ a) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - ε) ≤ f n := by
  rw [exists_rpow_iff_sandwich]
  constructor
  · exact fun h ε hε => (h ε hε).mono fun _ hn => hn.1
  · intro h ε hε
    have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [h ε hε, hupper, hg.eventually_ge_atTop C, eventually_gt_atTop (0 : ℕ)]
      with n hl hu hc hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨hl, hu.trans ?_⟩
    rw [Real.rpow_add hn', mul_comm C]
    gcongr

/-- A lower bound on the minimum is equivalent to a bound for all sets. -/
theorem lower_minimalDistinctDistances_iff {X : Type*} [MetricSpace X] [Infinite X]
    (b : ℝ) (n : ℕ) :
    b ≤ (minimalDistinctDistances X n : ℝ) ↔
      ∀ P : Finset X, P.card = n → b ≤ (distinctDistances P : ℝ) := by
  let S : Set ℕ := {m | ∃ P : Finset X, P.card = n ∧ distinctDistances P = m}
  have hS : S.Nonempty := by
    obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq X n
    exact ⟨distinctDistances P, P, hP, rfl⟩
  change b ≤ (sInf S : ℕ) ↔ _
  constructor
  · intro h P hP
    have hm : distinctDistances P ∈ S := ⟨P, hP, rfl⟩
    exact h.trans (Nat.cast_le.mpr (Nat.sInf_le hm))
  · intro h
    obtain ⟨P, hP, he⟩ := Nat.sInf_mem hS
    simpa only [← he] using h P hP

/-- Once a lattice-type upper bound is available, only the lower bound for all
`n`-point configurations is needed for `n^(a-o(1))`. -/
theorem minimalDistinctDistances_rpow_iff {X : Type*} [MetricSpace X] [Infinite X] {a C : ℝ}
    (hupper : ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances X n : ℝ) ≤ C * (n : ℝ) ^ a) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances X n : ℝ) = (n : ℝ) ^ (a - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ P : Finset X, P.card = n → (n : ℝ) ^ (a - ε) ≤ (distinctDistances P : ℝ) := by
  rw [exists_rpow_iff_lower (f := fun n => (minimalDistinctDistances X n : ℝ)) hupper]
  simp only [lower_minimalDistinctDistances_iff]

end Erdos1083
