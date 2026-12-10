import Submission.ThresholdRecursion26
import Submission.GoodPathThresholdCongr6
import Submission.PathCleaning2

/-! # Choosing finitely many good-path thresholds and retaining long paths

The one-stage bad-path estimate chooses a current path threshold after the
preceding ones.  This file makes those choices compatible and uses one common
host-degree threshold.  All graph estimates remain uniform in the host size.
-/

namespace Erdos571.GoodThresholds15

open SimpleGraph GoodPaths24 ThresholdRecursion26

variable {W : Type*}

open scoped Classical in
/-- A bad-path estimate above a specified maximum-degree scale. -/
def BadMassBound (H : SimpleGraph W) (ε : ℝ) (j : ℕ) (f : ℕ → ℕ)
    (D₀ : ℕ) : Prop :=
  ∀ (N D : ℕ) (G : SimpleGraph (Fin N)), D₀ ≤ D →
    (∀ v, G.degree v ≤ D) → H.Free G →
    ((badAdmissibleSequences G f j).card : ℝ) ≤ ε * N * (D : ℝ) ^ j

/-- The host-degree threshold may depend on the finite path-threshold history. -/
def EventualBadMass (H : SimpleGraph W) (ε : ℝ) (j : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ D₀ : ℕ, BadMassBound H ε j f D₀

/-- Only the threshold prefix through the current length affects bad paths. -/
theorem badAdmissibleSequences_eq_of_threshold_eq_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {f g : ℕ → ℕ} (j : ℕ) (hfg : ∀ i ≤ j, f i = g i) :
    badAdmissibleSequences G f j = badAdmissibleSequences G g j := by
  rw [badAdmissibleSequences, badAdmissibleSequences,
    admissibleSequences_eq_of_threshold_eq_lt G j (fun i hi => hfg i hi.le),
    goodSequences_eq_of_threshold_eq_le G j hfg]

theorem badMassBound_congr (H : SimpleGraph W) (ε : ℝ) (j D₀ : ℕ)
    {f g : ℕ → ℕ} (hfg : ∀ i ≤ j, f i = g i) :
    BadMassBound H ε j f D₀ ↔ BadMassBound H ε j g D₀ := by
  classical
  unfold BadMassBound
  simp only [badAdmissibleSequences_eq_of_threshold_eq_le _ j hfg]

theorem eventualBadMass_congr (H : SimpleGraph W) (ε : ℝ) (j : ℕ)
    {f g : ℕ → ℕ} (hfg : ∀ i ≤ j, f i = g i) :
    EventualBadMass H ε j f ↔ EventualBadMass H ε j g := by
  unfold EventualBadMass
  exact exists_congr fun D₀ => badMassBound_congr H ε j D₀ hfg

theorem BadMassBound.mono {H : SimpleGraph W} {ε : ℝ} {j : ℕ}
    {f : ℕ → ℕ} {D₀ D₁ : ℕ} (h : BadMassBound H ε j f D₀)
    (hD : D₀ ≤ D₁) : BadMassBound H ε j f D₁ := by
  intro N D G hD₁ hmax hfree
  exact h N D G (hD.trans hD₁) hmax hfree

/-- Choose a single nondecreasing threshold sequence and a uniform host-degree
cutoff from the estimates for each length. -/
theorem exists_uniform_thresholds (H : SimpleGraph W) (ε : ℝ) (L : ℕ)
    (hstep : ∀ j, 2 ≤ j → j ≤ L → ∀ f : ℕ → ℕ,
      Monotone f → f 0 = 1 → f 1 = 1 →
      ∃ M : ℕ, f (j - 1) ≤ M ∧
        EventualBadMass H ε j (extendThreshold f j M)) :
    ∃ f : ℕ → ℕ, ∃ D₀ : ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      (∀ i, 1 ≤ f i) ∧ ∀ j, 2 ≤ j → j ≤ L → BadMassBound H ε j f D₀ := by
  classical
  let P : ℕ → (ℕ → ℕ) → Prop := fun j f => j ≤ L → EventualBadMass H ε j f
  have hprefix : ∀ j f g, (∀ i, i ≤ j → f i = g i) → (P j f ↔ P j g) := by
    intro j f g hfg
    exact imp_congr_right fun _ => eventualBadMass_congr H ε j hfg
  have hstage : ∀ j, 2 ≤ j → ∀ f : ℕ → ℕ, Monotone f → f 0 = 1 → f 1 = 1 →
      (∀ i, 2 ≤ i → i < j → P i f) →
      ∃ M : ℕ, f (j - 1) ≤ M ∧ P j (extendThreshold f j M) := by
    intro j hj f hf hf0 hf1 _
    by_cases hjL : j ≤ L
    · obtain ⟨M, hM, hnew⟩ := hstep j hj hjL f hf hf0 hf1
      exact ⟨M, hM, fun _ => hnew⟩
    · exact ⟨f (j - 1), le_rfl, fun h => (hjL h).elim⟩
  obtain ⟨f, hf, hf0, hf1, hstages⟩ :=
    exists_monotone_thresholds_of_tail_extension P hprefix hstage L
  obtain ⟨D₀, hD₀⟩ := exists_common_nat_threshold (Finset.Icc 2 L)
    (fun j D => BadMassBound H ε j f D)
    (fun j n m hnm h => h.mono hnm) (by
      intro j hj
      obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
      exact hstages j hj2 hjL hjL)
  refine ⟨f, D₀, hf, hf0, hf1, ?_, ?_⟩
  · intro i
    simpa only [hf0] using hf (Nat.zero_le i)
  · intro j hj hjL
    exact hD₀ j (Finset.mem_Icc.mpr ⟨hj, hjL⟩)

/-- Updating only the current value is an equivalent one-stage interface. -/
theorem exists_uniform_thresholds_of_update (H : SimpleGraph W) (ε : ℝ) (L : ℕ)
    (hstep : ∀ j, 2 ≤ j → j ≤ L → ∀ f : ℕ → ℕ,
      Monotone f → f 0 = 1 → f 1 = 1 →
      ∃ M : ℕ, f (j - 1) ≤ M ∧
        EventualBadMass H ε j (Function.update f j M)) :
    ∃ f : ℕ → ℕ, ∃ D₀ : ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      (∀ i, 1 ≤ f i) ∧ ∀ j, 2 ≤ j → j ≤ L → BadMassBound H ε j f D₀ := by
  apply exists_uniform_thresholds H ε L
  intro j hj hjL f hf hf0 hf1
  obtain ⟨M, hM, hnew⟩ := hstep j hj hjL f hf hf0 hf1
  refine ⟨M, hM, ?_⟩
  exact (eventualBadMass_congr H ε j (fun i hi => extendThreshold_eq_update_on f j M hi)).mpr hnew

/-- A fixed error tolerance sufficient to retain at least half the greedy
lower bound for long simple paths in a `K`-almost-regular host. -/
noncomputable def cleaningError (K n : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ (2 * n))

theorem cleaningError_pos {K n : ℕ} (hK : 1 ≤ K) : 0 < cleaningError K n := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  unfold cleaningError
  positivity

theorem cleaningError_le_one {K n : ℕ} (hK : 1 ≤ K) : cleaningError K n ≤ 1 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have htwo : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hn : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hkp : (1 : ℝ) ≤ (K : ℝ) ^ (2 * n) := one_le_pow₀ hK'
  have hden : (1 : ℝ) ≤ 2 ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ (2 * n) := by
    calc
      (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ 2 ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ (2 * n) := by
        gcongr
  simpa only [cleaningError, div_one] using one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 1) hden

open scoped Classical in
/-- Uniform maximum-degree-scale bad-path bounds imply the desired long-path
lower bound at the minimum-degree scale. -/
theorem clean_card_lower_of_uniform_bad
    (H : SimpleGraph W) (K L n D₀ : ℕ) (hK : 1 ≤ K)
    (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1)
    (hbad : ∀ j, 2 ≤ j → j ≤ L → BadMassBound H (cleaningError K n) j f D₀)
    (N δ : ℕ) (G : SimpleGraph (Fin N))
    (hD₀ : D₀ ≤ δ) (hδ : 2 * (n + 1) ≤ δ)
    (hmin : ∀ v, δ ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K * δ)
    (hfree : H.Free G) :
    (N : ℝ) * (δ : ℝ) ^ n ≤
      (2 : ℝ) ^ (n + 1) * (locallyGoodSequences G f L n).card := by
  classical
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hD : D₀ ≤ K * δ := hD₀.trans (by nlinarith)
  have hclean := PathCounting.locallyGood_card_lower_of_bad_fraction G δ K
    (n := n) hK hδ hmin hmax f hf0 hf1 L
  simp only [Fintype.card_fin] at hclean
  convert hclean ?_ using 1
  · congr 4
    exact Subsingleton.elim _ _
  · intro j hj
    obtain ⟨hj2, hjL⟩ := mem_badLengths.mp hj
    have hjn : j.val ≤ n := by omega
    have hmass := hbad j.val hj2 hjL N (K * δ) G hD hmax hfree
    have heq : instDecidableEqFin N = Classical.decEq (Fin N) := Subsingleton.elim _ _
    rw [heq] at hmass
    have hKpow : (K : ℝ) ^ j.val ≤ (K : ℝ) ^ n :=
      pow_le_pow_right₀ hK' hjn
    calc
      _ ≤
          cleaningError K n * N * ((K * δ : ℕ) : ℝ) ^ j.val := hmass
      _ = ((N : ℝ) * (δ : ℝ) ^ j.val * (K : ℝ) ^ j.val) /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ (2 * n)) := by
        rw [cleaningError, Nat.cast_mul, mul_pow]
        ring
      _ ≤ ((N : ℝ) * (δ : ℝ) ^ j.val * (K : ℝ) ^ n) /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ (2 * n)) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hKpow (by positivity)) (by positivity)
      _ = (N : ℝ) * (δ : ℝ) ^ j.val /
          ((2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ 2 * (K : ℝ) ^ n) := by
        rw [show 2 * n = n + n by omega, pow_add]
        field_simp
        rw [pow_add, pow_two]

open scoped Classical in
/-- Final threshold choice and long-path lower bound, uniform over all finite
hosts. The only graph-theoretic input is the one-stage bad-path estimate. -/
theorem exists_clean_thresholds (H : SimpleGraph W) (K L n : ℕ) (hK : 1 ≤ K)
    (hstep : ∀ j, 2 ≤ j → j ≤ L → ∀ f : ℕ → ℕ,
      Monotone f → f 0 = 1 → f 1 = 1 →
      ∃ M : ℕ, f (j - 1) ≤ M ∧
        EventualBadMass H (cleaningError K n) j (extendThreshold f j M)) :
    ∃ f : ℕ → ℕ, ∃ δ₀ : ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      (∀ i, 1 ≤ f i) ∧ 1 ≤ δ₀ ∧
      ∀ (N δ : ℕ) (G : SimpleGraph (Fin N)), δ₀ ≤ δ →
        (∀ v, δ ≤ G.degree v) → (∀ v, G.degree v ≤ K * δ) → H.Free G →
        (N : ℝ) * (δ : ℝ) ^ n ≤
          (2 : ℝ) ^ (n + 1) * (locallyGoodSequences G f L n).card := by
  classical
  obtain ⟨f, D₀, hf, hf0, hf1, hfpos, hbad⟩ :=
    exists_uniform_thresholds H (cleaningError K n) L hstep
  refine ⟨f, max D₀ (2 * (n + 1)), hf, hf0, hf1, hfpos, by omega, ?_⟩
  intro N δ G hδ hmin hmax hfree
  exact clean_card_lower_of_uniform_bad H K L n D₀ hK f (by omega) (by omega)
    hbad N δ G (le_trans (le_max_left _ _) hδ)
    (le_trans (le_max_right _ _) hδ) hmin hmax hfree

end Erdos571.GoodThresholds15
