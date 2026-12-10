import FormalConjecturesUtil

/-! # Finite-history recursion for good-path thresholds

The threshold at stage `j` may be chosen arbitrarily large after all earlier
thresholds have been fixed. Prefix-local conclusions at earlier stages are then
preserved. No universal fixed-power growth rate is required.
-/

namespace Erdos571.ThresholdRecursion26

/-- Preserve the strict prefix before `j` and make the remaining tail constant. -/
def extendThreshold (f : ℕ → ℕ) (j M : ℕ) : ℕ → ℕ :=
  fun i => if i < j then f i else M

/-- Constant-tail extension is globally monotone when it dominates the old last value. -/
theorem monotone_extendThreshold {f : ℕ → ℕ} (hf : Monotone f) (j M : ℕ)
    (hM : f (j - 1) ≤ M) : Monotone (extendThreshold f j M) := by
  intro a b hab
  by_cases hb : b < j
  · have ha : a < j := lt_of_le_of_lt hab hb
    simpa only [extendThreshold, if_pos ha, if_pos hb] using hf hab
  · by_cases ha : a < j
    · have hal : a ≤ j - 1 := by omega
      simpa only [extendThreshold, if_pos ha, if_neg hb] using (hf hal).trans hM
    · simp only [extendThreshold, if_neg ha, if_neg hb, le_refl]

/-- Updating the current threshold and replacing the whole tail agree through the current level. -/
theorem extendThreshold_eq_update_on (f : ℕ → ℕ) (j M : ℕ) {i : ℕ} (hi : i ≤ j) :
    extendThreshold f j M i = Function.update f j M i := by
  by_cases heq : i = j
  · subst i
    simp [extendThreshold]
  · have hij : i < j := lt_of_le_of_ne hi heq
    simp [extendThreshold, hij, Function.update, heq]


/-- Choose nondecreasing thresholds through any prescribed finite level.

`P j f` is allowed to depend on `f 0, ..., f j`, but not on later values.
The stage hypothesis may use all previous stage conclusions. -/
theorem exists_monotone_thresholds
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hprefix : ∀ j f g, (∀ i, i ≤ j → f i = g i) → (P j f ↔ P j g))
    (hstep : ∀ j, 2 ≤ j → ∀ f : ℕ → ℕ, Monotone f → f 0 = 1 → f 1 = 1 →
      (∀ i, 2 ≤ i → i < j → P i f) →
      ∃ M : ℕ, f (j - 1) ≤ M ∧ P j (Function.update f j M))
    (L : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      ∀ j, 2 ≤ j → j ≤ L → P j f := by
  induction L with
  | zero =>
    refine ⟨fun _ => 1, fun _ _ _ => le_rfl, rfl, rfl, ?_⟩
    intro j hj hj0
    omega
  | succ L ih =>
    obtain ⟨f, hf, hf0, hf1, hprev⟩ := ih
    by_cases hsmall : L + 1 < 2
    · refine ⟨f, hf, hf0, hf1, ?_⟩
      intro j hj hjL
      omega
    have hstage : 2 ≤ L + 1 := by omega
    obtain ⟨M, hM, hnew⟩ := hstep (L + 1) hstage f hf hf0 hf1 (by
      intro i hi hij
      exact hprev i hi (by omega))
    have hML : f L ≤ M := by simpa only [Nat.add_sub_cancel] using hM
    let g : ℕ → ℕ := fun i => if i ≤ L then f i else M
    have hg : Monotone g := by
      intro i j hij
      by_cases hj : j ≤ L
      · have hi : i ≤ L := hij.trans hj
        simpa only [g, if_pos hi, if_pos hj] using hf hij
      · by_cases hi : i ≤ L
        · calc
            g i = f i := by simp only [g, if_pos hi]
            _ ≤ f L := hf hi
            _ ≤ M := hML
            _ = g j := by simp only [g, if_neg hj]
        · simp only [g, if_neg hi, if_neg hj, le_refl]
    have hg0 : g 0 = 1 := by simp [g, hf0]
    have hg1 : g 1 = 1 := by
      have hL : 1 ≤ L := by omega
      simp only [g, if_pos hL, hf1]
    have hnewg : P (L + 1) g := by
      apply (hprefix (L + 1) (Function.update f (L + 1) M) g ?_).mp hnew
      intro i hi
      by_cases heq : i = L + 1
      · subst i
        simp [g]
      · have hil : i ≤ L := by omega
        simp [Function.update, heq, g, hil]
    refine ⟨g, hg, hg0, hg1, ?_⟩
    intro j hj hjL
    by_cases hjold : j ≤ L
    · apply (hprefix j f g ?_).mp (hprev j hj hjold)
      intro i hij
      simp only [g, if_pos (hij.trans hjold)]
    · have heq : j = L + 1 := by omega
      simpa only [heq] using hnewg

/-- Variant whose one-stage conclusion is evaluated on a globally monotone tail extension.
This is convenient when the local graph lemma asks for globally monotone thresholds. -/
theorem exists_monotone_thresholds_of_tail_extension
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hprefix : ∀ j f g, (∀ i, i ≤ j → f i = g i) → (P j f ↔ P j g))
    (hstep : ∀ j, 2 ≤ j → ∀ f : ℕ → ℕ, Monotone f → f 0 = 1 → f 1 = 1 →
      (∀ i, 2 ≤ i → i < j → P i f) →
      ∃ M : ℕ, f (j - 1) ≤ M ∧ P j (extendThreshold f j M))
    (L : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      ∀ j, 2 ≤ j → j ≤ L → P j f := by
  apply exists_monotone_thresholds P hprefix ?_ L
  intro j hj f hf hf0 hf1 hprev
  obtain ⟨M, hM, hP⟩ := hstep j hj f hf hf0 hf1 hprev
  refine ⟨M, hM, ?_⟩
  apply (hprefix j (extendThreshold f j M) (Function.update f j M) ?_).mp hP
  intro i hi
  exact extendThreshold_eq_update_on f j M hi

/-- The chosen sequence can simultaneously be required to be everywhere positive. -/
theorem exists_positive_monotone_thresholds
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hprefix : ∀ j f g, (∀ i, i ≤ j → f i = g i) → (P j f ↔ P j g))
    (hstep : ∀ j, 2 ≤ j → ∀ f : ℕ → ℕ, Monotone f → f 0 = 1 → f 1 = 1 →
      (∀ i, 2 ≤ i → i < j → P i f) →
      ∃ M : ℕ, f (j - 1) ≤ M ∧ P j (Function.update f j M))
    (L : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      (∀ i, 1 ≤ f i) ∧ ∀ j, 2 ≤ j → j ≤ L → P j f := by
  obtain ⟨f, hf, hf0, hf1, hP⟩ := exists_monotone_thresholds P hprefix hstep L
  refine ⟨f, hf, hf0, hf1, ?_, hP⟩
  intro i
  simpa only [hf0] using hf (Nat.zero_le i)

/-- Dominate an arbitrary bound that depends only on the preceding thresholds. -/
theorem exists_monotone_dominating_prefix_bound
    (B : ℕ → (ℕ → ℕ) → ℕ)
    (hprefix : ∀ j f g, (∀ i, i < j → f i = g i) → B j f = B j g)
    (L : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      ∀ j, 2 ≤ j → j ≤ L → B j f ≤ f j := by
  apply exists_monotone_thresholds (fun j f => B j f ≤ f j) ?_ ?_ L
  · intro j f g hfg
    rw [hprefix j f g (fun i hi => hfg i hi.le), hfg j le_rfl]
  · intro j hj f hf hf0 hf1 hprev
    let M : ℕ := max (f (j - 1)) (B j f)
    refine ⟨M, le_max_left _ _, ?_⟩
    have hB : B j (Function.update f j M) = B j f := by
      apply hprefix
      intro i hi
      simp [Function.update, ne_of_lt hi]
    rw [hB, Function.update_self]
    exact le_max_right _ _

/-- A finite collection of monotone threshold conclusions admits one common threshold. -/
theorem exists_common_nat_threshold {ι : Type*} (s : Finset ι)
    (R : ι → ℕ → Prop)
    (hmono : ∀ i n m, n ≤ m → R i n → R i m)
    (hex : ∀ i ∈ s, ∃ n : ℕ, R i n) :
    ∃ N : ℕ, ∀ i ∈ s, R i N := by
  classical
  revert hex
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    intro hex
    obtain ⟨ni, hni⟩ := hex i (Finset.mem_insert_self _ _)
    obtain ⟨ns, hns⟩ := ih (fun j hj => hex j (Finset.mem_insert_of_mem hj))
    refine ⟨max ni ns, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hmono _ ni (max ni ns) (le_max_left _ _) hni
    · exact hmono j ns (max ni ns) (le_max_right _ _) (hns j hj)

end Erdos571.ThresholdRecursion26
