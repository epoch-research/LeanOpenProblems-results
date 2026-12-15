import Submission.AgentAK_Concrete

/-!
# Measurability of the concrete stage-conflict count

This discharges the measure-theoretic regularity needed by Markov's
inequality.  It does not prove the required numerical first-moment bound.
-/

open Filter Asymptotics MeasureTheory
open scoped ENNReal

namespace AgentAK

/-- Fractional-log prefixes are measurable as functions of the one common
real slope. -/
theorem measurable_circularLogPrefix (T p : ℕ) :
    Measurable (fun α : ℝ => circularLogPrefix T α p) := by
  have h : Measurable (fun α : ℝ => α * Real.log (p : ℝ)) := measurable_id.mul_const _
  exact (h.fract.const_mul (T : ℝ)).nat_floor

/-- Individual extracted digits are measurable, despite the floor and
modulus operations. -/
theorem measurable_realLogDigit (i p t : ℕ) :
    Measurable (fun α : ℝ => realLogDigit α i p t) := by
  by_cases ht : t < i
  · have h := measurable_circularLogPrefix (realPrecision i) p
    have hf : Measurable (fun x : ℕ =>
        AgentP.sourceDigit (reversedRealRadix i) x (i-1-t)) := measurable_of_countable _
    simpa only [realLogDigit, if_pos ht, Function.comp_def] using hf.comp h
  · simp only [realLogDigit, if_neg ht]
    exact measurable_const

/-- Finite guarded packing preserves measurability in the digits. -/
theorem measurable_guardPack {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (q : ℕ → ℕ) (d : Ω → ℕ → ℕ)
    (hd : ∀ t, Measurable (fun ω => d ω t)) :
    Measurable (fun ω => AgentM.guardPack n q (d ω)) := by
  induction n generalizing q d with
  | zero => simp [AgentM.guardPack, measurable_const]
  | succ n ih =>
    have ht := ih (fun t => q (t+1)) (fun ω t => d ω (t+1)) (by intro t; exact hd (t+1))
    change Measurable (fun ω => d ω 0 + (2*q 0) *
      AgentM.guardPack n (fun t => q (t+1)) (fun t => d ω (t+1)))
    exact (hd 0).add (ht.const_mul _)

/-- The marked code of any fixed label is measurable. -/
theorem measurable_realLogCode (i p : ℕ) :
    Measurable (fun α : ℝ => AgentP.markedCode realRadix (realLogDigit α i p) i) := by
  unfold AgentP.markedCode
  apply measurable_guardPack
  intro t
  by_cases ht : t < i
  · simpa only [AgentP.markedWord, AgentP.markedDigit, ht, decide_true, ↓reduceIte] using
      (measurable_realLogDigit i p t).const_add (realRadix t)
  · simp only [AgentP.markedWord, AgentP.markedDigit, ht, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact measurable_const

/-- The whole finite raw stage is a measurable function of the slope. -/
theorem measurable_realLogStages (i : ℕ) : Measurable (fun α : ℝ => realLogStages α i) := by
  classical
  let S := realLogLabels i
  let f : ℝ → (S → ℕ) := fun α p =>
    AgentP.markedCode realRadix (realLogDigit α i p.1) i
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro p
    exact measurable_realLogCode i p.1
  let G : (S → ℕ) → Finset ℕ := fun v => Finset.univ.image v
  have hG : Measurable G := measurable_of_countable _
  have h := hG.comp hf
  have heq : (fun α : ℝ => realLogStages α i) = fun α => G (f α) := by
    funext α
    ext x
    change x ∈ (S.image (fun p => AgentP.markedCode realRadix (realLogDigit α i p) i)) ↔
      x ∈ Finset.univ.image (f α)
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p,hp⟩, rfl⟩
    · rintro ⟨⟨p,hp⟩, rfl⟩
      exact ⟨p,hp,rfl⟩
  rw [heq]
  exact h

/-- A stage's conflict graph depends only on the raw stages up to that
stage, not on any infinitely many later stages. -/
theorem conflictPairs_congr_initial (raw raw' : ℕ → Finset ℕ) (i : ℕ)
    (h : ∀ j ≤ i, raw j = raw' j) :
    AgentP.conflictPairs raw i = AgentP.conflictPairs raw' i := by
  classical
  have hc (x y : ℕ) : AgentP.stageConflict raw i x y ↔
      AgentP.stageConflict raw' i x y := by
    unfold AgentP.stageConflict
    apply and_congr_right
    intro _
    apply exists_congr
    intro j
    by_cases hj : j < i
    · simp only [hj, true_and, h j (by omega)]
    · simp [hj]
  unfold AgentP.conflictPairs
  ext xy
  simp only [Finset.mem_filter]
  rw [h i (le_refl _), hc]

/-- The twice-edge count is measurable in the slope.  The proof first
reduces the graph to a finite vector of finite raw stages, and then uses
countability of that vector's codomain. -/
theorem measurable_realLog_conflictCount (i : ℕ) :
    Measurable (fun α : ℝ =>
      ((2 * (AgentP.conflictPairs (realLogStages α) i).card : ℕ) : ℝ≥0∞)) := by
  classical
  let V : ℝ → (Fin (i+1) → Finset ℕ) := fun α j => realLogStages α j
  have hV : Measurable V := by
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_realLogStages j
  let stages (v : Fin (i+1) → Finset ℕ) : ℕ → Finset ℕ := fun j =>
    if hj : j < i+1 then v ⟨j,hj⟩ else ∅
  let G : (Fin (i+1) → Finset ℕ) → ℝ≥0∞ := fun v =>
    ((2 * (AgentP.conflictPairs (stages v) i).card : ℕ) : ℝ≥0∞)
  have hG : Measurable G := measurable_of_countable _
  have heq : (fun α : ℝ =>
      ((2 * (AgentP.conflictPairs (realLogStages α) i).card : ℕ) : ℝ≥0∞)) =
      fun α => G (V α) := by
    funext α
    change ((2 * (AgentP.conflictPairs (realLogStages α) i).card : ℕ) : ℝ≥0∞) =
      ((2 * (AgentP.conflictPairs (stages (V α)) i).card : ℕ) : ℝ≥0∞)
    have hg : AgentP.conflictPairs (realLogStages α) i =
        AgentP.conflictPairs (stages (V α)) i := by
      apply conflictPairs_congr_initial
      intro j hj
      have hj' : j < i+1 := by omega
      simp only [stages, hj', ↓reduceDIte, V]
    rw [hg]
  rw [heq]
  exact hG.comp hV

/-- Hence the actual conflict count is almost-everywhere measurable under
the normalized interval measure used for the construction. -/
theorem aemeasurable_towerConflictCount (i : ℕ) :
    AEMeasurable (twiceConflictCount realLogTower i) slopeMeasure := by
  have hm : Measurable (fun α : Slope =>
      ((2 * (AgentP.conflictPairs (realLogStages α.1) i).card : ℕ) : ℝ≥0∞)) :=
    (measurable_realLog_conflictCount i).comp measurable_subtype_coe
  change AEMeasurable (fun α : Slope =>
      ((2 * (AgentP.conflictPairs (realLogStages α.1) i).card : ℕ) : ℝ≥0∞)) slopeMeasure
  exact hm.aemeasurable

/-- Concrete first-moment reduction with *no* remaining measurability,
prime-counting, coding, or all-scale interpolation hypotheses.  The sole
extra input is the displayed, not-yet-proved arithmetic expectation bound. -/
theorem realLog_threeEighths_of_first_moment
    (hfirst : (∑' n,
      (∫⁻ α, twiceConflictCount realLogTower (n+realLogStart) α ∂slopeMeasure) /
        (threeEighthsPopulation (n+realLogStart) : ℝ≥0∞)) ≠ ∞) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop]
        (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) := by
  exact exists_threeEighths_of_first_moment slopeMeasure realLogTower realLogStart
    realLogTower_sidon_stages realLogTower_categories realLogTower_bound
    (by intro α i hi; exact realLogStart_spec i hi α)
    (by intro n; exact aemeasurable_towerConflictCount _) hfirst

#print axioms measurable_circularLogPrefix
#print axioms measurable_realLogCode
#print axioms measurable_realLogStages
#print axioms conflictPairs_congr_initial
#print axioms measurable_realLog_conflictCount
#print axioms aemeasurable_towerConflictCount
#print axioms realLog_threeEighths_of_first_moment

end AgentAK
