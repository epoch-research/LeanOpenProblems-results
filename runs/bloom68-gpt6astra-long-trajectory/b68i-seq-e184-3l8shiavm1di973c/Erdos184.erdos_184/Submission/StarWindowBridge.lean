import Submission.StarWindowBridgeBounds
import Submission.StarWindowFiniteKernelProbability

/-!
# The actual reciprocal-degree finite bridge law and its tariffs

`law` is constructed only from real graph/gap/time data and two genuine finite
endpoint laws. No desired relative-mixing bound is an input. The endpoint and
every-step estimates use the literal trace weights and exact cylinder formulas.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridge
open StarWindow StarWindowMixing FiniteLaw StarWindowFiniteKernel
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

/-- The genuine bridge probability vector on all recorded bulk vertices. -/
def law (D : MixingData B) (α β : Distribution V) : Distribution (Trace V D.length) where
  weight w := bridgeWeight B α.weight β.weight w / normalizer B α.weight β.weight D.length
  nonneg w := div_nonneg (weight_nonneg B α β w) (normalizer_pos B D α β).le
  total := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (normalizer_pos B D α β))

lemma law_weight (D : MixingData B) (α β : Distribution V) (w : Trace V D.length) :
    (law B D α β).weight w =
      (α.weight (w 0) * (∏ j : Fin D.length, transition B (w j.castSucc) (w j.succ)) *
        (β.weight (w (Fin.last D.length)) / degree B (w (Fin.last D.length)))) /
          normalizer B α.weight β.weight D.length := rfl

lemma law_positive_iff (D : MixingData B) (α β : Distribution V) (w : Trace V D.length) :
    0 < (law B D α β).weight w ↔
      0 < α.weight (w 0) ∧ 0 < pathWeight B w ∧ 0 < β.weight (w (Fin.last D.length)) := by
  change 0 < bridgeWeight B α.weight β.weight w / _ ↔ _
  rw [div_pos_iff_of_pos_right (normalizer_pos B D α β)]
  have hd : 0 < degree B (w (Fin.last D.length)) := by exact_mod_cast D.positive _
  simp only [bridgeWeight, traceWeight,
    nonneg_mul_pos_iff (mul_nonneg (α.nonneg _) (pathWeight_nonneg B w))
      (div_nonneg (β.nonneg _) hd.le),
    nonneg_mul_pos_iff (α.nonneg _) (pathWeight_nonneg B w),
    div_pos_iff_of_pos_right hd, and_assoc]

lemma law_legal (D : MixingData B) (α β : Distribution V) (w : Trace V D.length)
    (hw : 0 < (law B D α β).weight w) : Legal B w :=
  pathWeight_legal B D.positive w ((law_positive_iff B D α β w).mp hw).2.1

/-- Reversal of the ENTIRE bridge, not just the stationary bulk kernel. -/
theorem law_reversal (D : MixingData B) (α β : Distribution V) (w : Trace V D.length) :
    (law B D α β).weight w = (law B D β α).weight (reverseTrace w) := by
  change bridgeWeight B α.weight β.weight w / _ = _
  rw [bridgeWeight_reverse B D.positive, normalizer_reverse B D.positive]
  rfl

lemma law_start (D : MixingData B) (α β : Distribution V) (u : V) :
    (law B D α β).prob (fun w => w 0 = u) =
      α.weight u * action B D.length (target B β) u / normalizer B α.weight β.weight D.length := by
  unfold Distribution.prob law
  simp only
  rw [show (∑ w : Trace V D.length, if w 0 = u then
      bridgeWeight B α.weight β.weight w / normalizer B α.weight β.weight D.length else 0) =
      (∑ w : Trace V D.length, if w 0 = u then bridgeWeight B α.weight β.weight w else 0) /
        normalizer B α.weight β.weight D.length by simp only [Finset.sum_div, ite_div, zero_div]]
  simp only [bridgeWeight]
  rw [start_cylinder]
  rfl

lemma law_end (D : MixingData B) (α β : Distribution V) (v : V) :
    (law B D α β).prob (fun w => w (Fin.last D.length) = v) =
      (law B D β α).prob (fun w => w 0 = v) := by
  unfold Distribution.prob
  dsimp only
  trans ∑ w : Trace V D.length, if w (Fin.last D.length) = v then (law B D α β).weight w else 0
  · apply Finset.sum_congr rfl
    intro w _
    by_cases he : w (Fin.last D.length) = v <;> simp [he]
  · calc
      (∑ w : Trace V D.length, if w (Fin.last D.length) = v then (law B D α β).weight w else 0) =
          ∑ w : Trace V D.length, if reverseTrace w (Fin.last D.length) = v then
            (law B D α β).weight (reverseTrace w) else 0 :=
        ((reverseEquiv (V := V) D.length).sum_comp
          (fun w => if w (Fin.last D.length) = v then (law B D α β).weight w else 0)).symm
      _ = _ := by
        simp_rw [reverseTrace_last, law_reversal B D α β, reverseTrace_reverse]
        apply Finset.sum_congr rfl
        intro w _
        by_cases he : w 0 = v <;> simp [he]

lemma law_step (D : MixingData B) (α β : Distribution V) (j : Fin D.length) (u v : V) :
    (law B D α β).prob (fun w => w j.castSucc = u ∧ w j.succ = v) =
      (forward B α.weight j.val u * transition B u v *
        action B (D.length - j.val - 1) (target B β) v) /
          normalizer B α.weight β.weight D.length := by
  unfold Distribution.prob law
  simp only
  rw [show (∑ w : Trace V D.length, if w j.castSucc = u ∧ w j.succ = v then
      bridgeWeight B α.weight β.weight w / normalizer B α.weight β.weight D.length else 0) =
      (∑ w : Trace V D.length, if w j.castSucc = u ∧ w j.succ = v then
        bridgeWeight B α.weight β.weight w else 0) / normalizer B α.weight β.weight D.length by
          simp only [Finset.sum_div, ite_div, zero_div]]
  simp only [bridgeWeight]
  rw [step_cylinder]
  rfl

/-- Exact endpoint tariff, for any initial row with envelope `1/a`. -/
theorem start_bound (D : MixingData B) (α β : Distribution V) {a : ℝ}
    (ha : 0 < a) (hα : ∀ v, α.weight v ≤ 1 / a) (u : V) :
    (law B D α β).prob (fun w => w 0 = u) ≤ 5 / (3 * a) := by
  haveI : Nonempty V := ⟨u⟩
  have hv := volume_pos B D.positive
  rw [law_start]
  apply (div_le_iff₀ (normalizer_pos B D α β)).mpr
  calc
    α.weight u * action B D.length (target B β) u ≤
        (1 / a) * (5 / (4 * volume B)) := mul_le_mul (hα u)
      (backward_mixed B D β D.length D.time_le_length u).2
      (action_nonneg B _ (target_nonneg B β) _ _) (by positivity)
    _ = (5 / (3 * a)) * (3 / (4 * volume B)) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (normalizer_bounds B D α β).1 (by positivity)

/-- The end tariff has the same constant, by the proved whole-law reversal. -/
theorem end_bound (D : MixingData B) (α β : Distribution V) {a : ℝ}
    (ha : 0 < a) (hβ : ∀ v, β.weight v ≤ 1 / a) (v : V) :
    (law B D α β).prob (fun w => w (Fin.last D.length) = v) ≤ 5 / (3 * a) := by
  rw [law_end]
  exact start_bound B D β α ha hβ v

lemma row_domination (D : MixingData B) (α : Distribution V) {a : ℝ}
    (ha : 0 < a) (hα : ∀ v, α.weight v ≤ 1 / a) (v : V) :
    α.weight v ≤ (1 / (a * D.δ)) * degree B v := by
  have hδ := D.min_pos
  refine (hα v).trans ?_
  have hh := mul_le_mul_of_nonneg_left (D.min_le v) (by positivity : 0 ≤ 1 / (a * D.δ))
  have he : (1 / (a * D.δ)) * D.δ = 1 / a := by field_simp
  rwa [he] at hh

lemma target_bound (D : MixingData B) (β : Distribution V) {a : ℝ}
    (ha : 0 < a) (hβ : ∀ v, β.weight v ≤ 1 / a) (v : V) :
    target B β v ≤ 1 / (a * D.δ) := by
  have hδ := D.min_pos
  have h := div_le_div₀ (by positivity : 0 ≤ 1 / a) (hβ v) D.min_pos (D.min_le v)
  change β.weight v / degree B v ≤ _
  simpa only [div_div] using h

/-- Every directed edge-step has the sharp intermediate `5/(6 a δ)` bound.
The choice of mixed half is proved from `length=2*t+1`. -/
theorem directed_step_bound (D : MixingData B) (α β : Distribution V) {a : ℝ}
    (ha : 0 < a) (hα : ∀ v, α.weight v ≤ 1 / a) (hβ : ∀ v, β.weight v ≤ 1 / a)
    (j : Fin D.length) {u v : V} (huv : B.Adj u v) :
    (law B D α β).prob (fun w => w j.castSucc = u ∧ w j.succ = v) ≤ 5 / (6 * a * D.δ) := by
  haveI : Nonempty V := ⟨u⟩
  have hv := volume_pos B D.positive
  have hd : 0 < degree B u := by exact_mod_cast D.positive u
  have hδ := D.min_pos
  have hZ := normalizer_pos B D α β
  have hc : 0 ≤ 1 / (a * D.δ) := by positivity
  have hP := transition_nonneg B u v
  have hG := action_nonneg B _ (target_nonneg B β) (D.length - j.val - 1) v
  rw [law_step]
  apply (div_le_iff₀ hZ).mpr
  have hn : forward B α.weight j.val u * transition B u v *
      action B (D.length - j.val - 1) (target B β) v ≤
        (5 / (6 * a * D.δ)) * (3 / (4 * volume B)) := by
    rcases D.halves j with hj | hj
    · have hF := forward_mixed B D α j.val hj u
      have hG' := action_bounded B D.positive (target B β) (target_bound B D β ha hβ)
        (D.length - j.val - 1) v
      calc
        _ ≤ (((5 / 4 : ℝ) * pi B u) * transition B u v) * (1 / (a * D.δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hF hP) hG' hG
            (mul_nonneg (mul_nonneg (by norm_num) (pi_pos B D.positive u).le) hP)
        _ = _ := by rw [transition_of_adj B huv]; unfold pi; field_simp <;> ring
    · have hF := forward_dominated B D.positive α.weight (row_domination B D α ha hα) j.val u
      have hG' := (backward_mixed B D β (D.length - j.val - 1) hj v).2
      calc
        _ ≤ (((1 / (a * D.δ)) * degree B u) * transition B u v) * (5 / (4 * volume B)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hF hP) hG' hG
            (mul_nonneg (mul_nonneg hc hd.le) hP)
        _ = _ := by rw [transition_of_adj B huv]; field_simp <;> ring
  exact hn.trans (mul_le_mul_of_nonneg_left (normalizer_bounds B D α β).1 (by positivity))

/-- A genuine undirected physical transition, with both orientations counted. -/
def edgeStep {n : ℕ} (u v : V) (j : Fin n) (w : Trace V n) : Prop :=
  (w j.castSucc = u ∧ w j.succ = v) ∨ (w j.castSucc = v ∧ w j.succ = u)

/-- The requested undirected step tariff, with laziness and both orientations included. -/
theorem undirected_step_bound (D : MixingData B) (α β : Distribution V) {a : ℝ}
    (ha : 0 < a) (hα : ∀ v, α.weight v ≤ 1 / a) (hβ : ∀ v, β.weight v ≤ 1 / a)
    (j : Fin D.length) {u v : V} (huv : B.Adj u v) :
    (law B D α β).prob (edgeStep u v j) ≤ 2 / (a * D.δ) := by
  have hδ := D.min_pos
  have h := (prob_or_le (law B D α β) (fun w => w j.castSucc = u ∧ w j.succ = v)
    (fun w => w j.castSucc = v ∧ w j.succ = u)).trans (add_le_add
      (directed_step_bound B D α β ha hα hβ j huv)
      (directed_step_bound B D α β ha hα hβ j huv.symm))
  refine h.trans ?_
  apply (le_div_iff₀ (mul_pos ha D.min_pos)).mpr
  field_simp
  norm_num

/-- Number of traversals, with multiplicity, before loop erasure. -/
def traversals {n : ℕ} (u v : V) (w : Trace V n) : ℝ :=
  ∑ j : Fin n, if edgeStep u v j w then 1 else 0

lemma expectation_traversals (D : MixingData B) (α β : Distribution V) (u v : V) :
    (law B D α β).expectation (traversals u v) =
      ∑ j : Fin D.length, (law B D α β).prob (edgeStep u v j) := by
  change (law B D α β).expectation (fun w => ∑ j : Fin D.length,
    if edgeStep u v j w then (1 : ℝ) else 0) = _
  rw [expect_sum]
  simp only [Distribution.prob_eq_expectation]

/-- The graph-law inclusion probability is bounded by traversal expectation. -/
lemma use_le_traversals (D : MixingData B) (α β : Distribution V) (u v : V) :
    (law B D α β).prob (fun w => ∃ j, edgeStep u v j w) ≤
      (law B D α β).expectation (traversals u v) := by
  rw [expectation_traversals]
  simpa only [Finset.mem_univ, true_and] using
    prob_union_le (law B D α β) Finset.univ (edgeStep u v)

/-- Total bulk traversal tariff, before any success selection. -/
theorem traversal_bound (D : MixingData B) (α β : Distribution V) {a : ℝ}
    (ha : 0 < a) (hα : ∀ v, α.weight v ≤ 1 / a) (hβ : ∀ v, β.weight v ≤ 1 / a)
    {u v : V} (huv : B.Adj u v) :
    (law B D α β).expectation (traversals u v) ≤ 2 * (D.length : ℝ) / (a * D.δ) := by
  rw [expectation_traversals]
  calc
    _ ≤ ∑ _j : Fin D.length, (2 / (a * D.δ)) := Finset.sum_le_sum fun j _ =>
      undirected_step_bound B D α β ha hα hβ j huv
    _ = _ := by simp; ring

/-- Exact endpoint constant for the actual uniform access law. -/
lemma uniform_weight_le (A : Finset V) (hA : A.Nonempty) (v : V) :
    (uniformOn A hA).weight v ≤ 1 / (A.card : ℝ) := by
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  simp only [uniformOn_weight, one_div]
  split_ifs
  · exact le_rfl
  · positivity

lemma endpoint_constant_lt {a : ℝ} (ha : 0 < a) : 5 / (3 * a) < 2 / a := by
  apply (div_lt_div_iff₀ (by positivity) ha).mpr
  nlinarith

end StarWindowBridge
