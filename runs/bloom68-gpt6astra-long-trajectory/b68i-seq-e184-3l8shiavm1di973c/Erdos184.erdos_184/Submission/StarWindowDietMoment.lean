import Submission.StarWindowMaskAdapted

/-! # Counted four-label masks under one unchanged whole-list color kernel

Private atoms are only a sublist of the actual complete color history. Inactive
slots have zero deterministic variance. This avoids the false replacement of
a private m_i² count by the length of the entire shared/private list. The law,
its order, and its conditional kernels are never renormalized or changed.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowDiet
open Matrix FiniteLaw StarWindowMatrix StarWindowMask StarWindow StarWindowGraphMatrix
variable {W O : Type*} [Fintype W] [DecidableEq W] [Fintype O]

def activeCount (active : ℕ → Prop) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if active j then 1 else 0
lemma activeCount_nonneg (active : ℕ → Prop) (n : ℕ) : 0 ≤ activeCount active n :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem counted_indicator_tail
    (K : (n : ℕ) → History O n → Distribution O) (B : ℕ → Matrix W W ℝ)
    (P : (n : ℕ) → History O n → O → Prop) (active : ℕ → Prop)
    {R pi M tau : ℝ} (hR : 0 ≤ R) (hpi : 0 ≤ pi) (n : ℕ)
    (hB : ∀ j < n, (B j).PosSemidef)
    (hBR : ∀ j < n, Loewner (B j) (R • 1))
    (hp : ∀ j < n, active j → ∀ h, 0 < (historyLaw K j).weight h → (K j h).prob (P j h) ≤ pi)
    (hTotal : Loewner (∑ j ∈ Finset.range n, if active j then B j else 0) (M • 1))
    (htau : 0 < tau) :
    (historyLaw K n).prob (fun h => ¬Loewner
      (partialSum (fun j a x => if active j ∧ P j a x then B j else 0) n h) ((pi*M+tau) • 1)) ≤
      (Fintype.card W : ℝ) * Psi (pi * activeCount active n) R tau := by
  let E := fun j h x => active j ∧ P j h x
  let E' := supportedEvent K E
  let rate := fun j => if active j then pi else 0
  have hr j : 0 ≤ rate j := by dsimp [rate]; split_ifs <;> positivity
  have hevent j (hj : j<n) (h : History O j) : (K j h).prob (E' j h) ≤ rate j := by
    apply supportedEvent_prob_le K E (hr j) j
    intro a ha
    by_cases hjA : active j
    · simpa only [E, rate, hjA, true_and, if_true] using hp j hj hjA a ha
    · simp [E, rate, hjA, Distribution.prob]
  have hm (h : History O n) : Loewner
      (compensator K (fun j a x => if E' j a x then B j else 0) n h) ((pi*M) • 1) := by
    have hh : Loewner
        (compensator K (fun j a x => if E' j a x then B j else 0) n h)
        (∑ j ∈ Finset.range n, pi • (if active j then B j else 0)) := by
      apply partialSum_le_deterministic
      intro j hj a x
      rw [matrixMean_indicator]
      by_cases hjA : active j
      · simp only [if_pos hjA]
        exact loewner_smul_mono (hB j hj) (by simpa only [rate, if_pos hjA] using hevent j hj a)
      · simp only [if_neg hjA, smul_zero]
        have hz : (K j a).prob (E' j a) = 0 := by simp [E',supportedEvent,E,hjA,Distribution.prob]
        rw [hz, zero_smul]
        exact loewner_refl _
    rw [←Finset.smul_sum] at hh
    exact loewner_trans hh (by simpa only [smul_smul] using loewner_smul hTotal hpi)
  have ht := adapted_indicator_psd_upper_tail K (fun j _ => B j) E' hR rate n
    (fun j hj _ => hB j hj) (fun j hj _ => hBR j hj) (fun j _ => hr j) hevent hm htau
  have hv : varianceSum (fun j => rate j * R^2) n = (pi * activeCount active n) * R^2 := by
    unfold varianceSum activeCount rate
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : active j <;> simp [hj]
  rw [hv] at ht
  have hs (h : History O n) (hh : 0 < (historyLaw K n).weight h) :
      partialSum (fun j a x => if active j ∧ P j a x then B j else 0) n h =
      partialSum (fun j a x => if E' j a x then B j else 0) n h := by
    apply partialSum_congr_support K _ _ n _ h hh
    intro j hj a ha x _
    simp only [E',supportedEvent,E,ha,true_and]
  apply (StarWindowFiniteKernel.prob_mono_support (historyLaw K n) (fun h hh hb => ?_)).trans
    (show (historyLaw K n).prob (fun h => ¬Loewner
        (partialSum (fun j a x => if E' j a x then B j else 0) n h) ((pi*M+tau) • 1)) ≤
        (Fintype.card W : ℝ) * Psi (pi * activeCount active n) R tau from by
      convert ht using 1
      unfold Psi
      ring)
  simpa only [hs h hh] using hb

/-- Full four-label graph masks, with private/shared ACTIVE atom counts and
one deterministic scalar variance envelope at every original history slot. -/
theorem counted_graph_mask_tail (R : SimpleGraph W) [DecidableRel R.Adj]
    {d gamma pi c tau : ℝ} (hd : 0<d) (hg : 0<gamma)
    (hdegree : ∀ v, d ≤ (R.degree v : ℝ)) (hgap : HasGap R gamma)
    (hpi : 0≤pi) (hc : 0≤c) (htau : 0<tau)
    (K : (n : ℕ) → History O n → Distribution O)
    (A : ℕ → Finset W) (P : (n : ℕ) → History O n → O → Prop)
    (active : ℕ → Prop) (n : ℕ)
    (hfour : ∀ j<n, (A j).card ≤4)
    (hocc : ∀ v, occurrences (fun j => if active j then A j else ∅) n v ≤ c)
    (hp : ∀ j<n, active j → ∀ h, 0<(historyLaw K j).weight h → (K j h).prob (P j h) ≤ pi) :
    (historyLaw K n).prob (fun h => ¬∀ f : W → ℝ,
      smoothedMask R (adaptedMask A (fun j a x => active j ∧ P j a x) n h) f ≤
        (2*(pi*c)+tau)*energy R f) ≤
      (Fintype.card W : ℝ) * Psi (pi * activeCount active n) (4*(2/gamma+4/d)) tau := by
  let C := whitenedStar R hg hgap
  let B := fun j => ∑ v ∈ A j, C v
  have hC : ∀ v, (C v).PosSemidef := whitenedStar_psd R hg hgap
  have hB j : (B j).PosSemidef := Matrix.posSemidef_sum _ (fun v _ => hC v)
  have hBR j (hj : j<n) : Loewner (B j) ((4*(2/gamma+4/d)) • 1) := by
    apply loewner_trans (sum_le_card_smul C (A j) (fun v _ => whitenedStar_le R hd hg hdegree hgap v))
    apply loewner_scalar
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfour j hj) (by positivity)
  have hT : Loewner (∑ j ∈ Finset.range n, if active j then B j else 0) ((2*c) • 1) := by
    have hf := frozen_sum_le C hC (sum_whitenedStar_le R hg hgap (degrees_ne_zero R hd hdegree))
      (fun j => if active j then A j else ∅) n hc hocc
    convert hf using 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [B]
  have ht := counted_indicator_tail K B P active (by positivity) hpi n
    (fun j _ => hB j) hBR hp hT htau
  have he : pi*(2*c)+tau = 2*(pi*c)+tau := by ring
  rw [he] at ht
  apply (StarWindowFiniteKernel.prob_mono (historyLaw K n) (fun h hb => ?_)).trans ht
  intro hs
  apply hb
  apply (whitenedMask_le_iff R hg hgap (degrees_ne_zero R hd hdegree) _ (by positivity)).mp
  apply loewner_trans (adaptedMask_le_sum C hC A (fun j a x => active j ∧ P j a x) n h)
  convert hs using 1 <;> congr!
end StarWindowDiet
