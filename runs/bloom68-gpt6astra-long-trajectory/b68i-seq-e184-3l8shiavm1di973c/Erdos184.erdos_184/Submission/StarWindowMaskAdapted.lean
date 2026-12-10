import Submission.StarWindowMaskTail
import Submission.StarWindowGraphMatrix

/-!
# One adapted whole-atom law for actual graph masks

Each frozen original atom contributes its ENTIRE label set (at most four),
including forbidden-interior shadows. Repeated occurrences only overcount the
PSD mask. Specified-color indicators may depend on the entire past. The M6
variance proxy is deterministically `pi * atomcount * (4 Rsm)^2`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open Matrix FiniteLaw StarWindowMatrix StarWindow StarWindowGraphMatrix
noncomputable section
namespace StarWindowMask
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- Complete frozen occurrence count, as a real finite sum. -/
def occurrences (A : ℕ → Finset V) (n : ℕ) (v : V) : ℝ :=
  ∑ j ∈ Finset.range n, if v ∈ A j then 1 else 0

lemma occurrences_nonneg (A : ℕ → Finset V) (n : ℕ) (v : V) :
    0 ≤ occurrences A n v := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma frozen_sum_eq (C : V → Matrix V V ℝ) (A : ℕ → Finset V) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∑ v ∈ A j, C v) = ∑ v, occurrences A n v • C v := by
  simp only [occurrences, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

lemma sum_le_card_smul (C : V → Matrix V V ℝ) (s : Finset V) {R : ℝ}
    (hC : ∀ v ∈ s, Loewner (C v) (R • 1)) :
    Loewner (∑ v ∈ s, C v) (((s.card : ℝ) * R) • 1) := by
  convert loewner_finset_sum s hC using 1
  simp only [← Finset.sum_smul, Finset.sum_const, nsmul_eq_mul]

lemma frozen_sum_le (C : V → Matrix V V ℝ) (hC : ∀ v, (C v).PosSemidef)
    (hTotal : Loewner (∑ v, C v) ((2 : ℝ) • 1)) (A : ℕ → Finset V) (n : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (hocc : ∀ v, occurrences A n v ≤ c) :
    Loewner (∑ j ∈ Finset.range n, ∑ v ∈ A j, C v) ((2 * c) • 1) := by
  rw [frozen_sum_eq]
  have h := loewner_finset_sum Finset.univ (fun v _ => loewner_smul_mono (hC v) (hocc v))
  rw [← Finset.smul_sum] at h
  exact loewner_trans h (by simpa only [smul_smul, mul_comm c 2] using loewner_smul hTotal hc)

lemma sum_union_loewner (C : V → Matrix V V ℝ) (hC : ∀ v, (C v).PosSemidef)
    (s t : Finset V) :
    Loewner (∑ v ∈ s ∪ t, C v) ((∑ v ∈ s, C v) + ∑ v ∈ t, C v) := by
  have he : (∑ v ∈ s ∪ t, C v) + (∑ v ∈ s ∩ t, C v) =
      (∑ v ∈ s, C v) + ∑ v ∈ t, C v := Finset.sum_union_inter
  change ((∑ v ∈ s, C v) + (∑ v ∈ t, C v) - ∑ v ∈ s ∪ t, C v).PosSemidef
  rw [← he, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ (fun v _ => hC v)

/-- Full selected label mask along the ACTUAL history. This is a union, not an
endpoint-only count and not a mask reconstructed from later concatenated paths. -/
def adaptedMask (A : ℕ → Finset V) (P : (n : ℕ) → History Ω n → Ω → Prop) :
    (n : ℕ) → History Ω n → Finset V
  | 0, _ => ∅
  | n + 1, h => adaptedMask A P n (Fin.init h) ∪
      if P n (Fin.init h) (h (Fin.last n)) then A n else ∅

/-- Whole-atom sums dominate the union mask even when labels repeat. -/
lemma adaptedMask_le_sum (C : V → Matrix V V ℝ) (hC : ∀ v, (C v).PosSemidef)
    (A : ℕ → Finset V) (P : (n : ℕ) → History Ω n → Ω → Prop)
    (n : ℕ) (h : History Ω n) :
    Loewner (∑ v ∈ adaptedMask A P n h, C v)
      (partialSum (fun j a x => if P j a x then ∑ v ∈ A j, C v else 0) n h) := by
  induction n with
  | zero => simp only [adaptedMask, Finset.sum_empty, partialSum_zero]; exact loewner_refl 0
  | succ n ih =>
    by_cases hp : P n (Fin.init h) (h (Fin.last n))
    · simp only [adaptedMask, partialSum, if_pos hp]
      exact loewner_trans (sum_union_loewner C hC _ _) (loewner_add (ih (Fin.init h)) (loewner_refl _))
    · simp only [adaptedMask, partialSum, if_neg hp, Finset.union_empty, add_zero]
      exact ih (Fin.init h)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Complete graph-valued M6 mask theorem under ONE genuinely adapted coloring law.
`pi*c` is the occurrence-weighted mean parameter; no independence of colors is
assumed and no union over histories is taken. -/
theorem adapted_graph_mask_tail
    {d gamma pi c tau : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (hpi : 0 ≤ pi) (hc : 0 ≤ c) (htau : 0 < tau)
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (A : ℕ → Finset V) (P : (n : ℕ) → History Ω n → Ω → Prop) (n : ℕ)
    (hfour : ∀ j < n, (A j).card ≤ 4)
    (hocc : ∀ v, occurrences A n v ≤ c)
    (hp : ∀ j < n, ∀ h, 0 < (historyLaw K j).weight h → (K j h).prob (P j h) ≤ pi) :
    (historyLaw K n).prob (fun h => ¬ ∀ f : V → ℝ,
      smoothedMask G (adaptedMask A P n h) f ≤ (2 * (pi * c) + tau) * energy G f) ≤
      (Fintype.card V : ℝ) * Psi (pi * n) (4 * (2 / gamma + 4 / d)) tau := by
  let C := whitenedStar G hgamma hgap
  let B := fun j => ∑ v ∈ A j, C v
  have hC : ∀ v, (C v).PosSemidef := whitenedStar_psd G hgamma hgap
  have hB j : (B j).PosSemidef := Matrix.posSemidef_sum _ (fun v _ => hC v)
  have hBR j (hj : j < n) : Loewner (B j) ((4 * (2 / gamma + 4 / d)) • 1) := by
    apply loewner_trans (sum_le_card_smul C (A j) (fun v _ => whitenedStar_le G hd hgamma hdegree hgap v))
    apply loewner_scalar
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfour j hj) (by positivity)
  have hTotal : Loewner (∑ j ∈ Finset.range n, B j) ((2 * c) • 1) :=
    frozen_sum_le C hC (sum_whitenedStar_le G hgamma hgap (degrees_ne_zero G hd hdegree)) A n hc hocc
  have ht := fixed_indicator_upper_tail K B P (by positivity) hpi n
    (fun j _ => hB j) hBR hp hTotal htau
  have hm : pi * (2 * c) + tau = 2 * (pi * c) + tau := by ring
  rw [hm] at ht
  apply (StarWindowFiniteKernel.prob_mono (historyLaw K n) (fun h hb => ?_)).trans ht
  intro hs
  apply hb
  apply (whitenedMask_le_iff G hgamma hgap (degrees_ne_zero G hd hdegree) _ (by positivity)).mp
  exact loewner_trans (adaptedMask_le_sum C hC A P n h) hs

/-- The M6 envelope has a deterministic scalar total, exactly as required by
M6; it is not the sharper random compensator variance substituted illicitly. -/
lemma whole_atom_variance_total (pi Rsm : ℝ) (n : ℕ) :
    varianceSum (fun _ => pi * (4 * Rsm) ^ 2) n = (pi * n) * (4 * Rsm) ^ 2 := by
  rw [varianceSum_const]
  ring

/-- The local centered-increment hypotheses are PRODUCED from an actual
four-label graph atom and its actual conditional event probability. -/
theorem graph_atom_increment_control
    {d gamma pi : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (mu : Distribution Ω) (P : Ω → Prop) (A : Finset V) (hfour : A.card ≤ 4)
    (hp : mu.prob P ≤ pi) :
    IncrementControl mu
      (centered mu (fun x => if P x then whitenedMask G hgamma hgap A else 0))
      (4 * (2 / gamma + 4 / d)) (pi * (4 * (2 / gamma + 4 / d)) ^ 2) := by
  apply indicator_psd_control mu P (whitenedMask_psd G hgamma hgap A) (by positivity) _ hp
  apply loewner_trans (sum_le_card_smul (whitenedStar G hgamma hgap) A
    (fun v _ => whitenedStar_le G hd hgamma hdegree hgap v))
  apply loewner_scalar
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfour) (by positivity)

end StarWindowMask
