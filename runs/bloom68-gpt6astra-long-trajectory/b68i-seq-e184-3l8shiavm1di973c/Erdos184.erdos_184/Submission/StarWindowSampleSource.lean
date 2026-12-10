import Submission.StarWindowSampleLaw
import Submission.StarWindowSampleGeometry

/-! # The original p/zero sample and support-sized row debt

All rows can overlap. Only the original vertex indicators are independent.
The cross-center indicator is retained; no ambient-cardinality factor occurs.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSample
open FiniteLaw StarWindowFiniteKernel StarWindowBernoulli StarWindowSource
open StarWindowAtom StarWindowAtom.Prepared StarWindowPreprocess StarWindowCutoff
variable {V : Type*} [Fintype V] [DecidableEq V]

def probability (A : Finset V) : V → ℝ := StarWindowPuncture.initialProb A
lemma probability_nonneg (A : Finset V) (v : V) : 0 ≤ probability A v :=
  StarWindowPuncture.initialProb_nonneg A v
lemma probability_le (A : Finset V) (v : V) : probability A v ≤ p :=
  StarWindowPuncture.initialProb_le A v
lemma probability_one (A : Finset V) (v : V) : probability A v ≤ 1 :=
  (probability_le A v).trans p_le_one

def law (A : Finset V) : Distribution (V → Bool) :=
  sample (probability A) (probability_nonneg A) (probability_one A)

lemma selected_subset (A : Finset V) (z : V → Bool) (hz : 0 < (law A).weight z) :
    selectedSet z ⊆ A := StarWindowPuncture.initial_selected_subset A z hz
lemma zero_off_anchor (A : Finset V) (z : V → Bool) (hz : 0 < (law A).weight z)
    {v : V} (hv : v ∉ A) : z v = false :=
  zero_source_absent (probability A) (probability_nonneg A) (probability_one A) v
    (by simp [probability, StarWindowPuncture.initialProb, hv]) z hz

lemma sample_card (z : V → Bool) : (selectedSet z).card = (Finset.univ.filter fun v => z v = true).card := rfl
lemma count_univ (z : V → Bool) : count Finset.univ z = ((selectedSet z).card : ℝ) := by
  rw [count_eq_card]
  rfl
lemma mean_count (A : Finset V) : (∑ v, probability A v) = p * A.card := by
  simp [probability, StarWindowPuncture.initialProb, StarWindowPuncture.initialP,
    StarWindowCutoff.p, Finset.sum_ite_mem, mul_comm]

/-- Size event under the ORIGINAL product (no puncture-success conditioning). -/
theorem cardinality_failure (A : Finset V) {N : ℕ}
    (hA : (3 * (N : ℝ) / 16) ≤ A.card) (hAN : A.card ≤ N) :
    (law A).prob (fun z => ¬(p * N / 16 ≤ ((selectedSet z).card : ℝ) ∧
      ((selectedSet z).card : ℝ) ≤ 2 * p * N)) ≤ 2 * Real.exp (-p * N / 64) := by
  have hN : 0 ≤ p * (N : ℝ) := mul_nonneg p_pos.le (Nat.cast_nonneg _)
  have hlo : p * (N : ℝ) / 8 ≤ ∑ v ∈ (Finset.univ : Finset V), probability A v := by
    rw [mean_count]
    nlinarith [mul_le_mul_of_nonneg_left hA p_pos.le]
  have hhi : (∑ v ∈ (Finset.univ : Finset V), probability A v) ≤ p * N := by
    rw [mean_count]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hAN) p_pos.le
  have ht := selected_cardinality_window (probability A) (probability_nonneg A) (probability_one A)
    Finset.univ hN hlo hhi
  simp only [count_univ] at ht
  have he : (p * (N : ℝ) / 8) / 2 = p * N / 16 := by ring
  rw [he] at ht
  have hident : (fun z : V → Bool => ¬(p * N / 16 ≤ ((selectedSet z).card : ℝ) ∧
      ((selectedSet z).card : ℝ) ≤ 2 * p * N)) =
      (fun z => ((selectedSet z).card : ℝ) < p * N / 16 ∨ 2 * (p * N) < ((selectedSet z).card : ℝ)) := by
    funext z
    simp only [not_and_or, not_le, mul_assoc]
  rw [hident]
  apply ht.trans
  have hexp : Real.exp (-(p * (N : ℝ)) / 4) ≤ Real.exp (-p * N / 64) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hfirst : -(p * (N : ℝ) / 8) / 8 = -p * N / 64 := by ring
  rw [hfirst]
  linarith

variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P : Finset V} (D : ScaleData)
variable (Q : StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning)

def debt (z : V → Bool) : ℝ :=
  2 * ∑ x : Ω, rowDebt (StarWindowReturn.externalAnchors G (anchors G Q) (home G Q) x.val) z +
  2 * ∑ v : Ω, bit (z v.val) * rowDebt (crossRow G (exceptions G Q) (home G Q) v.val) z +
  ∑ r : (exceptions G Q) × Host G Q,
    rowDebt (StarWindowReturn.exceptionalRow G (anchors G Q) (home G Q) r.2 r.1.val) z

lemma debt_nonneg (z : V → Bool) : 0 ≤ debt G D Q z := by
  unfold debt
  exact add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => rowDebt_nonneg _ _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_nonneg (bit_nonneg _) (rowDebt_nonneg _ _))))
    (Finset.sum_nonneg fun _ _ => rowDebt_nonneg _ _)

/-- The actual exceptional source-host count is ≤ N, using the unchanged
exception gate and the improved core count, not N/d0. -/
lemma exceptional_host_bill (T : Gates D) (hN : Ω.card = D.N) :
    (Fintype.card (exceptions G Q) : ℝ) * Fintype.card (Host G Q) ≤ D.N := by
  have hh := StarWindowPreprocess.h_pos T
  have hnp := StarWindowPreprocess.N_pos T
  have hx := Q.exceptional_power_bound hh
  have hr := Q.core_count
  conv at hx => rhs; rw [hN]
  conv at hr => rhs; rw [hN]
  have he : (-3 * StarWindow.coreEta / 4 : ℝ) = -3 / 800 := by norm_num [StarWindow.coreEta]
  rw [he] at hx
  simp only [Fintype.card_coe]
  have hb : ((exceptions G Q).card : ℝ) * ((cores G Q).card : ℝ) ≤
      (4 * (D.N : ℝ) * D.h ^ (-3 / 800 : ℝ)) * (2 * D.N / D.h) :=
    mul_le_mul hx.le hr.le (Nat.cast_nonneg _) (by positivity)
  have hident : (4 * (D.N : ℝ) * D.h ^ (-3 / 800 : ℝ)) * (2 * D.N / D.h) =
      (8 * ((D.N : ℝ) / D.h) * D.h ^ (-3 / 800 : ℝ)) * D.N := by ring
  rw [hident] at hb
  exact hb.trans (by simpa using mul_le_mul_of_nonneg_right T.exception_bill hnp.le)

/-- Linearity of expectation on support-sized rows; overlapping requests are
not assumed independent. In cross rows only the center is split off. -/
theorem debt_expectation (T : Gates D) (hN : Ω.card = D.N) :
    (law (anchors G Q)).expectation (debt G D Q) ≤ 97 * p * D.N := by
  let A := anchors G Q
  let rowsN := fun x : Ω => StarWindowReturn.externalAnchors G A (home G Q) x.val
  let rowsC := fun v : Ω => crossRow G (exceptions G Q) (home G Q) v.val
  let rowsX := fun r : (exceptions G Q) × Host G Q =>
    StarWindowReturn.exceptionalRow G A (home G Q) r.2 r.1.val
  have hn : (law A).expectation (fun z => 2 * ∑ x : Ω, rowDebt (rowsN x) z) ≤ 64 * p * D.N := by
    exact normal_debt (probability A) (probability_nonneg A) (probability_one A) rowsN
      p_pos.le le_rfl (probability_le A) _ (fun _ _ => le_rfl) D.N (by simp [hN])
  have hc : (law A).expectation (fun z => 2 * ∑ v : Ω, bit (z v.val) * rowDebt (rowsC v) z) ≤
      64 * p ^ 2 * D.N := by
    rw [expect_mul, expect_sum]
    calc
      _ ≤ 2 * ∑ _v : Ω, 32 * p ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro v _
        exact selected_center_badrow_bound (probability A) (probability_nonneg A) (probability_one A)
          (rowsC v) v.val (crossRow_excludes_center G (exceptions G Q) (home G Q) v.val)
          p_pos.le le_rfl (probability_le A)
      _ = _ := by simp [hN]; ring
  have hx : (law A).expectation (fun z => ∑ r : (exceptions G Q) × Host G Q, rowDebt (rowsX r) z) ≤
      32 * p * Fintype.card (exceptions G Q) * Fintype.card (Host G Q) := by
    exact exceptional_debt (probability A) (probability_nonneg A) (probability_one A) rowsX
      p_pos.le le_rfl (probability_le A) _ (fun _ _ => le_rfl)
  have hx' : (law A).expectation (fun z => ∑ r : (exceptions G Q) × Host G Q, rowDebt (rowsX r) z) ≤
      32 * p * D.N := by
    calc
      _ ≤ 32 * p * Fintype.card (exceptions G Q) * Fintype.card (Host G Q) := hx
      _ = 32 * p * ((Fintype.card (exceptions G Q) : ℝ) * Fintype.card (Host G Q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exceptional_host_bill G D Q T hN) (by positivity [p_pos])
  unfold debt
  rw [expect_add, expect_add]
  have hp : 64 * p ≤ 1 := by norm_num [p]
  have hprod : 64 * p ^ 2 * D.N ≤ p * D.N := by
    have hn0 := StarWindowPreprocess.N_pos T
    nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg p_pos.le hn0.le)]
  change _ + _ + _ ≤ _
  linarith

/-- The exact 97/1600 allowance under the original product law. -/
theorem debt_failure (T : Gates D) (hN : Ω.card = D.N) :
    (law (anchors G Q)).prob (fun z => 1600 * p * D.N < debt G D Q z) ≤ 97 / 1600 := by
  have ht := debt_markov (law (anchors G Q)) (debt G D Q)
    (by positivity [p_pos, StarWindowPreprocess.N_pos T] : 0 < 1600 * p * D.N)
    (fun z _ => debt_nonneg G D Q z) (debt_expectation G D Q T hN)
  convert ht using 1
  have hp := p_pos.ne'
  have hn := (StarWindowPreprocess.N_pos T).ne'
  field_simp
  <;> ring
end StarWindowSample
