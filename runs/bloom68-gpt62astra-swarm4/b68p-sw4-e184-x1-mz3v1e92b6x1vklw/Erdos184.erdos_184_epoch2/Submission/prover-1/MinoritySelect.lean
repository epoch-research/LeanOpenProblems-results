import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Deterministic simultaneous thin selection. These finite rounding lemmas are independent
of the graph and of the number of colors. -/

namespace Erdos184.MinoritySelect

open scoped BigOperators

variable {V I : Type*} [Fintype I]

/-- Mean-square rounding of constant fractional membership to a genuine subset. No
positivity or normalization is required of the coordinate weights. -/
theorem exists_subset_deviation (s : Finset V) (w : V → I → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ A ⊆ s, (∑ i : I, ((∑ v ∈ A, w v i) - p * ∑ v ∈ s, w v i) ^ 2) ≤
      p * (1 - p) * ∑ v ∈ s, ∑ i : I, (w v i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨A, hA, he⟩ := ih
    have hvA : v ∉ A := fun h ↦ hv (hA h)
    let x (i : I) := (∑ a ∈ A, w a i) - p * ∑ a ∈ s, w a i
    let D₀ := ∑ i : I, (x i - p * w v i) ^ 2
    let D₁ := ∑ i : I, (x i + (1-p) * w v i) ^ 2
    have hident : (1-p)*D₀ + p*D₁ = (∑ i : I, (x i) ^ 2) +
        p * (1-p) * ∑ i : I, (w v i) ^ 2 := by
      dsimp only [D₀, D₁]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsmall : D₀ ≤ (∑ i : I, (x i) ^ 2) + p * (1-p) * ∑ i : I, (w v i) ^ 2 ∨
        D₁ ≤ (∑ i : I, (x i) ^ 2) + p * (1-p) * ∑ i : I, (w v i) ^ 2 := by
      by_cases h : D₀ ≤ D₁
      · left
        rw [← hident]; nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]
      · right
        rw [← hident]; nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr (le_of_not_ge h))]
    have hsum : (∑ i : I, (x i)^2) + p*(1-p)*∑ i : I, (w v i)^2 ≤
        p * (1-p) * ∑ a ∈ insert v s, ∑ i : I, (w a i)^2 := by
      rw [Finset.sum_insert hv, mul_add]
      change (∑ i : I, (x i) ^ 2) ≤ _ at he
      linarith
    rcases hsmall with h | h
    · refine ⟨A, hA.trans (Finset.subset_insert ..), ?_⟩
      apply le_trans ?_ (h.trans hsum)
      apply le_of_eq; apply Finset.sum_congr rfl; intro i _
      simp only [Finset.sum_insert hv, x]; ring
    · refine ⟨insert v A, Finset.insert_subset_insert v hA, ?_⟩
      apply le_trans ?_ (h.trans hsum)
      apply le_of_eq; apply Finset.sum_congr rfl; intro i _
      simp only [Finset.sum_insert hv, Finset.sum_insert hvA, x]; ring

/-- Variance budget version: a single subset meets all the displayed error tolerances. -/
theorem exists_subset_close (s : Finset V) (w : V → I → ℝ) (p κ : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hκ : 0 ≤ κ)
    (hbudget : p * (1 - p) * (∑ v ∈ s, ∑ i : I, (w v i)^2) ≤ κ^2) :
    ∃ A ⊆ s, ∀ i : I, |(∑ v ∈ A, w v i) - p * ∑ v ∈ s, w v i| ≤ κ := by
  classical
  obtain ⟨A,hA,he⟩ := exists_subset_deviation s w p hp hp'
  refine ⟨A,hA,fun i ↦ abs_le_of_sq_le_sq ?_ hκ⟩
  exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg
    ((∑ v ∈ A, w v j) - p * ∑ v ∈ s, w v j)) (Finset.mem_univ i)).trans (he.trans hbudget)

/-- Thin-interface minority lemma. Each coordinate has total normalized mass ≤2,
and each vertex has mass ≤η there. For sufficiently small dimension times η there
is a subset containing at least a sixteenth of the vertices and using ≤3/16 of
each normalized coordinate. Both conclusions hold for the same subset. -/
theorem exists_minority (s : Finset V) (hs : s.Nonempty) (w : V → I → ℝ) (η : ℝ)
    (hη : 0 ≤ η) (h₀ : ∀ v ∈ s, ∀ i, 0 ≤ w v i) (h₁ : ∀ v ∈ s, ∀ i, w v i ≤ η)
    (h₂ : ∀ i, (∑ v ∈ s, w v i) ≤ 2)
    (hbudget : (s.card : ℝ)⁻¹ + 2 * (Fintype.card I : ℝ) * η ≤ 1 / 2304) :
    ∃ A ⊆ s, s.card ≤ 16 * A.card ∧ ∀ i, (∑ v ∈ A, w v i) ≤ 3 / 16 := by
  classical
  let W (v : V) (o : Option I) : ℝ := Option.rec (s.card : ℝ)⁻¹ (w v) o
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hc : (s.card : ℝ) ≠ 0 := ne_of_gt hpos
  have hcol (i : I) : (∑ v ∈ s, (w v i)^2) ≤ 2 * η := by
    calc
      _ ≤ ∑ v ∈ s, η * w v i := Finset.sum_le_sum fun v hv ↦ by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (h₁ v hv i) (h₀ v hv i)
      _ = η * ∑ v ∈ s, w v i := (Finset.mul_sum ..).symm
      _ ≤ _ := by have h := mul_le_mul_of_nonneg_left (h₂ i) hη; linarith
  have htotal : (∑ v ∈ s, ∑ o : Option I, (W v o)^2) ≤ 1 / 2304 := by
    rw [Finset.sum_comm, Fintype.sum_option]
    change (∑ _v ∈ s, (s.card : ℝ)⁻¹ ^ 2) + (∑ i : I, ∑ v ∈ s, (w v i)^2) ≤ _
    calc
      _ ≤ (s.card : ℝ) * ((s.card : ℝ)⁻¹)^2 + ∑ _i : I, 2 * η := by
        simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hcol i)
      _ = (s.card : ℝ)⁻¹ + 2 * (Fintype.card I : ℝ) * η := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; field_simp
      _ ≤ _ := hbudget
  obtain ⟨A, hA, habs⟩ := exists_subset_close s W (1/12) (1/48) (by norm_num)
    (by norm_num) (by norm_num) (by
      have hnon : 0 ≤ (∑ v ∈ s, ∑ o : Option I, (W v o)^2) := by positivity
      linarith)
  refine ⟨A, hA, ?_, ?_⟩
  · have hlo := (abs_le.mp (habs none)).1
    simp only [W, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc, mul_one] at hlo
    have hh : (1:ℝ)/16 ≤ (A.card : ℝ)/(s.card : ℝ) := by rw [← div_eq_mul_inv] at hlo; linarith
    have hh' := (le_div_iff₀ hpos).mp hh
    have hh'' : (s.card : ℝ) ≤ 16 * A.card := by linarith
    exact_mod_cast hh''
  · intro i
    have hu := (abs_le.mp (habs (some i))).2
    change (∑ v ∈ A, w v i) - 1/12 * (∑ v ∈ s, w v i) ≤ _ at hu
    linarith [h₂ i]

end Erdos184.MinoritySelect
