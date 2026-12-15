import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Deterministic two-pool rounding with weighted loads

At each vertex, minimize the sum of the squares of the current discrepancies
among the three choices: put it in the first pool, the second pool, or neither.
The `p,p,1-2p` weighted average of the three energies cancels the linear terms.
In particular no independent sampling or concentration theorem is needed.
-/

namespace Erdos184.CutDense

open scoped BigOperators

variable {V I : Type*}

private noncomputable def energy (J : Finset I) (X A B : Finset V) (w : V → I → ℝ) (p : ℝ) : ℝ :=
  ∑ i ∈ J, (((∑ v ∈ A, w v i) - p * ∑ v ∈ X, w v i) ^ 2 +
    ((∑ v ∈ B, w v i) - p * ∑ v ∈ X, w v i) ^ 2)

private lemma exists_energy_le [DecidableEq V] (J : Finset I) (X : Finset V)
    (w : V → I → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    ∃ A B : Finset V, A ⊆ X ∧ B ⊆ X ∧ Disjoint A B ∧
      energy J X A B w p ≤ 2 * p * (1 - p) * ∑ v ∈ X, ∑ i ∈ J, (w v i) ^ 2 := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp [energy]⟩
  | @insert x X hx ih =>
    obtain ⟨A, B, hA, hB, hAB, hE⟩ := ih
    have hxA : x ∉ A := fun h ↦ hx (hA h)
    have hxB : x ∉ B := fun h ↦ hx (hB h)
    let Q0 := energy J (insert x X) A B w p
    let Q1 := energy J (insert x X) (insert x A) B w p
    let Q2 := energy J (insert x X) A (insert x B) w p
    let C := 2 * p * (1 - p)
    let W := ∑ i ∈ J, (w x i) ^ 2
    let bound := C * ∑ v ∈ insert x X, ∑ i ∈ J, (w v i) ^ 2
    have hav : (1 - 2 * p) * Q0 + p * Q1 + p * Q2 = energy J X A B w p + C * W := by
      simp only [Q0, Q1, Q2, W, C, energy, Finset.sum_insert hx, Finset.sum_insert hxA,
        Finset.sum_insert hxB, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum]
      ring
    have hav_le : (1 - 2 * p) * Q0 + p * Q1 + p * Q2 ≤ bound := by
      rw [hav]
      unfold bound
      rw [Finset.sum_insert hx, mul_add, add_comm]
      exact add_le_add (le_refl _) hE
    have hAX : A ⊆ insert x X := hA.trans (Finset.subset_insert _ _)
    have hBX : B ⊆ insert x X := hB.trans (Finset.subset_insert _ _)
    by_cases h0 : Q0 ≤ bound
    · exact ⟨A, B, hAX, hBX, hAB, h0⟩
    by_cases h1 : Q1 ≤ bound
    · exact ⟨insert x A, B, Finset.insert_subset_insert _ hA, hBX,
        Finset.disjoint_insert_left.mpr ⟨hxB, hAB⟩, h1⟩
    by_cases h2 : Q2 ≤ bound
    · exact ⟨A, insert x B, hAX, Finset.insert_subset_insert _ hB,
        Finset.disjoint_insert_right.mpr ⟨hxA, hAB⟩, h2⟩
    have h0' := mul_le_mul_of_nonneg_left (le_of_not_ge h0) (show 0 ≤ 1 - 2 * p by linarith)
    have h1' := mul_lt_mul_of_pos_left (lt_of_not_ge h1) hp
    have h2' := mul_le_mul_of_nonneg_left (le_of_not_ge h2) hp.le
    exfalso
    nlinarith only [h0', h1', h2', hav_le]

/-- For weights with total squared mass at most `p/8`, there are two disjoint
pools in `X`, each achieving absolute error at most `p/2` simultaneously in
every coordinate relative to the target `p` times that coordinate's total. -/
theorem exists_two_pools_of_sq_sum (J : Finset I) (X : Finset V)
    (w : V → I → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hmass : 8 * (∑ v ∈ X, ∑ i ∈ J, (w v i) ^ 2) ≤ p) :
    ∃ A B : Finset V, A ⊆ X ∧ B ⊆ X ∧ Disjoint A B ∧ ∀ i ∈ J,
      |(∑ v ∈ A, w v i) - p * ∑ v ∈ X, w v i| ≤ p / 2 ∧
      |(∑ v ∈ B, w v i) - p * ∑ v ∈ X, w v i| ≤ p / 2 := by
  classical
  obtain ⟨A, B, hA, hB, hAB, hE⟩ := exists_energy_le J X w hp hp'
  let S := ∑ v ∈ X, ∑ i ∈ J, (w v i) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hQ : energy J X A B w p ≤ (p / 2) ^ 2 := by
    calc
      _ ≤ 2 * p * (1 - p) * S := hE
      _ ≤ 2 * p * S := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg p]) hS
      _ ≤ (p / 2) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hmass hp.le
        change p * (8 * S) ≤ p * p at h
        nlinarith only [h]
  refine ⟨A, B, hA, hB, hAB, fun i hi ↦ ?_⟩
  let D (i : I) := (∑ v ∈ A, w v i) - p * ∑ v ∈ X, w v i
  let E (i : I) := (∑ v ∈ B, w v i) - p * ∑ v ∈ X, w v i
  have hab : (D i) ^ 2 + (E i) ^ 2 ≤ energy J X A B w p :=
    Finset.single_le_sum (f := fun i ↦ (D i) ^ 2 + (E i) ^ 2) (fun _ _ ↦ by positivity) hi
  have hD : (D i) ^ 2 ≤ (p / 2) ^ 2 := by linarith only [hab, hQ, sq_nonneg (E i)]
  have hE' : (E i) ^ 2 ≤ (p / 2) ^ 2 := by linarith only [hab, hQ, sq_nonneg (D i)]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hD),
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hE')⟩

/-- Deterministic weighted splitting. If the sum over coordinates of
`largest allowed weight / total weight` is at most `p/8`, then two disjoint
pools each keep between `p/2` and `3*p/2` of every coordinate's total. -/
theorem exists_disjoint_weighted_pools (J : Finset I) (X : Finset V)
    (w : V → I → ℝ) (M : I → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hw : ∀ v ∈ X, ∀ i ∈ J, 0 ≤ w v i ∧ w v i ≤ M i)
    (hpos : ∀ i ∈ J, 0 < ∑ v ∈ X, w v i)
    (hcap : 8 * (∑ i ∈ J, M i / ∑ v ∈ X, w v i) ≤ p) :
    ∃ A B : Finset V, A ⊆ X ∧ B ⊆ X ∧ Disjoint A B ∧
      ∀ i ∈ J, (∀ U : Finset V, U = A ∨ U = B →
        p / 2 * (∑ v ∈ X, w v i) ≤ (∑ v ∈ U, w v i) ∧
        (∑ v ∈ U, w v i) ≤ (3 * p / 2) * (∑ v ∈ X, w v i)) := by
  classical
  let T (i : I) := ∑ v ∈ X, w v i
  let f (v : V) (i : I) := w v i / T i
  have hnorm (i : I) (hi : i ∈ J) : ∑ v ∈ X, f v i = 1 := by
    change ∑ v ∈ X, w v i / T i = 1
    rw [← Finset.sum_div]
    exact div_self (hpos i hi).ne'
  have hsq : (∑ v ∈ X, ∑ i ∈ J, (f v i) ^ 2) ≤ ∑ i ∈ J, M i / T i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    calc
      _ ≤ ∑ v ∈ X, (M i / T i) * f v i := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hw v hv i hi).2 (hpos i hi).le)
          (div_nonneg (hw v hv i hi).1 (hpos i hi).le)
      _ = _ := by rw [← Finset.mul_sum, hnorm i hi, mul_one]
  have hm : 8 * (∑ v ∈ X, ∑ i ∈ J, (f v i) ^ 2) ≤ p :=
    (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans hcap
  obtain ⟨A, B, hA, hB, hAB, h⟩ := exists_two_pools_of_sq_sum J X f hp hp' hm
  refine ⟨A, B, hA, hB, hAB, fun i hi U hU ↦ ?_⟩
  have hAbs : |(∑ v ∈ U, f v i) - p * ∑ v ∈ X, f v i| ≤ p / 2 := by
    rcases hU with rfl | rfl
    · exact (h i hi).1
    · exact (h i hi).2
  rw [hnorm i hi, mul_one] at hAbs
  have hl : p / 2 ≤ ∑ v ∈ U, f v i := by linarith only [(abs_le.mp hAbs).1]
  have hu : (∑ v ∈ U, f v i) ≤ 3 * p / 2 := by linarith only [(abs_le.mp hAbs).2]
  simp only [f, ← Finset.sum_div] at hl hu
  exact ⟨(le_div_iff₀ (hpos i hi)).mp hl, (div_le_iff₀ (hpos i hi)).mp hu⟩

end Erdos184.CutDense
