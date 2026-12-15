import Submission.LongSieve

/-! A long-interval sieve with a lower bound on the conductors. -/

namespace Erdos1057

open Finset DirichletCharacter

/-- Raising equal characters to equal levels preserves equality. -/
private lemma changeLevel_congr {a b m k : ℕ} (χ : DirichletCharacter ℂ a)
    (ψ : DirichletCharacter ℂ b) (ha : a ∣ m) (hb : b ∣ k) (hm : m = k)
    (h : a = b) (he : (h ▸ χ) = ψ) :
    (hm ▸ changeLevel ha χ) = changeLevel hb ψ := by
  subst k b
  exact congrArg (changeLevel ha) he

/-- For a fixed quotient of level by conductor, the extra vanishing condition
can be imposed on the coefficients instead of on the character. -/
private lemma primitive_weight {m t : ℕ} (χ : DirichletCharacter ℂ m)
    (hm : χ.conductor * t = m) (n : ℕ) (z : ℂ) :
    z * χ n = (if n.Coprime t then z else 0) * χ.primitiveCharacter n := by
  have h : IsUnit (n : ZMod m) ↔ IsUnit (n : ZMod χ.conductor) ∧ n.Coprime t := by
    rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime, ← Nat.coprime_mul_iff_right, hm]
  by_cases hu : IsUnit (n : ZMod m)
  · have he := χ.primitiveCharacter.changeLevel_eq_cast_of_dvd χ.conductor_dvd_level hu.unit
    rw [changeLevel_primitiveCharacter, IsUnit.unit_spec,
      ZMod.cast_natCast χ.conductor_dvd_level] at he
    rw [if_pos (h.mp hu).2, he]
  · rw [χ.map_nonunit hu, mul_zero]
    split
    · rename_i ht
      rw [χ.primitiveCharacter.map_nonunit (fun hx ↦ hu (h.mpr ⟨hx, ht⟩)), mul_zero]
    · rw [zero_mul]

/-- Grouping characters by the quotient of level by conductor costs at most a
harmonic sum in the primitive large sieve. -/
theorem conductor_sieve {ι : Type} (S : Finset ι) (l : ι → ℕ)
    (χ : ∀ i, DirichletCharacter ℂ (l i)) (D A R : ℕ) (hsize : S.card * D ^ 2 ≤ A)
    (hl : ∀ i ∈ S, 0 < l i ∧ l i ≤ D ∧ R ≤ (χ i).conductor)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ h : l i = l j, (h ▸ χ i) ≠ χ j)
    (w : ℕ → ℂ) :
    (R : ℝ) * (∑ i ∈ S, ‖∑ n ∈ Ico 1 (A + 1), w n * χ i n‖ ^ 2 / (l i : ℝ)) ≤
      (1 + Real.log D) * (2 * (A : ℝ) * ∑ n ∈ Ico 1 (A + 1), ‖w n‖ ^ 2) := by
  let c (i : ι) := (χ i).conductor
  let ψ (i : ι) : DirichletCharacter ℂ (c i) := (χ i).primitiveCharacter
  let q (i : ι) := l i / c i
  have hc (i : ι) (hi : i ∈ S) : 0 < c i ∧ c i ≤ l i := by
    have hd := (χ i).conductor_dvd_level
    exact ⟨Nat.pos_of_dvd_of_pos hd (hl i hi).1, Nat.le_of_dvd (hl i hi).1 hd⟩
  have hq (i : ι) (hi : i ∈ S) : q i ∈ Icc 1 D :=
    mem_Icc.mpr ⟨Nat.div_pos (hc i hi).2 (hc i hi).1,
      (Nat.div_le_self _ _).trans (hl i hi).2.1⟩
  have hh : ∑ t ∈ Icc 1 D, (t : ℝ)⁻¹ ≤ 1 + Real.log D := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log D
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [← sum_fiberwise_of_maps_to hq, mul_sum, sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  let T := S.filter fun i ↦ q i = t
  let v (n : ℕ) := if n.Coprime t then w n else 0
  have hm (i : ι) (hi : i ∈ T) : c i * t = l i := by
    rw [← (mem_filter.mp hi).2]
    exact Nat.mul_div_cancel' (χ i).conductor_dvd_level
  have hprim : ∑ i ∈ T, ‖∑ n ∈ Ico 1 (A + 1), v n * ψ i n‖ ^ 2 ≤
      2 * (A : ℝ) * ∑ n ∈ Ico 1 (A + 1), ‖v n‖ ^ 2 := by
    refine long_sieve T c ψ D A ?_ ?_ ?_ v
    · exact (Nat.mul_le_mul_right _ (card_filter_le ..)).trans hsize
    · intro i hi
      have hiS := (mem_filter.mp hi).1
      exact ⟨(hc i hiS).1, (hc i hiS).2.trans (hl i hiS).2.1,
        (χ i).primitiveCharacter_isPrimitive⟩
    · intro i hi j hj hij he heψ
      have hij' : l i = l j :=
        (hm i hi).symm.trans ((congrArg (· * t) he).trans (hm j hj))
      apply hdist i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij hij'
      simpa only [changeLevel_primitiveCharacter] using
        changeLevel_congr (χ i).primitiveCharacter (χ j).primitiveCharacter
          (χ i).conductor_dvd_level (χ j).conductor_dvd_level hij' he heψ
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp ht).1
  calc
    _ ≤ (t : ℝ)⁻¹ * ∑ i ∈ T, ‖∑ n ∈ Ico 1 (A + 1), v n * ψ i n‖ ^ 2 := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      have he : (∑ n ∈ Ico 1 (A + 1), w n * χ i n) =
          ∑ n ∈ Ico 1 (A + 1), v n * ψ i n :=
        sum_congr rfl fun n _ ↦ primitive_weight (χ i) (hm i hi) n (w n)
      obtain ⟨hi₀, _, hiR⟩ := hl i (mem_filter.mp hi).1
      have hw : (R : ℝ) / l i ≤ (t : ℝ)⁻¹ := by
        rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hi₀) ht', one_mul]
        exact_mod_cast (Nat.mul_le_mul_right t hiR).trans_eq (hm i hi)
      rw [he, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ ≤ (t : ℝ)⁻¹ * (2 * (A : ℝ) * ∑ n ∈ Ico 1 (A + 1), ‖v n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hprim (by positivity)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum ?_) (by positivity)) (by positivity)
      intro n _
      dsimp only [v]
      split
      · exact le_rfl
      · simp

end Erdos1057
