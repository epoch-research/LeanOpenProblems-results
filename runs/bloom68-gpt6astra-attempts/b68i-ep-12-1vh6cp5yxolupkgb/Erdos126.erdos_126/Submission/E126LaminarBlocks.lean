import Submission.E126Laminar
import Submission.E126Combinatorics

/-! Consecutive finite blocks capture all but two boundary blocks of an interval. -/
namespace E126Architecture
open Finset Interfaces

variable {I : Type*} [Fintype I] {n : ℕ}

/-- There are `n / b + 1` slots; the last is allowed to be empty. -/
def orderedBlock (E : Fin n ≃ I) (b : ℕ) (i : I) : Fin (n / b + 1) :=
  ⟨(E.symm i).val / b, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (E.symm i).isLt))⟩

lemma orderedBlock_card_le (E : Fin n ≃ I) {b : ℕ} (hb : 0 < b)
    (t : Fin (n / b + 1)) :
    (univ.filter (fun i ↦ orderedBlock E b i = t)).card ≤ b := by
  classical
  have h := Finset.card_le_card_of_injOn (s := univ.filter (fun i ↦ orderedBlock E b i = t))
    (t := range b) (fun i ↦ (E.symm i).val % b) (by
      intro i hi; exact mem_range.mpr (Nat.mod_lt _ hb)) (by
      intro i hi j hj hij
      apply E.symm.injective
      apply Fin.ext
      have hi' := congrArg Fin.val (mem_filter.mp hi).2
      have hj' := congrArg Fin.val (mem_filter.mp hj).2
      dsimp [orderedBlock] at hi' hj'
      have h₁ := Nat.div_add_mod (E.symm i).val b
      have h₂ := Nat.div_add_mod (E.symm j).val b
      dsimp at hij
      rw [hi'] at h₁
      rw [hj'] at h₂
      omega)
  simpa using h

/-- An interval contains the whole quotient fiber of any point away from its boundary fibers. -/
lemma same_div_in_interval {l u x y b : ℕ} (hx : l ≤ x ∧ x < u)
    (hxy : x / b = y / b) (hl : x / b ≠ l / b) (hu : x / b ≠ (u - 1) / b) :
    l ≤ y ∧ y < u := by
  constructor
  · by_contra hy
    have h₁ := Nat.div_le_div_right (show y ≤ l by omega) (c := b)
    have h₂ := Nat.div_le_div_right hx.1 (c := b)
    omega
  · by_contra hy
    have h₁ := Nat.div_le_div_right (show x ≤ u - 1 by omega) (c := b)
    have h₂ := Nat.div_le_div_right (show u - 1 ≤ y by omega) (c := b)
    omega

/-- At most two boundary blocks are lost. No divisibility or nonempty-block assumption is needed. -/
theorem interval_block_capture (E : Fin n ≃ I) {b : ℕ} (hb : 0 < b)
    (s : Finset I) {l u : ℕ} (hlu : l ≤ u) (hun : u ≤ n)
    (hs : ∀ j : Fin n, E j ∈ s ↔ l ≤ j.val ∧ j.val < u) :
    (s.card : ℝ) - 2 * b ≤
      ∑ t : Fin (n / b + 1),
        ((s.filter (fun i ↦ orderedBlock E b i = t)).card : ℝ)^2 /
        ((univ.filter (fun i ↦ orderedBlock E b i = t)).card : ℝ) := by
  classical
  let a : Fin (n / b + 1) := ⟨l / b, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
  let z : Fin (n / b + 1) := ⟨(u - 1) / b, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
  let m (t : Fin (n / b + 1)) : ℝ := (s.filter (fun i ↦ orderedBlock E b i = t)).card
  let d (t : Fin (n / b + 1)) : ℝ := (univ.filter (fun i ↦ orderedBlock E b i = t)).card
  have hm : ∑ t, m t = (s.card : ℝ) := by
    simpa [m] using (Finset.sum_fiberwise s (orderedBlock E b) (fun _ ↦ (1 : ℝ)))
  have hpoint : ∀ t, m t ≤ m t ^ 2 / d t +
      (if t = a then (b : ℝ) else 0) + (if t = z then (b : ℝ) else 0) := by
    intro t
    have hpos : 0 ≤ m t ^ 2 / d t := by dsimp [d]; positivity
    have hmb : m t ≤ b := by
      dsimp [m]
      exact_mod_cast (Finset.card_le_card (show s.filter (fun i ↦ orderedBlock E b i = t) ⊆
        univ.filter (fun i ↦ orderedBlock E b i = t) from
          fun i hi ↦ mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2⟩)).trans
            (orderedBlock_card_le E hb t)
    by_cases hta : t = a
    · rw [if_pos hta]
      split_ifs <;> linarith [show (0 : ℝ) ≤ b by positivity]
    by_cases htz : t = z
    · rw [if_neg hta, if_pos htz]
      linarith
    simp only [if_neg hta, if_neg htz, add_zero]
    by_cases hn : (s.filter (fun i ↦ orderedBlock E b i = t)).Nonempty
    · obtain ⟨i, hi⟩ := hn
      obtain ⟨his, hit⟩ := mem_filter.mp hi
      have hfull : s.filter (fun i ↦ orderedBlock E b i = t) =
          univ.filter (fun i ↦ orderedBlock E b i = t) := by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨And.right, fun hjt ↦ ⟨?_, hjt⟩⟩
        have hxi : l ≤ (E.symm i).val ∧ (E.symm i).val < u := by
          simpa using (hs (E.symm i)).mp (by simpa using his)
        have hxy : (E.symm i).val / b = (E.symm j).val / b :=
          congrArg Fin.val (hit.trans hjt.symm)
        have hla : (E.symm i).val / b ≠ l / b := by
          intro h; apply hta; exact hit.symm.trans (Fin.ext h)
        have huz : (E.symm i).val / b ≠ (u - 1) / b := by
          intro h; apply htz; exact hit.symm.trans (Fin.ext h)
        have hji := (hs (E.symm j)).mpr (same_div_in_interval hxi hxy hla huz)
        simpa using hji
      have he : m t = d t := congrArg (fun S : Finset I ↦ (S.card : ℝ)) hfull
      rw [he]
      simp [pow_two]
    · have he : m t = 0 := by simp [m, Finset.not_nonempty_iff_eq_empty.mp hn]
      simp [he]
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin (n / b + 1)))) (fun t _ ↦ hpoint t)
  simp only [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', mem_univ, ite_true] at hsum
  rw [hm] at hsum
  change (s.card : ℝ) - 2 * b ≤ ∑ t, m t ^ 2 / d t
  linarith

/-- An interval longer than `4b` contributes at least half its cardinality. -/
theorem interval_block_capture_half (E : Fin n ≃ I) {b : ℕ} (hb : 0 < b)
    (s : Finset I) {l u : ℕ} (hlu : l ≤ u) (hun : u ≤ n)
    (hs : ∀ j : Fin n, E j ∈ s ↔ l ≤ j.val ∧ j.val < u)
    (hlarge : 4 * b < s.card) :
    (s.card : ℝ) / 2 ≤
      ∑ t : Fin (n / b + 1),
        ((s.filter (fun i ↦ orderedBlock E b i = t)).card : ℝ)^2 /
        ((univ.filter (fun i ↦ orderedBlock E b i = t)).card : ℝ) := by
  have h := interval_block_capture E hb s hlu hun hs
  have hlarge' : 4 * (b : ℝ) < s.card := by exact_mod_cast hlarge
  linarith

end E126Architecture
