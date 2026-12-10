import Submission.Basic

/-!
# Selecting a small gcd deficit

A subset of any prescribed cardinality can be chosen with at most its proportional
share of a real-weight sum. Combining this with the divisibility of a gcd quotient
into a product gives a selection theorem for logarithmic gcd deficits.
-/

namespace Erdos126

/-- Select `k` elements whose weights are no larger than the weights of the
unselected elements. No sign assumption on the weights is required. -/
lemma selection_exists_smallest_subset {α : Type*} (s : Finset α) (w : α → ℝ)
    (k : ℕ) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ ∀ a ∈ t, ∀ b ∈ s, b ∉ t → w a ≤ w b := by
  classical
  induction k generalizing s with
  | zero =>
      exact ⟨∅, Finset.empty_subset s, by simp⟩
  | succ k ih =>
      have hs : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx, hxmin⟩ := s.exists_min_image w hs
      have hk' : k ≤ (s.erase x).card := by
        have := Finset.card_erase_add_one hx
        omega
      obtain ⟨t, ht, htk, htmin⟩ := ih (s.erase x) hk'
      have hxt : x ∉ t := fun h ↦ (Finset.mem_erase.mp (ht h)).1 rfl
      refine ⟨insert x t, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hx (ht.trans (Finset.erase_subset x s))
      · simp [hxt, htk]
      · intro a ha b hb hbt
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact hxmin b hb
        · apply htmin a hat b
          · exact Finset.mem_erase.mpr ⟨fun h ↦ hbt (h ▸ Finset.mem_insert_self x t), hb⟩
          · exact fun h ↦ hbt (Finset.mem_insert_of_mem h)

/-- A prescribed-cardinality subset has at most its proportional share of a
finite real-weight sum, written without a denominator (so empty sets are allowed). -/
lemma exists_subset_card_sum_le {α : Type*} (s : Finset α) (w : α → ℝ)
    (k : ℕ) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧
      (s.card : ℝ) * (∑ a ∈ t, w a) ≤ (k : ℝ) * (∑ a ∈ s, w a) := by
  classical
  obtain ⟨t, ht, htk, htmin⟩ := selection_exists_smallest_subset s w k hk
  refine ⟨t, ht, htk, ?_⟩
  have hpair : (∑ a ∈ t, ∑ b ∈ s \ t, w a) ≤
      ∑ a ∈ t, ∑ b ∈ s \ t, w b := by
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    exact htmin a ha b (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hpair
  have hcard : ((s \ t).card : ℝ) + (t.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card ht
  have hsum : (∑ a ∈ s \ t, w a) + (∑ a ∈ t, w a) = ∑ a ∈ s, w a :=
    Finset.sum_sdiff ht
  rw [← hcard, ← hsum, ← htk]
  nlinarith

/-- Dividing a positive integer by its gcd with another integer stays positive. -/
lemma selection_div_gcd_pos {H : ℕ} (hH : 0 < H) (a : ℕ) :
    0 < H / Nat.gcd H a :=
  Nat.div_pos (Nat.gcd_le_left a hH) (Nat.gcd_pos_of_pos_left a hH)

/-- The deficit of a finite gcd divides the product of its pairwise deficits. -/
lemma div_gcd_dvd_prod_gcd_quotients {H : ℕ} (hH : 0 < H) (C : Finset ℕ) :
    H / Nat.gcd H (C.gcd id) ∣ ∏ a ∈ C, H / Nat.gcd H a := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [Nat.div_self hH]
  | @insert a C ha ih =>
      rw [Finset.prod_insert ha]
      have hg : Nat.gcd H ((insert a C).gcd id) =
          Nat.gcd (Nat.gcd H a) (Nat.gcd H (C.gcd id)) := by
        simp only [Finset.gcd_insert, id_eq, gcd_eq_nat_gcd]
        rw [Nat.gcd_assoc, Nat.gcd_left_comm a H, Nat.gcd_gcd_self_right_left]
      rw [hg, ← Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left H a)
        (Nat.gcd_dvd_left H (C.gcd id))]
      exact (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)).trans
        (Nat.mul_dvd_mul_left _ ih)

/-- Adjoining `H` to any finite set costs no more logarithmic gcd deficit than
summing the pairwise deficits. The other elements need not be positive. -/
lemma log_div_gcd_insert_le_sum {H : ℕ} (hH : 0 < H) (C : Finset ℕ) :
    Real.log ((H / (insert H C).gcd id : ℕ) : ℝ) ≤
      ∑ a ∈ C, Real.log ((H / Nat.gcd H a : ℕ) : ℝ) := by
  have hprod : 0 < ∏ a ∈ C, H / Nat.gcd H a :=
    Finset.prod_pos fun a _ ↦ selection_div_gcd_pos hH a
  have hle := Nat.le_of_dvd hprod (div_gcd_dvd_prod_gcd_quotients hH C)
  have hlog : Real.log ((H / Nat.gcd H (C.gcd id) : ℕ) : ℝ) ≤
      Real.log ((∏ a ∈ C, H / Nat.gcd H a : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast selection_div_gcd_pos hH (C.gcd id))
      (by exact_mod_cast hle)
  simpa only [Finset.gcd_insert, id_eq, gcd_eq_nat_gcd, Nat.cast_prod,
    Real.log_prod (fun a _ ↦ (Nat.cast_ne_zero.mpr (selection_div_gcd_pos hH a).ne') :
      ∀ a ∈ C, ((H / Nat.gcd H a : ℕ) : ℝ) ≠ 0)] using hlog

/-- The gcd-log bound for a set already containing the distinguished element. -/
lemma log_div_gcd_le_sum_erase {B : Finset ℕ} {H : ℕ} (hH : 0 < H) (hHB : H ∈ B) :
    Real.log ((H / B.gcd id : ℕ) : ℝ) ≤
      ∑ a ∈ B.erase H, Real.log ((H / Nat.gcd H a : ℕ) : ℝ) := by
  simpa only [Finset.insert_erase hHB] using log_div_gcd_insert_le_sum hH (B.erase H)

/-- Select `k` other elements together with `H`, with a small logarithmic gcd
deficit. Only the distinguished element must be positive, and the inequality
is denominator-free, including when `k = 0` or `A.erase H` is empty. -/
theorem exists_subset_card_log_gcd_le {A : Finset ℕ} {H k : ℕ}
    (hHpos : 0 < H) (hHA : H ∈ A) (hk : k ≤ (A.erase H).card) :
    ∃ B ⊆ A, H ∈ B ∧ B.card = k + 1 ∧
      ((A.erase H).card : ℝ) * Real.log ((H / B.gcd id : ℕ) : ℝ) ≤
        (k : ℝ) * ∑ a ∈ A.erase H, Real.log ((H / Nat.gcd H a : ℕ) : ℝ) := by
  obtain ⟨C, hC, hCk, hCsum⟩ := exists_subset_card_sum_le (A.erase H)
    (fun a ↦ Real.log ((H / Nat.gcd H a : ℕ) : ℝ)) k hk
  have hHC : H ∉ C := fun h ↦ (Finset.mem_erase.mp (hC h)).1 rfl
  refine ⟨insert H C, Finset.insert_subset hHA (hC.trans (Finset.erase_subset H A)),
    Finset.mem_insert_self H C, ?_, ?_⟩
  · simp [hHC, hCk]
  · exact (mul_le_mul_of_nonneg_left (log_div_gcd_insert_le_sum hHpos C)
      (Nat.cast_nonneg _)).trans hCsum

/-- The positive-set formulation of the selection theorem. -/
theorem select_small_log_gcd_deficit {A : Finset ℕ} {H k : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hHA : H ∈ A) (hk : k ≤ (A.erase H).card) :
    ∃ B ⊆ A, H ∈ B ∧ B.card = k + 1 ∧
      ((A.erase H).card : ℝ) * Real.log ((H / B.gcd id : ℕ) : ℝ) ≤
        (k : ℝ) * ∑ a ∈ A.erase H, Real.log ((H / Nat.gcd H a : ℕ) : ℝ) :=
  exists_subset_card_log_gcd_le (hpos H hHA) hHA hk

end Erdos126
