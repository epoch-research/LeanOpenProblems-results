import Submission.Stage

/-! Iterating dimension-changing packing improvements. -/

namespace CyclicPack

structure Bundle where
  I : Type
  fintype : Fintype I
  decEq : DecidableEq I
  s : @Stage I fintype decEq

attribute [instance] Bundle.fintype Bundle.decEq

/-- One scalable improvement in density is sufficient since the dimension may
change without bound. -/
theorem arbitrarily_small_of_step (step : ∀ (b : Bundle),
    ∃ b' : Bundle, b'.s.density ≤ b.s.density * (3/4 : ℚ)) (C : ℝ) (hC : 0 < C) :
    ∃ b : Bundle, (b.s.density : ℝ) < C := by
  have exists_level (n : ℕ) : ∃ b : Bundle, b.s.density ≤ (3/4 : ℚ)^n := by
    induction n with
    | zero => exact ⟨⟨Fin 1, inferInstance, inferInstance, Stage.base⟩, by simp⟩
    | succ n ih =>
      obtain ⟨b,h⟩ := ih
      obtain ⟨t,ht⟩ := step b
      exact ⟨t, ht.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h (by norm_num))⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3/4 : ℝ) < 1)
  obtain ⟨b, hb⟩ := exists_level n
  exact ⟨b, lt_of_le_of_lt (by simpa using (Rat.cast_le (K := ℝ)).mpr hb) hn⟩

end CyclicPack
