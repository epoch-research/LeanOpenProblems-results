import Submission.Core

/-!
# Multiplicity of the test words

On a fixed exact key the quadratic law has constant value in `ℤ`. On a
retained residue key it has constant value in `ZMod (P v)` and its leading
coefficient is nonzero there. Both bounds thus use the same fiber argument.
-/

namespace E138

/-- Three distinct points in one fiber would give two vanishing slopes with
one common endpoint. Subtracting the slopes contradicts nonzero curvature. -/
private theorem count_le_two_of_quadratic {k : ℕ} {κ R : Type*} [DecidableEq κ]
    [CommRing R] [IsDomain R] {w : Word κ k} {v : κ} (t : Fin k → R)
    (ht : Function.Injective t) (C B D E : R)
    (hQ : ∀ i, w i = some v → C ≠ 0 ∧ C * t i ^ 2 + B * t i + D = E) :
    count w v ≤ 2 := by
  rw [count, ← not_lt, Finset.two_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨i, j, m, hi, hj, hm, hij, him, hjm⟩
  obtain ⟨hC, hQi⟩ := hQ i hi
  have slope (a : Fin k) (ha : w a = some v) (hia : i ≠ a) : C * (t i + t a) + B = 0 := by
    have hfac : (t i - t a) * (C * (t i + t a) + B) = 0 := by
      linear_combination hQi - (hQ a ha).2
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (ht.ne hia))
  have hz : C * (t j - t m) = 0 := by
    linear_combination slope j hj hij - slope m hm him
  exact hjm (ht (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hC)))

private theorem count_le_of_imp {κ : Type*} [DecidableEq κ] {k : ℕ} {w w' : Word κ k}
    {v : κ} (h : ∀ i, w i = some v → w' i = some v) : count w v ≤ count w' v :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => h i hi)

variable {k r T : ℕ} {y e : Fin k → ℕ}

/-- A nonexceptional residue key occurs at most twice. -/
theorem count_residue_le_two (law : Law r T y e) (P : ℕ → ℕ)
    (hP : ∀ v, (P v).Prime) (hkP : ∀ v, k < P v) (v : ℕ × ℕ) :
    count (residue P law.C y e) v ≤ 2 := by
  rcases v with ⟨a, z⟩
  let : Fact (P a).Prime := ⟨hP a⟩
  have ht : Function.Injective (fun i : Fin k => (i.val : ZMod (P a))) := by
    intro i j hij
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans (hkP a)),
      ZMod.val_natCast_of_lt (j.isLt.trans (hkP a))] using congrArg ZMod.val hij
  refine count_le_two_of_quadratic _ ht law.C (law.B a) (law.D a)
    ((law.h : ZMod (P a)) ^ 2 * z) ?_
  intro i hi
  simp only [residue, Option.ite_some_none_eq_some, Prod.mk.injEq] at hi
  obtain ⟨hgood, hy, hz⟩ := hi
  rw [hy] at hgood hz
  have he : (e i : ZMod (P a)) = z := by rw [← ZMod.natCast_mod (e i) (P a), hz]
  refine ⟨fun hc => hgood ((ZMod.natCast_eq_zero_iff _ _).mp hc), ?_⟩
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast, hy, he] using
    congrArg (Int.cast : ℤ → ZMod (P a)) (law.eqn i).symm

/-- Restricting residue keys to medium-frequency labels preserves the bound. -/
theorem count_med_le_two (law : Law r T y e) (P : ℕ → ℕ)
    (hP : ∀ v, (P v).Prime) (hkP : ∀ v, k < P v) (l u : ℕ) (v : ℕ × ℕ) :
    count (med l u P law.C y e) v ≤ 2 := by
  refine (count_le_of_imp ?_).trans (count_residue_le_two law P hP hkP v)
  intro i hi
  simp only [med, Option.ite_some_none_eq_some] at hi
  exact Option.ite_some_none_eq_some.mpr ⟨hi.1.2.2, hi.2⟩

/-- An exact label-energy pair occurs at most twice, without any prime hypotheses. -/
theorem count_exactWord_le_two (law : Law r T y e) (v : ℕ × ℕ) :
    count (exactWord y e) v ≤ 2 := by
  rcases v with ⟨a, z⟩
  refine count_le_two_of_quadratic (fun i => (i.val : ℤ))
    (Nat.cast_injective.comp Fin.val_injective) law.C (law.B a) (law.D a) ((law.h : ℤ) ^ 2 * z) ?_
  intro i hi
  obtain ⟨hy, he⟩ : y i = a ∧ e i = z := by
    simpa only [exactWord, Option.some.injEq, Prod.mk.injEq] using hi
  exact ⟨by exact_mod_cast law.cpos.ne', by simpa only [hy, he] using (law.eqn i).symm⟩

/-- Restricting exact pairs to high-frequency labels preserves the bound. -/
theorem count_big_le_two (law : Law r T y e) (u : ℕ) (v : ℕ × ℕ) :
    count (big u y e) v ≤ 2 := by
  refine (count_le_of_imp ?_).trans (count_exactWord_le_two law v)
  intro i hi
  exact (Option.ite_none_right_eq_some.mp hi).2

/-- The multiplicity of a retained small label is bounded by the threshold itself. -/
theorem count_small_le (l : ℕ) (y : Fin k → ℕ) (v : ℕ) : count (small l y) v ≤ l := by
  have key (i : Fin k) : small l y i = some v ↔ y i = v ∧ freq y v ≤ l := by
    by_cases hy : y i = v <;> simp [small, hy]
  by_cases hv : freq y v ≤ l
  · apply le_trans (b := freq y v) ?_ hv
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => ((key i).mp hi).1)
  · simp [count, key, hv]

end E138
