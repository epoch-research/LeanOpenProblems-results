import Submission.CarryCore
import Submission.CarryWeakCode

/-! Existence of fixed-cardinality modular codes with arbitrarily small ratio. -/

namespace Erdos1.Carry

lemma value_as_sum {I : Type*} [Fintype I] (w : I → ℕ) (x : I → Bool) :
    value w x = ∑ i, if x i then w i else 0 := by
  apply Finset.sum_congr rfl
  intro i hi
  cases x i <;> simp

lemma grade_as_sum {I : Type*} [Fintype I] (x : I → Bool) :
    grade x = ∑ i, if x i then 1 else 0 := by
  apply Finset.sum_congr rfl
  intro i hi
  cases x i <;> simp

lemma Certificate.weak_mod {I : Type*} [Fintype I] (C : Certificate I) :
    ∀ s t : Finset I, s.card = t.card →
      (s.sum (fun i => C.weights i % C.q)) % C.q =
        (t.sum (fun i => C.weights i % C.q)) % C.q → s = t := by
  apply CarryWeakCode.finset_weak_mod_weights
  apply CarryWeakCode.finset_weak_of_bool_weak
  have h := CarryWeakCode.injective_mod_grade (value C.weights) grade C.advance C.wrap
    (C.q + C.r) C.q C.total_pos C.advance_value C.advance_grade C.injective_mod
  simpa only [value_as_sum, grade_as_sum] using h

/-- A family of finite indexed modular codes with unbounded compression ratio. -/
theorem modular_codes (h : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (q : ℕ) (w : I → ℕ),
      0 < Fintype.card I ∧ 0 < q ∧ (∀ i, w i < q) ∧
      h * q ≤ 2 * 2 ^ Fintype.card I ∧
      (∀ s t : Finset I, s.card = t.card → (s.sum w) % q = (t.sum w) % q → s = t) := by
  rcases certificates h with ⟨I, fi, C, hc, hb⟩
  letI : Fintype I := fi
  refine ⟨I, fi, C.q, fun i => C.weights i % C.q, hc, C.q_pos, ?_, ?_, C.weak_mod⟩
  · intro i
    exact Nat.mod_lt _ C.q_pos
  · simpa only [C.length_eq] using hb

#print axioms Erdos1.Carry.modular_codes

end Erdos1.Carry
