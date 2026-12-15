import Submission.Research970

/-! Exact value at three distinct prime factors. -/
namespace Erdos970ResearchThree
open Erdos970 Erdos970Audit Erdos970Research

/-- Every six consecutive integers contain four pairwise-coprime members. -/
theorem six_contains_four_pairwise (a : ℕ) :
    ∃ v : Fin 4 → ℕ,
      (∀ t, ∃ i : ℕ, i < 6 ∧ v t = a + i) ∧
      (∀ t u, t ≠ u → (v t).Coprime (v u)) := by
  let d : ℕ := if Odd a then 0 else 1
  have hd : d ≤ 1 := by dsimp [d]; split_ifs <;> omega
  have hbodd : Odd (a + d) := by
    by_cases ha : Odd a
    · simp [d, ha]
    · simpa [d, ha] using (Nat.odd_add_one.mpr ha)
  let b := a + d
  have hb2odd : Odd (b + 2) := hbodd.add_even (by decide : Even 2)
  have hb2 : b.Coprime 2 := Nat.coprime_two_right.mpr hbodd
  have hb02 : b.Coprime (b + 2) := Nat.coprime_self_add_right.mpr hb2
  have hb04 : b.Coprime (b + 4) := by
    apply Nat.coprime_self_add_right.mpr
    simpa using hb2.pow_right 2
  have hb24 : (b + 2).Coprime (b + 4) := by
    have h := Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr hb2odd)
    simpa [add_assoc] using h
  have build (e : ℕ) (he : e ≤ 3) (he0 : b.Coprime (b + e))
      (he2 : (b + 2).Coprime (b + e)) (he4 : (b + 4).Coprime (b + e)) :
      ∃ v : Fin 4 → ℕ,
        (∀ t, ∃ i : ℕ, i < 6 ∧ v t = a + i) ∧
        (∀ t u, t ≠ u → (v t).Coprime (v u)) := by
    let v : Fin 4 → ℕ := ![b, b + 2, b + 4, b + e]
    refine ⟨v, ?_, ?_⟩
    · intro t
      fin_cases t
      · exact ⟨d, by omega, by simp [v, b]⟩
      · exact ⟨d + 2, by omega, by simp [v, b, add_assoc]⟩
      · exact ⟨d + 4, by omega, by simp [v, b, add_assoc]⟩
      · exact ⟨d + e, by omega, by simp [v, b, add_assoc]⟩
    · intro t u htu
      fin_cases t <;> fin_cases u <;> simp_all [v, Nat.coprime_comm] <;> assumption
  by_cases h3 : ¬ 3 ∣ b + 1
  · have hcop3 : (b + 1).Coprime 3 := ((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm
    have h14 : (b + 1).Coprime (b + 4) := by
      have h := Nat.coprime_self_add_right.mpr hcop3
      simpa [add_assoc] using h
    have h21 : (b + 2).Coprime (b + 1) := by
      have h : (b + 1).Coprime ((b + 1) + 1) := by simp [Nat.coprime_self_add_right]
      simpa [add_assoc] using h.symm
    exact build 1 (by decide) (by simp [Nat.coprime_self_add_right]) h21 h14.symm
  · have h3one : 3 ∣ b + 1 := by simpa using h3
    have h3not : ¬ 3 ∣ b + 3 := by
      intro h3three
      have hdvd := Nat.dvd_sub h3three h3one
      have heq : (b + 3) - (b + 1) = 2 := by omega
      rw [heq] at hdvd
      norm_num at hdvd
    have hb3not : ¬ 3 ∣ b := by
      intro hdiv
      exact h3not (dvd_add hdiv (dvd_refl 3))
    have hcop3 : b.Coprime 3 := ((Nat.prime_three.coprime_iff_not_dvd).mpr hb3not).symm
    have h03 : b.Coprime (b + 3) := Nat.coprime_self_add_right.mpr hcop3
    have h23 : (b + 2).Coprime (b + 3) := by
      have h : (b + 2).Coprime ((b + 2) + 1) := by simp [Nat.coprime_self_add_right]
      simpa [add_assoc] using h
    have h43 : (b + 4).Coprime (b + 3) := by
      have h : (b + 3).Coprime ((b + 3) + 1) := by simp [Nat.coprime_self_add_right]
      simpa [add_assoc] using h.symm
    exact build 3 (by decide) h03 h23 h43

theorem six_is_bound_at_three : IsJacobsthalBound 3 6 := by
  apply (int_iff_nat_starts 3 6).mpr
  intro n hn hcard a
  obtain ⟨v, hv, hpair⟩ := six_contains_four_pairwise a
  obtain ⟨t, ht⟩ := coprime_among_pairwise 3 n (ne_of_gt hn) hcard v hpair
  obtain ⟨i, hi, heq⟩ := hv t
  exact ⟨i, hi, heq ▸ ht⟩

theorem function_three : jacobsthalFunction 3 = 6 := by
  apply le_antisymm
  · exact Nat.sInf_le six_is_bound_at_three
  · have h := two_mul_le_function 3
    norm_num at h
    exact h

/-- The quadratic inequality with constant 2 holds for all positive `k ≤ 3`. -/
theorem quadratic_for_k_le_three (k : ℕ) (hk : 0 < k) (hk3 : k ≤ 3) :
    jacobsthalFunction k ≤ 2 * k ^ 2 := by
  interval_cases k <;> norm_num [function_one, function_two, function_three] at *

#print axioms quadratic_for_k_le_three
#print axioms six_contains_four_pairwise
#print axioms six_is_bound_at_three
#print axioms function_three
end Erdos970ResearchThree
